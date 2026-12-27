import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 7748515309948968140842) (lf 57349)) (node (lf 88255274414894044227608610) (lf 79172891050000) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613957) (lf 9298239996915272777818) (lf 1613957) (lf 1613957)) (node (lf 13429734148749317144620) (lf 9002641686692668473352) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9740061023700435124228) (lf 10939924496) (lf 8117504248913009967172) (lf 9740061023700435124228)) (node (lf 90068884532267570048622626) (lf 1080949679992455196) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1712209) (lf 1004393986301149204) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 6051198665889813790732) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957261) (lf 1135014320024813612) (lf 5435957261) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 927836086473179180) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8191345281055680184474) (lf 1062972118746890278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 8707610881700160389140) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 153933305790472) (lf 6346382602065745772560) (lf 153933305790472) (lf 153933305790472)) (node (lf 135801968418983) (lf 138546787581998) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 1004418178778546244) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 7674647265562168016932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138823) (lf 3228009) (lf 1062950679075455026) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1135001672419213336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077639) (lf 105015709597704) (lf 15638077639) (lf 15638077639)) (node (lf 1135039063399366828) (lf 8707601867903835865096) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5033385995) (lf 107214463729688) (lf 9003074066341757288518) (lf 5033385995)) (node (lf 3020251173) (lf 10469687324) (lf 3020251173) (lf 3020251173)) (node (lf 12470512453668972421186) (lf 1062954525352886292) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662517) (lf 8117306059743079727116) (lf 16443662517) (lf 16443662517))) (node (node (lf 1812111379) (lf 981891933230809140) (lf 1812111379) (lf 1812111379)) (node (lf 102816619585683) (lf 837764094462738476) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944732) (lf 1044940128319766570) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 8560090972305744085012) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 9297915697060171284496) (lf 1286173) (lf 1286173)) (node (lf 3959840795) (lf 1080962874132316212) (lf 3959840795) (lf 3959840795)) (node (lf 7986798663) (lf 1044943978019749958) (lf 7986798663) (lf 7986798663)) (node (lf 3244337) (lf 8707745998485074772004) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 7748569357542543196210) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 16107044888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 1098983321566609416) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 828760197098258440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652997286160605194) (lf 878304192388087836) (lf 9003074078436385194076) (lf 9887652997286160605194)) (node (lf 95119232770189) (lf 8855211866882985787432) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443400389) (lf 909832139095752740) (lf 16443400389) (lf 16443400389)) (node (lf 206716307161204) (lf 990893082487259148) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 9298140892434703007788) (lf 3557072917) (lf 3557072917)) (node (lf 942183) (lf 1004418177570586674) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 8117477200926966628372) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084564) (lf 1134986279256440848) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389091381) (lf 138550948364346) (lf 8389091381) (lf 8389091381)) (node (lf 66528037642281) (lf 945870283775557712) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 8707908128071660404772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 1062958376059502662) (lf 4764803079)) (node (lf 101716168335497) (lf 9297915703657241051164) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 1004410478438940684) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804368) (lf 7453367386077380771848) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3154255887) (lf 878304193193394216) (lf 3154255887) (lf 3154255887)) (node (lf 3154485265) (lf 837761896110571560) (lf 3154485265) (lf 3154485265)) (node (lf 12618104422856248672326) (lf 860285396503117862) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298289549712696230074) (lf 9003001976861882023948) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147990677) (lf 131954482479200) (lf 12147990677) (lf 12147990677)) (node (lf 1098979476296319124) (lf 12482723886) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990891) (lf 115461540216914) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8117315080136474017828) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 837748701299949584) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 14630715482) (lf 1597507) (lf 1597507)) (node (lf 8255266891) (lf 1062977070374420584) (lf 8255266891) (lf 8255266891)) (node (lf 3490127) (lf 7674737338654227218470) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548869) (lf 3440993) (lf 9002893906963499352106) (lf 548869)) (node (lf 99517413531813) (lf 85764994203672) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854511682) (lf 107764958093380) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 828743704423596040) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11342520455) (lf 981891930814890000) (lf 8117513256112264724548) (lf 11342520455)) (node (lf 129205167038635) (lf 810733700605444124) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 1004400583371014164) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 1597486) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284424723) (lf 94566053429292) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810525) (lf 1004400584847409194) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 7453250299084138692628) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959644179) (lf 6862891436130552741904) (lf 3959644179) (lf 3959644179)) (node (lf 9076653869361651925142) (lf 837768493180338228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 1044957722250641476) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 9002812838871671652388) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3195245) (lf 7674728338052042227762) (lf 1204363)) (node (lf 56628540203047) (lf 131948911902744) (lf 56628540203047) (lf 56628540203047)) (node (lf 15637995657) (lf 891817738707189768) (lf 15637995657) (lf 15637995657)) (node (lf 7584211023) (lf 8117315064743311228936) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 138551552344088) (lf 8117513262709334491216) (lf 11476770955)) (node (lf 7315234859) (lf 10469965852) (lf 7315234859) (lf 7315234859)) (node (lf 16309248211) (lf 860278799299035172) (lf 16309248211) (lf 16309248211)) (node (lf 16443547829) (lf 6272640659568023879692) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422773267) (lf 981891933365026870) (lf 3422773267) (lf 3422773267)) (node (lf 6863008549520194945170) (lf 837764096744439852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778327) (lf 1098983323848310826) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 1098979474081218580) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 7600833256674315042832) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109995) (lf 9298239976024551850036) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257863) (lf 1098987173548294214) (lf 15638257863) (lf 15638257863)) (node (lf 3309875) (lf 9002902910864219226148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 8707809056576439468082) (lf 10000343173)) (node (lf 22542605918217) (lf 1135026961187029016) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607051) (lf 1004384090159480844) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194665) (lf 8117369107938839773192) (lf 7584194665) (lf 7584194665))) (node (node (lf 95117487743115) (lf 107212853395484) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119165653132) (lf 11274666024) (lf 95119165653132) (lf 95119165653132)) (node (lf 2007261) (lf 945860936114782244) (lf 2007261) (lf 2007261)) (node (lf 8389615675) (lf 7748515293456293724172) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 9298239971626505338924) (lf 101716973740197) (lf 101716973740197)) (node (lf 876579) (lf 1044957721042681906) (lf 876579) (lf 876579)) (node (lf 3178761) (lf 8117504222524730900500) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 7600869285471334072336) (lf 188431) (lf 188431)) (node (lf 434221) (lf 13825130574) (lf 434221) (lf 434221)) (node (lf 16175145191) (lf 1044957723055947856) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 8560054953404329705510) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 1597475) (lf 1044956072177893468) (lf 4765048839)) (node (lf 128105521160357) (lf 6862963500321660567580) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556295) (lf 945860934504169484) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255348851) (lf 8707745983091911983112) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301985295) (lf 94568939110444) (lf 5301985295) (lf 5301985295)) (node (lf 385041) (lf 119858042454056) (lf 385041) (lf 385041)) (node (lf 51133398278219) (lf 882810541465698342) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 6272631656766815633428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3691192343) (lf 138551552344184) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 13825065006) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 127556168122472) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 7231889378995314442276) (lf 3293461) (lf 3293461))) (node (node (lf 10805813393) (lf 113259361976336) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 16912449632) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1099008066416705644) (lf 15906726091) (lf 15906726091)) (node (lf 3227987) (lf 9002947947960004640806) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 8707800044979138199594) (lf 548875)) (node (lf 125906229469349) (lf 1134992876326060056) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 1004384089891045384) (lf 13893165191) (lf 13893165191)) (node (lf 132507057823917) (lf 9002677715489687502856) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11342585993) (lf 1080943082922860560) (lf 9003002007648207601732) (lf 11342585993)) (node (lf 1053936882281627786) (lf 100066027552796) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448465) (lf 1004410478975811604) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 9002677717688710758412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 720655664502898824) (lf 131952334995502) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 98967589650476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 1004410480452206634) (lf 68725987057693) (lf 68725987057693)) (node (lf 1720442135784570974) (lf 8707628896098669903892) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 12550643867) (lf 8855139796094808195088) (lf 12550643867) (lf 12550643867)) (node (lf 101717040857256) (lf 12080300084) (lf 101717040857256) (lf 101717040857256)) (node (lf 15369543845) (lf 1098986074036666436) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 936849888569327652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 8707746006181656166450) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1080962874132037656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1908933) (lf 945860934235734024) (lf 1908933) (lf 1908933)) (node (lf 7449731119) (lf 7231889363602151653384) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 774708756574732316) (lf 8707854109065387671632) (lf 11476885643)) (node (lf 7315234853) (lf 85768350122012) (lf 7315234853) (lf 7315234853)) (node (lf 1089990970752647314) (lf 860285396368900132) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 7231925394598193938444) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1080971125435793466) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 119858310889516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585320401457348688) (lf 882810542271004722) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249050865) (lf 8117450179329202356244) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 810727101253926928) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 119858981978166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781959) (lf 1004418179181199434) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 7748569349845961801764) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8707908135768241799218) (lf 13221601413)) (node (lf 57727112241161) (lf 6346436651858344083484) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 1004393985764278284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192107241) (lf 882806691161735176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293082253) (lf 1080971123422527516) (lf 95118293082253) (lf 95118293082253)) (node (lf 129753983254668) (lf 1134999473395974184) (lf 129753983254668) (lf 129753983254668)) (node (lf 2007189) (lf 1044940127917113380) (lf 2007189) (lf 2007189)) (node (lf 16980599019) (lf 9002893890470824935436) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836929063844724740) (lf 1135020366734786638) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573477) (lf 12080021550) (lf 134702322573477) (lf 134702322573477)) (node (lf 1925349) (lf 1099000916571226162) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 8117513229723985657876) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 9297969740255699828752) (lf 1319055) (lf 1319055)) (node (lf 1024045) (lf 13825409102) (lf 1024045) (lf 1024045)) (node (lf 132506789388457) (lf 1062972121699680338) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342663) (lf 9002812839971183280166) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 878287698908119056) (lf 8117459212916736180292) (lf 11208351879)) (node (lf 1044936279962468516) (lf 774704904257503260) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 1044957718492545036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896947) (lf 8560226073697495678984) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 837764099630121004) (lf 13892706443) (lf 13892706443)) (node (lf 3020234769) (lf 1080956277062549544) (lf 3020234769) (lf 3020234769)) (node (lf 51133398212635) (lf 1004417077253636134) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389566557) (lf 7305649324896429572116) (lf 8389566557) (lf 8389566557))) (node (node (lf 5838921751) (lf 810727101253746704) (lf 5838921751) (lf 5838921751)) (node (lf 1396180759362289686) (lf 983086) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7852597349) (lf 134155385372788) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 7748398213060121411620) (lf 3490073) (lf 3490073))) (node (node (lf 352291) (lf 9664659472) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 113256140816462) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 6567671468958578475016) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 8560090984400371990570) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 8707908131370195288106) (lf 1138821)) (node (lf 6641602578041397330052) (lf 94561087356952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630405) (lf 1004393985495842824) (lf 1630405) (lf 1630405)) (node (lf 9298240007368016167084) (lf 828752500516749320) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033271307) (lf 1135014318145765392) (lf 8117504250012521594950) (lf 5033271307)) (node (lf 3020251173) (lf 8855274910680699322396) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 1004418175557320724) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 7231862344203410636812) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 936836693155233928) (lf 837768497676632116) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133602945179827) (lf 6863008545114027376684) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980353243) (lf 945860936517435434) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 7453286327881157722132) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 756683905322778640) (lf 12550627467) (lf 12550627467)) (node (lf 12416630952) (lf 12080578612) (lf 12416630952) (lf 12416630952)) (node (lf 7986815079) (lf 945864786217418822) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 1098979475154960420) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 8117459203021131530290) (lf 4630585349)) (node (lf 127005875298439) (lf 13825064984) (lf 127005875298439) (lf 127005875298439)) (node (lf 1712265) (lf 1044940126038065160) (lf 1712265) (lf 1712265)) (node (lf 16040943823) (lf 8117333079141820743688) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 878300893853155356) (lf 9003074071839315427408) (lf 1155085)) (node (lf 3020201997) (lf 774711497971826728) (lf 3020201997) (lf 3020201997)) (node (lf 1728661) (lf 882810541331480612) (lf 1728661) (lf 1728661)) (node (lf 16577781943) (lf 9002812825677532119052) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1597526) (lf 14161207443) (lf 14161207443)) (node (lf 7852171315) (lf 138550008840236) (lf 7852171315) (lf 7852171315)) (node (lf 876645) (lf 909832140035276850) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 8117459186528457113620) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 79170608939024) (lf 121506840682637) (lf 121506840682637)) (node (lf 483373) (lf 12482953274) (lf 483373) (lf 483373)) (node (lf 1908841) (lf 1062960575552520266) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 9002947946860493013028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3359103) (lf 990899682509815876) (lf 1105927)) (node (lf 7046766601) (lf 92369446043676) (lf 7046766601) (lf 7046766601)) (node (lf 1053955576127045770) (lf 105015709630476) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9445818464107210014928) (lf 990893082218823688) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 774704907479523466) (lf 1135014318951071772) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3154436111) (lf 8855256902879259574312) (lf 3154436111) (lf 3154436111)) (node (lf 16443285653) (lf 1098983323445657636) (lf 16443285653) (lf 16443285653)) (node (lf 16846315707) (lf 8707800028486463782924) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 119859854442586) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025301) (lf 837769590141796398) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925351) (lf 122608835559494) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 9003056024455457079316) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 8855256889685120040976) (lf 1269903) (lf 1269903)) (node (lf 8388976669) (lf 983126) (lf 8388976669) (lf 8388976669)) (node (lf 1925227) (lf 1044957723861254236) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 1044936279760633894) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 819744752043212816) (lf 8117477227315245695044) (lf 1122313)) (node (lf 1044936279962452104) (lf 810733698323693596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8191291231262545068174) (lf 1099000914021089292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 8707854069482969071624) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 981891932693938220) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583670289) (lf 810742494416715820) (lf 7583670289) (lf 7583670289)) (node (lf 121510733439179) (lf 1004423674323501094) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 8707601874500905631764) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13745439023113) (lf 1080943082922508304) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 131948912312366) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693637) (lf 1004413780731969604) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 9002776810074652622884) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 1080943082923016208) (lf 1400995) (lf 1400995)) (node (lf 1459221259480481796) (lf 119853210615894) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 7748263089678137262088) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 1062950678538584106) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8117450191423830261802) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1080943083460100112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1135039055815114848) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 6051198663690790535176) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9740061028098481635332) (lf 13087408144) (lf 8560226106682844512324) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 1134992876326207516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 860280997248581652) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 6272559594774731063308) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957257) (lf 107214463729710) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 94563771727916) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1098983323579875366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975724) (lf 9002758786880050085908) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 702640709794234384) (lf 1269787) (lf 1269787)) (node (lf 135801968418967) (lf 9297978767246163886132) (lf 135801968418967) (lf 135801968418967)) (node (lf 15906709733) (lf 990899682979577924) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 8117369123332002562084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3309929) (lf 1098979476094484530) (lf 1204359)) (node (lf 1368103) (lf 98959536537624) (lf 1368103) (lf 1368103)) (node (lf 14027382921) (lf 122607895642120) (lf 14027382921) (lf 14027382921)) (node (lf 1957999) (lf 9002749773083725561864) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 1335320) (lf 9002947967751213940810) (lf 5033517067)) (node (lf 24741897609229) (lf 119857237147676) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470404365078690807826) (lf 1062972117538930708) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549861) (lf 8560027917512914272268) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 107214464090164) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 8043618180232095678508) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826911) (lf 1044957720505810986) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 8707664924895688933396) (lf 2056383) (lf 2056383))) (node (node (lf 1946378261) (lf 774698303832293392) (lf 1946378261) (lf 1946378261)) (node (lf 8254873651) (lf 8855419039062914973748) (lf 8254873651) (lf 8254873651)) (node (lf 6912794663) (lf 1044957722384859206) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 9002893903664964468772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 8117504239017405317170) (lf 4630683653)) (node (lf 1035927981061849222) (lf 16912449560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1098953083654496264) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946257) (lf 7231925392399170682888) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887652997285959254020) (lf 13087506460) (lf 9003074085033454960744) (lf 9887652997285959254020)) (node (lf 130303739125925) (lf 9297933724652820332584) (lf 130303739125925) (lf 130303739125925)) (node (lf 14161584277) (lf 1004413778584485924) (lf 14161584277) (lf 14161584277)) (node (lf 206716307161192) (lf 1098979473544347660) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 7852171301) (lf 1080958476085887020) (lf 7852171301) (lf 7852171301)) (node (lf 843843) (lf 990896933328093234) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 8560199058696801173524) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084556) (lf 6715425569931664982032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3959791645) (lf 9298140900131284402234) (lf 3959791645) (lf 3959791645)) (node (lf 13282196226605860044900) (lf 1004418179583852624) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260741) (lf 9003056033251550101540) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 107212047671312) (lf 1062960575082758218) (lf 2617368583)) (node (lf 128105521160359) (lf 774704900902060060) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806795) (lf 1004411577950584844) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011597586640) (lf 7674728314962298044424) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5301739535) (lf 11275624488) (lf 5301739535) (lf 5301739535)) (node (lf 7583686701) (lf 8855274917277769089064) (lf 7583686701) (lf 7583686701)) (node (lf 12618104422856248672278) (lf 1004400584578973734) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701))) (node (node (lf 12147925125) (lf 138551552344160) (lf 12147925125) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 102261024309294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925315) (lf 122609640865874) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 8560036937906308562980) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 8855274904083629555728) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 138553095848026) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1099005865245966440) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 8707755006783841157158) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 90119) (lf 3473761) (lf 8117459198623085019178) (lf 90119)) (node (lf 95119098552453) (lf 10469212184) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736546106338197510) (lf 860264503768612872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057873069) (lf 7231790284410349322248) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92918464454789) (lf 107212048171024) (lf 8560235113882099269700) (lf 92918464454789)) (node (lf 129204227498123) (lf 810733701276532764) (lf 129204227498123) (lf 129204227498123)) (node (lf 1513271053890756686) (lf 105015709696020) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007157) (lf 7453151215494289850380) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 13086933038) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225610002451) (lf 1135001672419229740) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725987057755) (lf 105015709876266) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204256988) (lf 7674611227969055965204) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 8855274923874838855732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676933) (lf 1062957277017636932) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 882806693040783396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3244397) (lf 7748515314347014651954) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 8053440536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712325) (lf 1004411577682149384) (lf 1712325) (lf 1712325)) (node (lf 7584210991) (lf 8560036922513145774088) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 756690501989851164) (lf 8560235120479169036368) (lf 13624254603)) (node (lf 59926403964941) (lf 138548935098396) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569875) (lf 1004393987374891044) (lf 14698569875) (lf 14698569875)) (node (lf 1135041812513980596) (lf 8707610877302113878028) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570256915) (lf 1135007172595253302) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273753084066) (lf 9297996777246626889772) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778319) (lf 1099000916034355242) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 7305793440084505690132) (lf 1958111) (lf 1958111))) (node (node (lf 6241361941) (lf 774698307187736592) (lf 6241361941) (lf 6241361941)) (node (lf 138001260044443) (lf 102266795671606) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257831) (lf 1099000917913403462) (lf 15638257831) (lf 15638257831)) (node (lf 3326259) (lf 7674755351953225105444) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 8560280139982768406578) (lf 11074084997)) (node (lf 57727112241189) (lf 8053850136) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 860277698176778252) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584194641) (lf 8560090965708674318344) (lf 7584194641) (lf 7584194641))) (node (node (lf 95118293049483) (lf 981874339434151964) (lf 95118293049483) (lf 95118293049483)) (node (lf 129753983303844) (lf 927833887449923624) (lf 129753983303844) (lf 129753983303844)) (node (lf 1810581) (lf 1004418176631062564) (lf 1810581) (lf 1810581)) (node (lf 8255266907) (lf 8117450174931155845132) (lf 8255266907) (lf 8255266907))) (node (node (lf 83417800140907063963435012) (lf 113262784593998) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 1135001672419835948) (lf 101716973740181) (lf 101716973740181)) (node (lf 942115) (lf 1062954527366152242) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 8560226080294565445652) (lf 3211529) (lf 3211529))) (node (node (lf 1288081172219478030) (lf 810727103535677456) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 434205) (lf 119860592590926) (lf 434205) (lf 434205)) (node (lf 132506789404841) (lf 1099000918584492112) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211591) (lf 8707628905994274553894) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 119859854393379) (lf 7453376426261984362564) (lf 10134560903)) (node (lf 128104447385737) (lf 94568469331996) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 1004418175020449804) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 9002893888271801679880) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 107213926809644) (lf 9731956875) (lf 9731956875)) (node (lf 925743) (lf 11275075624) (lf 925743) (lf 925743)) (node (lf 67626206978131) (lf 1004410480183771174) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615725) (lf 6567779561946705330196) (lf 8389615725) (lf 8389615725))) (node (node (lf 5838675991) (lf 702640708586242064) (lf 5838675991) (lf 5838675991)) (node (lf 30239992635415) (lf 704558) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 129755191378028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 7305676355290286866468) (lf 3326229) (lf 3326229))) (node (node (lf 10805805200) (lf 119856431841296) (lf 10805805200) (lf 10805805200)) (node (lf 1614019) (lf 16107110512) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 5460866824533992112136) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 8707908129171172032550) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3162467) (lf 9002947950159027896362) (lf 286739)) (node (lf 125905424130181) (lf 92362064068632) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503777927) (lf 860277697908342792) (lf 15503777927) (lf 15503777927)) (node (lf 139104396091565) (lf 6125057697579801018376) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 756683911430455428) (lf 1080971122617221136) (lf 8707908145663846449220) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 819740900531290140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595473) (lf 1004411578487455764) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936103172250681444) (lf 6125057699778824273932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7674566190327676371080) (lf 131954482479150) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 92487031319405306755432466) (lf 810742497369554988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567320846489067610) (lf 891817740988891178) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 702640714760290320) (lf 14698127515) (lf 14698127515)) (node (lf 101717040857256) (lf 119858847760436) (lf 101717040857256) (lf 101717040857256)) (node (lf 9003074085041038983332) (lf 1099000917779185732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326247) (lf 990893084097871908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3285391) (lf 9002893911361545863218) (lf 872488965)) (node (lf 100616656707719) (lf 12214255640) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613961) (lf 1004418174752014344) (lf 1613961) (lf 1613961)) (node (lf 16175194347) (lf 7453250292487068925960) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 878296495806578716) (lf 9003002014245277368400) (lf 13624369291)) (node (lf 368653) (lf 1080949679992864796) (lf 368653) (lf 368653)) (node (lf 1810643) (lf 1004400584444756004) (lf 1810643) (lf 1810643)) (node (lf 7986798679) (lf 7305712370893166362636) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1135009371618508858) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 11543511084) (lf 1482805) (lf 1482805)) (node (lf 193520556818524) (lf 1004410480989077554) (lf 193520556818524) (lf 193520556818524)) (node (lf 17249042672) (lf 8560172037099036901396) (lf 17249042672) (lf 17249042672))) (node (node (lf 121506572230805) (lf 819734300642885648) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998013082) (lf 12214599734) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781927) (lf 1004423676739420234) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 8117504231320823922724) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 9003056040948131495986) (lf 11074183301)) (node (lf 2751766537) (lf 756690502392545308) (lf 2751766537) (lf 2751766537)) (node (lf 120410416439435) (lf 860280996711710732) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192107217) (lf 909828288926007304) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95118293049477) (lf 89620667629596) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 6715425583125804515368) (lf 3154468903) (lf 3154468903)) (node (lf 16443482309) (lf 1044957720103157796) (lf 16443482309) (lf 16443482309)) (node (lf 16980599003) (lf 8117459182130410602508) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931262867980292) (lf 119859854393430) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322573461) (lf 98962489376814) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990885) (lf 107764958822468) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 8707854076080038838292) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 100065222246416) (lf 1564833) (lf 1564833)) (node (lf 1024029) (lf 138552290541646) (lf 1024029) (lf 1024029)) (node (lf 15638241449) (lf 1098993770618060882) (lf 15638241449) (lf 15638241449)) (node (lf 3162443) (lf 882806693175001126) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 756694357259911184) (lf 8707755023276515573828) (lf 11208417415)) (node (lf 1044928033423917192) (lf 8855211860285916020764) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644899552838074382) (lf 1062954524816015372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255332435) (lf 8707800026287440527368) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 878304193461829676) (lf 13892706439) (lf 13892706439)) (node (lf 7583670313) (lf 1080956277062631464) (lf 7583670313) (lf 7583670313)) (node (lf 50033349713947) (lf 945860936248999974) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389501021) (lf 7674584206371291693076) (lf 8389501021) (lf 8389501021))) (node (node (lf 12282159251) (lf 819734300642705424) (lf 12282159251) (lf 12282159251)) (node (lf 1396180759362191382) (lf 16912449582) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7047258181) (lf 891820491177246788) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 8117333094534983532580) (lf 3522841) (lf 3522841))) (node (node (lf 417827) (lf 138548129792016) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 981897974907617358) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 828739306377019400) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 8707664936990316838954) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 9003056036550084984874) (lf 1204357)) (node (lf 8412526040113757855906) (lf 837764092583575576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15637995717) (lf 860280996443275272) (lf 15637995717) (lf 15637995717)) (node (lf 1080994218402152620) (lf 7674584199774221926408) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885804043) (lf 89620666875928) (lf 9002947965552190685254) (lf 2885804043)) (node (lf 368683) (lf 837755300651417628) (lf 368683) (lf 368683)) (node (lf 63228026216531) (lf 1004423673115541524) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250566708) (lf 7305649320498383061004) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 936836693155217544) (lf 13087703092) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 102816485367955) (lf 100067101294636) (lf 102816485367955) (lf 102816485367955)) (node (lf 14832853149) (lf 1004418177033715754) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 7674647256766074994708) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 6862945479326081286160) (lf 14698111115) (lf 14698111115)) (node (lf 12416614568) (lf 138550545711156) (lf 12416614568) (lf 12416614568)) (node (lf 7047274567) (lf 1004418178912763974) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 7674728330355460833316) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 8707755013380910923826) (lf 1409392645)) (node (lf 819747502366670982) (lf 704536) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638077577) (lf 1044957718224109576) (lf 15638077577) (lf 15638077577)) (node (lf 16040911055) (lf 8560054936911655288840) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 819744752848519196) (lf 9003074072938827055186) (lf 80999653353768227677749252)) (node (lf 7315234853) (lf 6641602578033813061672) (lf 7315234853) (lf 7315234853)) (node (lf 14832787653) (lf 1004410480049553444) (lf 14832787653) (lf 14832787653)) (node (lf 135805928259766) (lf 882806691430170636) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 8855364991469339918380) (lf 29140480991253) (lf 29140480991253)) (node (lf 942181) (lf 1004413779524010034) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 8707754996888236507156) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 79171280027664) (lf 121506572181645) (lf 121506572181645)) (node (lf 483357) (lf 12483035194) (lf 483357) (lf 483357)) (node (lf 66528037642343) (lf 1062972121162809418) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 8117513238520078680100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1062957276547874884) (lf 1006706695)) (node (lf 101716168335525) (lf 7600815248872875294748) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173196812426) (lf 122607895674892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731837160) (lf 1044936277747367944) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774704907278172292) (lf 774711505823563816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468943) (lf 9297978760649094119464) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269451923604) (lf 1099000915631702052) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846250203) (lf 9002947933666353479692) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 119859854639194) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 12214255662) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990887) (lf 111063493705802) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 9003074038853966594068) (lf 3260685) (lf 3260685))) (node (node (lf 1564827) (lf 819734305072136208) (lf 1564827) (lf 1564827)) (node (lf 11658900732827557789724) (lf 16912449622) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795)) (node (lf 3293515) (lf 1062950678270148646) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271623) (lf 878301992559493136) (lf 8707773037675025088580) (lf 13745036271623)) (node (lf 1400875) (lf 819740897712652316) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 860277698713649172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 9003001974662858768392) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973577) (lf 94568939520044) (lf 1140973577) (lf 1140973577)) (node (lf 335889) (lf 819749693805674540) (lf 335889) (lf 335889)) (node (lf 138003542139083) (lf 1044940128051331110) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 9002749779680795328532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1261021641035644936) (lf 79172890460176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717107859607) (lf 138546787385390) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 936856487451033668) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 828760198977306660) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 1134986279256768528) (lf 1466531) (lf 1466531)) (node (lf 1459221259480481796) (lf 1080983764853325914) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 8117197971152999383048) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 7305793452179133595690) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 8560172049193664806954) (lf 155653)) (node (lf 88255274414891845003001860) (lf 9298239956233342550032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834057990151) (lf 105012756471820) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590572) (lf 6272559592575707807752) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 92918464454791) (lf 927820693310300176) (lf 8707800059272789360708) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 6862999529118679597084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412305) (lf 1004396185324437524) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 6567707499954620760076) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389073414974177288) (lf 107214597963822) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 63225610018867) (lf 94564442816556) (lf 63225610018867) (lf 63225610018867)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 6567806583544469602324) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959660571) (lf 6641530507245635469328) (lf 3959660571) (lf 3959660571)) (node (lf 7010591510958326464662) (lf 102266661453876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 1004423676336767044) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 8560090981101837107236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335431) (lf 3342697) (lf 7305793456577180106802) (lf 1335431)) (node (lf 30239724216359) (lf 376856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908935) (lf 882810539452432392) (lf 1908935) (lf 1908935)) (node (lf 7584211051) (lf 6272640657369000624136) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 1597464) (lf 9003056054142271029322) (lf 9597722763)) (node (lf 59926403964965) (lf 10469769244) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512451469747699730) (lf 1098983322371915796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664461493) (lf 8707601870102859120652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570207763) (lf 1135006073083625524) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 837764095133827116) (lf 133602945163411) (lf 133602945163411)) (node (lf 794719) (lf 1062954526829281322) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069845) (lf 6862963493724590800912) (lf 51129237069845) (lf 51129237069845)) (node (lf 8254873643) (lf 1080962874132398132) (lf 8254873643) (lf 8254873643)) (node (lf 16040927463) (lf 1062958376529264710) (lf 16040927463) (lf 16040927463)) (node (lf 3195187) (lf 8117459195324550135844) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 9002947954557074407474) (lf 4630814725)) (node (lf 1384489) (lf 119853210615832) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 1099000913752653832) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211049) (lf 7674647250169005228040) (lf 7584211049) (lf 7584211049))) (node (node (lf 9887652997286160605188) (lf 927831143905607708) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130303739125901) (lf 819747494782418984) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443400341) (lf 936853736860024868) (lf 16443400341) (lf 16443400341)) (node (lf 2056315) (lf 7453367388276404027404) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496403) (lf 1597560) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171285) (lf 1135001672419639340) (lf 7852171285) (lf 7852171285)) (node (lf 843811) (lf 1004423675128807474) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 8707773011286746021908) (lf 3326211) (lf 3326211))) (node (node (lf 990878240020267148) (lf 6862999522521609830416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389091373) (lf 1135009369001033786) (lf 8389091373) (lf 8389091373)) (node (lf 13282160193960349040680) (lf 990906280049344592) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293509) (lf 9003074047650059616292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 107212852977692) (lf 1062963873617641552) (lf 4764852231)) (node (lf 128104447402121) (lf 6641602571436743295004) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806791) (lf 909832137485139980) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 8117450172732132589576) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 1080971124227833896) (lf 5301723147) (lf 5301723147)) (node (lf 385065) (lf 9297996775047603634216) (lf 385065) (lf 385065)) (node (lf 12618104422856248573974) (lf 105015709843494) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084829) (lf 9003056020057410568204) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 810733704834072708) (lf 131954482544752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 1080966172666970158) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925283) (lf 120959098355804) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 8707610890496253411364) (lf 3195157) (lf 3195157))) (node (node (lf 1826959) (lf 837748703581650960) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 16107044960) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1099005867393450088) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 8560226090190170095654) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 8560199070791429079082) (lf 155655)) (node (lf 125905692598437) (lf 981870486713761816) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 1004379691844468744) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639725) (lf 8117233999950018412552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731907717) (lf 1080943082922598416) (lf 9002956971651933814852) (lf 9731907717)) (node (lf 837764100167843978) (lf 8855247889082935050268) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1513271052884099088) (lf 122607895740436) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727597867123) (lf 7674512144379207122956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114908697043081) (lf 119859854393390) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225878437907) (lf 6715425585324827770924) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555816989) (lf 122607895920682) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 8117333085738890510356) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 7600761199080276983824) (lf 10537361555) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 9297996781644673400884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676901) (lf 1062957271447494724) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 891813892295540772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3260781) (lf 8117450195821876772914) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 138546786975768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15638077637) (lf 909832137216704520) (lf 15638077637) (lf 15638077637)) (node (lf 7449960527) (lf 6567806576947399835656) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 756694358065217564) (lf 9002956978249003581520) (lf 11476787339)) (node (lf 368677) (lf 927827290917290012) (lf 368677) (lf 368677)) (node (lf 16309182611) (lf 860280998322323492) (lf 16309182611) (lf 16309182611)) (node (lf 8121147507) (lf 7231889365801174908940) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 107214866661434) (lf 5570453523) (lf 5570453523)) (node (lf 8929043885775664726162) (lf 113261241024556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827035) (lf 105015709941810) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7453367392674450538516) (lf 1958079) (lf 1958079))) (node (node (lf 6241361933) (lf 8855211853688846254096) (lf 6241361933) (lf 6241361933)) (node (lf 855786745484361882) (lf 113261912113206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911047) (lf 936859785985917002) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 8117477209723059650596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 8707854092572713254962) (lf 10000375941)) (node (lf 2751782921) (lf 138546787385368) (lf 2751782921) (lf 2751782921)) (node (lf 12175256455500754599946) (lf 1004392886252634124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161873) (lf 8707664918298619166728) (lf 7584161873) (lf 7584161873))) (node (node (lf 86321394720901) (lf 981891931620196380) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 92365419561000) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2007237) (lf 990896932388569124) (lf 2007237) (lf 2007237)) (node (lf 8255135803) (lf 8560172032700990390284) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182728842672787832836) (lf 981897981551394894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702591025331) (lf 819754091852234798) (lf 134702591025331) (lf 134702591025331)) (node (lf 106994141370981130044981282) (lf 1062972119552196658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 8707800032884510294036) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 810727104206766096) (lf 1319067) (lf 1319067)) (node (lf 1024053) (lf 13825212494) (lf 1024053) (lf 1024053)) (node (lf 15638257833) (lf 1004423677276291154) (lf 15638257833) (lf 15638257833)) (node (lf 3260743) (lf 9002776811174164250662) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 89619861536784) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 128105521160329) (lf 774704903586414620) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197523471) (lf 1004423672578670604) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679219) (lf 9002920909869565952008) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 810742501865848876) (lf 9731956871) (lf 9731956871)) (node (lf 7583686673) (lf 131952670539816) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278171) (lf 1004411579695415334) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 828752501322055700) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 774698303697911824) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258023) (lf 786478) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 129757338861676) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 7453250307880231714852) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 9664462864) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 138554572243056) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 6051162634893771505672) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 9003074048749571244070) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 8707809052178392956970) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 837761893560287256) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 1004392885984198664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127590573) (lf 6272631650169745866760) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1138699) (lf 107212048367632) (lf 9003056050843736145988) (lf 1138699)) (node (lf 1053944578863022218) (lf 102265050841116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174948497) (lf 1004413777510744084) (lf 16174948497) (lf 16174948497)) (node (lf 112434676557187077582389300) (lf 6272631652368769122316) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 936828446616682632) (lf 13087211566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816619602099) (lf 8855247897879028072492) (lf 102816619602099) (lf 102816619602099)) (node (lf 1567305453124927516) (lf 1004411579963850794) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 9297861653864642740240) (lf 12550627475) (lf 12550627475)) (node (lf 12416630964) (lf 12080382004) (lf 12416630964) (lf 12416630964)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 1044936279626416164) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 7453376416366379712562) (lf 1409359877)) (node (lf 127005875314855) (lf 12482723864) (lf 127005875314855) (lf 127005875314855)) (node (lf 15637979273) (lf 990896930509520904) (lf 15637979273) (lf 15637979273)) (node (lf 16175194343) (lf 7674611221371986198536) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 107212853067804) (lf 8707908152260916215888) (lf 13624500363)) (node (lf 892973) (lf 1134992876326617116) (lf 892973) (lf 892973)) (node (lf 1728709) (lf 105015709827108) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 8560090967907697573900) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1135014320964337722) (lf 14161191059) (lf 14161191059)) (node (lf 3557187621) (lf 131952938975276) (lf 3557187621) (lf 3557187621)) (node (lf 193520556818512) (lf 891817741525762098) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162371) (lf 8707745989688981749780) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 837748699420803088) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 131953610063926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 1044946177043005514) (lf 15503777959) (lf 15503777959)) (node (lf 3178813) (lf 8560226089090658467876) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 9003074055346641010738) (lf 13221798021)) (node (lf 7046766629) (lf 6641584557038233780252) (lf 7046766629) (lf 7046766629)) (node (lf 1053962173398212802) (lf 860285394758287372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 141303419347177) (lf 936849886690279432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 702640716170477700) (lf 107212853674012) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468879) (lf 98967321215016) (lf 3154468879) (lf 3154468879)) (node (lf 14832672917) (lf 1062954526426628132) (lf 14832672917) (lf 14832672917)) (node (lf 16980598971) (lf 8560181039900245147660) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931263069331460) (lf 131954482479190) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973625493) (lf 1080962874132037678) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876163) (lf 122608701341764) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 9003001981259928535060) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 7600878292670588829712) (lf 1826977) (lf 1826977)) (node (lf 3557138461) (lf 14630469718) (lf 3557138461) (lf 3557138461)) (node (lf 16175145129) (lf 1099000918718709842) (lf 16175145129) (lf 16175145129)) (node (lf 3195211) (lf 891813892429758502) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 107212047761424) (lf 9002902928456405270596) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 774704905868115996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858300615) (lf 1062972117002059788) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255332403) (lf 9002947931467330224136) (lf 8255332403) (lf 8255332403))) (node (node (lf 927820697673220230) (lf 11544059948) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 368657) (lf 1080956277599633448) (lf 368657) (lf 368657)) (node (lf 67626072694811) (lf 1004418176765280294) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020088513050675347548) (lf 8117306064141126238228) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159239) (lf 9663873040) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 131948912230446) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 8560054952304818077732) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 8043708236831480463376) (lf 1351843) (lf 1351843)) (node (lf 178127595151426) (lf 8855419053356566134862) (lf 178127595151426) (lf 178127595151426)) (node (lf 15772246187) (lf 7231754255613330292744) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 9002812842170206535722) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 9003074050948594499626) (lf 1335429)) (node (lf 8412490009117514285188) (lf 11543085080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277897) (lf 860285394489851912) (lf 13356277897) (lf 13356277897)) (node (lf 1135039063399415980) (lf 8117306057544056471560) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5033287691) (lf 107212852920344) (lf 8707854103567829532742) (lf 5033287691)) (node (lf 3020251149) (lf 9297996768450533867548) (lf 3020251149) (lf 3020251149)) (node (lf 50033618214931) (lf 1044940126843371540) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549875) (lf 7453223273088327909388) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 927848737702264884) (lf 1204243) (lf 1204243)) (node (lf 133603213615283) (lf 9297978762848117375020) (lf 133603213615283) (lf 133603213615283)) (node (lf 139103053766813) (lf 990896932791222314) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 7748434233061047418900) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 92368640737296) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 927840485727911988) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 990900782491205702) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 8117450188125295378468) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 9002902918560800620594) (lf 2483134469)) (node (lf 1035927981128999074) (lf 14630469656) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1908873) (lf 1062954524547579912) (lf 1908873) (lf 1908873)) (node (lf 1080995317913796814) (lf 8707628889501600137224) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887580933094851559428) (lf 878301993364799516) (lf 8707908158857985982556) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 6862963506918730334248) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482323) (lf 891817740586237988) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393833) (lf 936849886958714892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 786467) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412517) (lf 9298086849239174463532) (lf 64324987412517) (lf 64324987412517)) (node (lf 827459) (lf 1004417078058942514) (lf 827459) (lf 827459)) (node (lf 3260675) (lf 9002902902068126203924) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 1080943082922688528) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1024059) (lf 131953878499386) (lf 1024059) (lf 1024059)) (node (lf 66527500754985) (lf 1098989372571549770) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 8707854084876131860516) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 936857586492899398) (lf 1543577607)) (node (lf 92919941079177) (lf 756690505747988508) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 882810539720867852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085498367919587536) (lf 1062950676256882696) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774704907479523460) (lf 92369915854888) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142328842320922066958) (lf 102265856147496) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 65426781003847) (lf 860280998456541222) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 8560280119092047478796) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626117) (lf 1135026963804553306) (lf 99516339626117) (lf 99516339626117)) (node (lf 828761849185206420) (lf 1080963973643681838) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1892547) (lf 122609103994954) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 6272640672762163413028) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 9297978747454954586128) (lf 1826971) (lf 1826971)) (node (lf 1564859) (lf 14630518874) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 1099000919389798492) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 7674728331454972461094) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541666230281) (lf 837759150552727568) (lf 9002920942854914785348) (lf 22541666230281)) (node (lf 32438747504683) (lf 837755296490569756) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125265038) (lf 1004392886789505044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 8707908112678497615880) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 107213927219244) (lf 1140957193) (lf 1140957193)) (node (lf 925737) (lf 837764092583591980) (lf 925737) (lf 925737)) (node (lf 138003407855819) (lf 1044957720237375526) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 6272640663966070390804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 153933305790484) (lf 1134986279256260624) (lf 153933305790484) (lf 153933305790484)) (node (lf 135802102669479) (lf 131949449314350) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 1004417079266902084) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 7231925407792333471780) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 8855419019271705673744) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 119854821277786) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 8559919828922833928200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539291) (lf 7453367404769078444074) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 8707746001783609655338) (lf 286725)) (node (lf 88255274414894044026257412) (lf 774704900767711256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687883271) (lf 105014367084580) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314358828) (lf 6567707497755597504520) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731907719) (lf 107212048089104) (lf 9002947964452679057476) (lf 9731907719)) (node (lf 102815948431499) (lf 98966515908636) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434513) (lf 860285395295158292) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 828743704692031500) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 1335342) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225878454323) (lf 1080958476085477420) (lf 63225878454323) (lf 63225878454323)) (node (lf 9224371956382669815962) (lf 860285396771553322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 7231889370199221420052) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107144219) (lf 6715317483540607893520) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925158) (lf 837768492509249588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241445) (lf 1044942878508122180) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 8707664933691781955620) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3178861) (lf 7453367409167124955186) (lf 1597575)) (node (lf 30239724199943) (lf 113254932529176) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630345) (lf 1004410478170505224) (lf 1630345) (lf 1630345)) (node (lf 7584211047) (lf 828753600028393480) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 138549404860440) (lf 9003074068540780544074) (lf 10403029131)) (node (lf 3020251149) (lf 131951865233436) (lf 3020251149) (lf 3020251149)) (node (lf 12470512453668770955282) (lf 1099000914557960212) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549813) (lf 9002749775282748817420) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570224147) (lf 1135014320561684532) (lf 5570224147) (lf 5570224147)) (node (lf 133603213598867) (lf 8855274919476792344620) (lf 133603213598867) (lf 133603213598867)) (node (lf 778331) (lf 1062972119015325738) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 936849887495585812) (lf 2023647) (lf 2023647))) (node (node (lf 1946329101) (lf 94567664025616) (lf 1946329101) (lf 1946329101)) (node (lf 102816351084699) (lf 1135006070466150452) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 1062972120894373958) (lf 16577798375) (lf 16577798375)) (node (lf 3227955) (lf 8707755005684329529380) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 8560235103986494619698) (lf 9463472261)) (node (lf 2751782949) (lf 119854821228568) (lf 2751782949) (lf 2751782949)) (node (lf 58829174300683) (lf 860268902083624972) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722695761) (lf 7748434226463977652232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720907) (lf 927848736091652124) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 837761893560336424) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810629) (lf 1004417077119418404) (lf 1810629) (lf 1810629)) (node (lf 8389615707) (lf 7674728317161321299980) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496389) (lf 16912449571) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 1080958476622889004) (lf 64324987297813) (lf 64324987297813)) (node (lf 942187) (lf 1044940128856637490) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489035404) (lf 98965710602256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389091357) (lf 9298239979323086733370) (lf 8389091357) (lf 8389091357)) (node (lf 13282196222757368004648) (lf 1004423677142073424) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342661) (lf 7305676356389798494246) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 107214463729699) (lf 1098992670636671056) (lf 4764917767)) (node (lf 101716168319113) (lf 6715389547731715719196) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523106831) (lf 1004413776973873164) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723143) (lf 1134999476013858856) (lf 5301723143) (lf 5301723143)) (node (lf 3154452497) (lf 113260972589096) (lf 3154452497) (lf 3154452497)) (node (lf 1794139) (lf 122607895887910) (lf 1794139) (lf 1794139)) (node (lf 8389615733) (lf 9003074034455920082956) (lf 8389615733) (lf 8389615733))) (node (node (lf 1237015) (lf 138549404860536) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 1135009369000722478) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990851) (lf 122610311954524) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 828755800930730020) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627507527822) (lf 9297996761853464100880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 983136) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1099008064269221996) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 8707800042780114944038) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8560226092389193351210) (lf 155659)) (node (lf 99517145063557) (lf 85768349646872) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 860268901815189512) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091621) (lf 8707529810309797806088) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11342520453) (lf 1080953530431176720) (lf 8560280149878373056580) (lf 11342520453)) (node (lf 1053944578930204834) (lf 9297969746852769595420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16174948559) (lf 882810540257738772) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867109) (lf 8707529812508821061644) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114909770817677) (lf 13087014958) (lf 114909770817677) (lf 114909770817677)) (node (lf 92487031319406406334308386) (lf 6862999537914772619308) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725718605853) (lf 882810541734133802) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 8560054943508725055508) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 702640713149677584) (lf 10537361547) (lf 10537361547)) (node (lf 101717107974313) (lf 113261777895476) (lf 101717107974313) (lf 101717107974313)) (node (lf 16443547813) (lf 1062972120760156228) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 909828290805055524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3309933) (lf 8560172053591711318066) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 12080021528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027366537) (lf 1004413776705437704) (lf 14027366537) (lf 14027366537)) (node (lf 7449960495) (lf 828755799051681800) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624270987) (lf 878294296783290396) (lf 8560280156475442823248) (lf 13624270987)) (node (lf 3020201997) (lf 8043708243428550230044) (lf 3020201997) (lf 3020201997)) (node (lf 133605361344659) (lf 1004396186398179364) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 8560054939110678544396) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 981891933633462330) (lf 10134659219) (lf 10134659219)) (node (lf 8929061900174174208146) (lf 11543429164) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827023) (lf 122607895986226) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 7674728321559367811092) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164980977407000588) (lf 774698308798349328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998078634) (lf 12214517814) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911015) (lf 1004417079669555274) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 8707773020082839044132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 9003001997752602951730) (lf 11074117765)) (node (lf 7046766631) (lf 131949449314328) (lf 7046766631) (lf 7046766631)) (node (lf 12175328513094792527882) (lf 860278797688422412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577312605488510992464) (lf 9002812823478508863496) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95117487743109) (lf 107212853477404) (lf 95117487743109) (lf 95117487743109)) (node (lf 129753983303820) (lf 1080956277062221864) (lf 129753983303820) (lf 129753983303820)) (node (lf 1613973) (lf 1004423674189283364) (lf 1613973) (lf 1613973)) (node (lf 16980599027) (lf 8707745985290935238668) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931263069331474) (lf 113262784675918) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 99517816152213) (lf 837768490630152238) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892581) (lf 1098983324385181746) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 9002947938064399990804) (lf 3260681) (lf 3260681))) (node (node (lf 1319063) (lf 8855247882485865283600) (lf 1319063) (lf 1319063)) (node (lf 368669) (lf 131955220676686) (lf 368669) (lf 368669)) (node (lf 16175145189) (lf 1044957723190165586) (lf 16175145189) (lf 16175145189)) (node (lf 3293511) (lf 7231925408891845099558) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 107212047581200) (lf 7748524331441874059332) (lf 13355786375)) (node (lf 828755251310133384) (lf 8043555121041219354652) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 1044940126306500620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896979) (lf 8117504215927661133832) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892722831) (lf 878300894926897196) (lf 13892722831) (lf 13892722831)) (node (lf 368681) (lf 138549740404776) (lf 368681) (lf 368681)) (node (lf 67626206978123) (lf 1004413778718703654) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389566573) (lf 7231862348601457147924) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838659603) (lf 79167924404240) (lf 5838659603) (lf 5838659603)) (node (lf 1396180759362289702) (lf 16107044910) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 7315726437) (lf 134153237889140) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 7674611236765148987428) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 131951059927056) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 16912449656) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 6272523563778688778248) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 7231925411090868355114) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 8560280135584721895466) (lf 1106053)) (node (lf 125906229502117) (lf 1080956277062172696) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027382981) (lf 860278797419986952) (lf 14027382981) (lf 14027382981)) (node (lf 1135039063399416036) (lf 6567779555349635563528) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 9003074065242245660740) (lf 2885787659)) (node (lf 1417261) (lf 837755299040804892) (lf 1417261) (lf 1417261)) (node (lf 131955422773392) (lf 1004417076045676564) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724918087124272316468) (lf 828752500785184780) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 936836693155233932) (lf 138551552344110) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 100617462112403) (lf 9297969755648862617644) (lf 100617462112403) (lf 100617462112403)) (node (lf 1567320846287716380) (lf 1004413778987139114) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 6346436645261274316816) (lf 14698111123) (lf 14698111123)) (node (lf 101717040857256) (lf 131953475846196) (lf 101717040857256) (lf 101717040857256)) (node (lf 7449944167) (lf 1004417079401119814) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 1062950678135930916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7748524321546269409330) (lf 2483101701)) (node (lf 127004935774343) (lf 1135009369000722456) (lf 127004935774343) (lf 127004935774343)) (node (lf 1908945) (lf 1004423672310235144) (lf 1908945) (lf 1908945)) (node (lf 16175194319) (lf 7748398197666958622728) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 810737553593761820) (lf 9003056057440805912656) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 9298239962830412316700) (lf 7315234829) (lf 7315234829)) (node (lf 2007251) (lf 122607895871524) (lf 2007251) (lf 2007251)) (node (lf 16577880247) (lf 8707664920497642422284) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 11543707692) (lf 3557187605) (lf 3557187605)) (node (lf 843877) (lf 1004411580500721714) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 9002893894868871446548) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 9664053264) (lf 88521223348365) (lf 88521223348365)) (node (lf 483381) (lf 113262180548666) (lf 483381) (lf 483381)) (node (lf 9076870068535266164902) (lf 1044957722653294666) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309885) (lf 8707800041680603316260) (lf 3309885) (lf 3309885)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 936856486981271620) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 6862945485923151052828) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 1004400582834143244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419347153) (lf 945857085945036808) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 774698310208405636) (lf 1134996726765027356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 810740298346299432) (lf 7449468971) (lf 7449468971)) (node (lf 16443482261) (lf 1062972118612672548) (lf 16443482261) (lf 16443482261)) (node (lf 16846315739) (lf 8117504218126684389388) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 138551552344150) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 1135006070465789998) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876131) (lf 108864470450246) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 8707908119275567382548) (lf 3195149) (lf 3195149))) (node (node (lf 1269911) (lf 819734302790434832) (lf 1269911) (lf 1269911)) (node (lf 8389042205) (lf 786518) (lf 8389042205) (lf 8389042205)) (node (lf 1080992019110461608) (lf 1044956072647655516) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244363) (lf 909828290939273254) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 878300893047848976) (lf 7674755369545411149892) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 9297933718055750565916) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297862) (lf 1098983321835044876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 9002956938666584981512) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (node (lf 925741) (lf 9298239969427482083368) (lf 925741) (lf 925741)) (node (lf 104576584825608357357895706) (lf 990896932522786854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 8560027921910960783380) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100065692762246) (lf 79170608758800) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107957911) (lf 1135026961187029038) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852630117) (lf 909834889686761540) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 8707628904894762926116) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 8855364976076177129488) (lf 1368227) (lf 1368227)) (node (lf 178125514752004) (lf 981897976518230094) (lf 178125514752004) (lf 178125514752004)) (node (lf 9224444023324234301610) (lf 7453115184498247565320) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 990893084500525098) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 936849889508851762) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1080958476085461016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712327) (lf 1004400582565707784) (lf 1712327) (lf 1712327)) (node (lf 1135037413930598572) (lf 8560027915313891016712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2885902347) (lf 13086605336) (lf 9003002008747719229510) (lf 2885902347)) (node (lf 7315234859) (lf 113260167282716) (lf 7315234859) (lf 7315234859)) (node (lf 63227757748243) (lf 1044957719029415956) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104664576181) (lf 7674584201973245181964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 107214464008244) (lf 1543675923) (lf 1543675923)) (node (lf 133602810945683) (lf 102266124582956) (lf 133602810945683) (lf 133602810945683)) (node (lf 16980353181) (lf 1004423674591936554) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 8117369114535909539860) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 8855193839290336739344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3959840811) (lf 8855364995867386429492) (lf 3959840811) (lf 3959840811)) (node (lf 7449927751) (lf 1004423676470984774) (lf 7449927751) (lf 7449927751)) (node (lf 3359023) (lf 8560172045895129923620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 8707773027779420438578) (lf 4630618117)) (node (lf 1035920284480454790) (lf 786456) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044949476048404616) (lf 1062972116733624328) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1974385) (lf 9002776794681489833992) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 837759151358033948) (lf 9003056064037875679324) (lf 9887652990688889487364)) (node (lf 7315234829) (lf 94569274638376) (lf 7315234829) (lf 7315234829)) (node (lf 14832787605) (lf 1004411579561197604) (lf 14832787605) (lf 14832787605)) (node (lf 1693419988264583272) (lf 945857086213472268) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161436819) (lf 1597536) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412501) (lf 1080958476085805100) (lf 64324987412501) (lf 64324987412501)) (node (lf 876647) (lf 945860937054306354) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 7674755343157132083220) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 79172890640400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3959857181) (lf 12483231802) (lf 3959857181) (lf 3959857181)) (node (lf 66528037642341) (lf 1099000918181838922) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 9003001990056021557284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 990900782021443654) (lf 2617319431)) (node (lf 128104447402149) (lf 8855193845887406506012) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 882782499154460684) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 1098979473275912200) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1171471) (lf 107213658374184) (lf 1171471) (lf 1171471)) (node (lf 385069) (lf 837761895439482920) (lf 385069) (lf 385069)) (node (lf 47834326425623) (lf 1004396186532397094) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 8707854071681992327180) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 1135026965952036954) (lf 10537312389) (lf 10537312389)) (node (lf 1098979476296319140) (lf 1135007169977434158) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892515) (lf 114362028589136) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 828753601907441700) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 102264245534736) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 131956025983066) (lf 1564855) (lf 1564855)) (node (lf 7449960523) (lf 1062977068226936936) (lf 7449960523) (lf 7449960523)) (node (lf 3457359) (lf 8707745999584586399782) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9739988966106397196292) (lf 878304191582781456) (lf 7748569367438147846212) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 10469359644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092016033906830) (lf 860278798225293332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 9003074032256896827400) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 1135001675037114412) (lf 44531361882121) (lf 44531361882121)) (node (lf 925713) (lf 11543101484) (lf 925713) (lf 925713)) (node (lf 9224371956933029675210) (lf 1062954526560845862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 6567788569145960087572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1261021641035644936) (lf 6198808649475800924176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 100617327796375) (lf 1135039055815114798) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564517) (lf 945863686705791044) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 7305712384087305895972) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 1080943082923098128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1876165) (lf 1080983765390327898) (lf 1876165) (lf 1876165)) (node (lf 110016824881924623630630956) (lf 8707493781512778776584) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244381) (lf 7674728333653995716650) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p37130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec194432d83f60cb2258c3f1096108ee0fb823a870b0f7c1c2438987be0e22198c1fb06610cae0fd832a865f07ec197429583f20a5220ac3ed082911661f7845888b70fbc22d45078a5a141a281c52d0a05140629685008a0b14b428251dd87da47728e1c58d238545ee2c7917aa33307d48cc5201885604528ffc123062247f68c18152a3c3478408c51fb82fa47e6404876f90961dba8fbc04307f547d60a991f3a3220fea8f8c125238947be3d887f5901e1fd23d7c84b0f5d47b611d823d002e153c10f51eb8d2e47a61fd91e78f8a21028f2c1232389478e3b48840a3c301c411f51df8336441a8eec0750b6a10528edc1fb0daa1b3c19843fb87c60fea8ecc55d004e08fa299c5250a6543360cc90cca3af153c06e51d58daa0eba29ac5250a69474e31a86330ad547464048849909621228e7c0d10389383670681ab035a37aa706ce0d034e37ea8e6c5ab0bad463e2c8918ea38b0f8c021815123220fea54dd1c515360ee453a51cb831e032c0de51c98e62184c38151558e6245548dd856aa38f0fbc2fa856aa38b0f3c1dd8b28a387013c16380dc87630f741d851c18096024e03680928f3b1ee43ce51bf83320eca8dec06d048146ee2d985af0e5d0c460f98310a3731b541d84bbf95520eec5df51b78bba07c41549134a2ab1cc48aa51b583ea163406e860d0ad546ce411875190061d428d8c1f70b5608f21d9c3dd076546be1ee86d5076546b60f480d1022d08860fa858f06a208828d5c5730b8d46a60f8809704fd0fde1f183f6a34f07c404b828487fb0aac1fe51a58ae60fea8d1c1f504b60e241214df38202040c6f951a180a605928cfcbdf17da142c5f250f187ce178c878919a87f300fc1fc519d87ba19ec33e83aea33707c4051828487fb15e42ee83e303e2025c01f82850f2a0ff23e2c8030f8946662c88055043d465e2c786aa8ed3200c3b45195809e08628c9c04f044146463e3876b8f721daa8c7c05501b946362ac855b0dc143862da90e0a317034406581b700e200c28bdc1f506b645ea8c4c3e307f315e41fc518781fe27b28c2c5770dde18128c1c7a30ec546061f6852f082945fe05182828f4721443d1411b966617ec5f441158236074408a517d83ea0d548bdc053043d45e68bc857f0af6425a8bccfa10aee3e8a8bbd177210a15f485c51778aee15e48435175827e12c28b9c03907f201fc8b8c74b0f7d45be2c380dca2db00e41fc515b87da14bc8ad8cf0a2d700c48738325071145a62c391678582459602780dca2c702ac22b479f8912120c4f4477590b61e7a368c8570ee917b636886cf0ad508762f6863c81bb07d410e40d981b2006406e423f83ee08fa8b0c0ab08b143860fb90e0a2bf16142eb515d8156116a8adc0750829456636b84a90a052036407880ca2af013486c8030a2ab18cc39751538a5a0f7436f872e838f13a45ea41c5838a07340e351358a9a44d43025151867e048c0a9514f8aea08128a6c5a300d210328a5c203229302043c0874b90a61d2a8a3c6d50e5d45164158782a2871fc442d876ca283095c101513f8dda181289ec03301fe02fa89dc7370f7944e612a8299040544de2a69135904e2144409513383da00f415e8206a263176c300512f83da0d0c1508206a25b17741558600a2570fe4894c605224f1f04415c845105544961a191238dde1a623cad1230f291cfe39f883f0d311f4e3e9912390a21ef2890c1a90185447e2be804307f9447632a86510e5d446e0928152a23315fc1a38206a22f072c299877710b6201288ac3e90cd60494253511382a644463c2876790661d9a887c1a9018944360b586af03021b0c885c771101e2132884c1690d620dcc36187ad10b6211a883c6d30a0544162c3821aa20302ac2f484590a5e11f438b871f0ca21c1430b460787de4402301c6070a72180a331d0d902c9197632e87170cc5440e2ed8604a20317d405a8458a1fb1b741d750f38ad618f433d872ea1b304c409781e6a18f07d41aa825b04311e2e3d1885110711c2e87e878a836f06c40db80cb03ce04bc86347098e121c4c38550c783ee035401881b1036e431a3c9c1fb06a64362004c009000643ca23dc52f08f51d1e3a387928f9f200c3e750efa1de1e523e4c8510fa51cde39b87c8800f001c000859d045d43d60038005067243d287fc7c921fb214440e50fb90a21e5287cc7cb0fa93ff62ee85db1ff91fae39f87eaa1ef0024000881f8b36102a39dc73b103d43d61cf866d06251f2e39d87caa1e7176c227478d8f1a214c3d250f1889e1d0c3cd50ef90a2209a3edc8530f191d0e3a187daa1db1e344298796a1d721443c550e98f4e1e6642287988ec307d41104621906e1d8230ec6210aa21872873c17502e600c2872c6d30326140a871c65f0b061982870c0750481437e1a5813306594376042808b0061436e76080fd1cb14366099867d0659435e0e781d7038543560fb80270aba090a869c1d103b2070a868c3750729080e0f68202a19f07dc2ad83230485433638d8713050e0eca449c71b0e2606441d8487590ea244c17488929ef7433419c83431ef543367cc83352045432e325864d20a1407e80f83351f2121d617582ff10e9432603890c780e6079a4dfc2eb05fe26fa862c25b05a13a0686290c7006600dc74050c7a18a380c01e8deaa18b00d401d80411bd9) (ReplayFast.packedGroup 6 0x4bde2c7821ea5eb0f7c979c06d047544fe249913ea5e31b2440b52ef808a4bb61fa922d0405491e3429246a5d73c9c83383471f214ba602081fea5cf1c54392865aa5cb1abc0b584e48fbf038c3ef8534a5c7017c01c808322e345c41fb52e18d5e05ac0be876d0ede1dc43f88809109a139429a86c3080612042dc843ea5bf067436f850281d703ac0768030a5bb1ae41c652db8d6a05c41b952d982d61abc27152d78f121df296ac3030d160d92969c58107f54b462858be09cb7396c12c82531f29396e72d82551c311c3e404880b109220d4361870f0c9d4b3e29a92c30f662042966d0e700620c5c1c452cb86360ec2964c01701b5455e05481f922ad4b1e05480daa58b10dc13c52c382d21ac41b9411b82362f92508c50b14214b0635786c0827b05a48fc4139827a04e40f352bf82d647e295ec0170042036a932c0f30c6e499295dc19107654ae638986d90dba438c2b5529382e24a4a95bc34f24894ad6199929b1ef54ace05492b18bd60a42957c291015a02a408b52aba55627c2956c19123714aae5f3848917d54aa60b886b503961ec41b852a78b121aaa952c05f04614a8e20f847ea54306043b887b0a53f2f9c2888aa8a53b05cc1c247df88de1f7c405529b82660ca294cc7b30e214a5e1f883ef0a014a560c881c0a5271ad41b8529180460592947d28b03011f8e3bc87e2a51b21842b5528b8ede1dda944c57307f54a1e0ec8504a50b1cec40a52838ed21e6a940c3fb24ff02fc93ec75f0f8d49ee39d87bea4f301e411185b904ed49de0488118a4eb10f433052738dba0a241d9524987ba4922926c613249949c60ec8118a4df120408a526d8c26197a935c19d07614976143925ca4d316343b052678fe62022932c41108f9498e91683faa4c3014c10f525f8fe2201429a525d864200c292dc06d006149660c6818f21b9495e03c8180a4ab06340c78030a4a706448d752518e2a1c74383524f8ebe20c2926c6d50e0d492e318846ea4931b641d892478d021cba922c0530ec1490e39d8780a48300fc061523f887209da91ec5f3052948ee36e83b2a4731cd43bf8206a46f17ac14752358fc2206a919c8190fe613928fcc53523f20602414c73b105148c603c822304e548be102922d8f121f1a045c08b019e0452915d0e7071548a636f8506a44f175433052258c2215aa911c0cf019200c2910c04d01a9487e0768118a43b024408a521b890248662ea865ca42f01b411f521588520462909c5ab047d48460b58180a41f163410d520d83b2044a905c1870a1e1b1c27b5209833a1b7c28247fd8ee61ff2903c80d0a694816025821ea40702ac06d51a58da614128d1c7350f79462e025916aa2ff1f143bd51738f3a1df28b6c05322d7161c10f5155882a10fa8a8c5830bad453e0e5881aa27f18dc23e51398afa47aa897c583239944ae0258218a24b125432e5119827e1a1c19751018b06440288bc1f722a9443e026918aa1e3468c11f486187be45aa42fc525222d21761f1912a90b70f8c8b948598076443a42bc57f224921562bb913e90a700e48d24851814643c2425c3e322d921162f1917e903f0f9440f483780824462407c57f225d200e0f6914e8ff7010c8a847bb8aea44e20ffc1ed03fd0a060f88280850b07c4142428383e20a0a204c3e5081110361f2840c846307bc118422d83de08b2117c1ef045d08ae0f7822a889f0f9c227420583da0812100c1ed040109fe0f8827e840f07b4103431383e60c4a187c1f3061d0fd61f183f4894b0fa4252440b87ca102a250c3e90941128e1f484a289ef149c27b446f8a5611ba3bcc7bb0ef11ece3dd87b28ee71eec3b941cb901e072a3f0c80f0fc11ee640787fa8ee3203c3b840158f7200523c4c7b90f111d7e3dc875e8ea71ee43a947ab8f721eaa3a0c8030e811d76401875c8fdb200c3f64835906e20d23efc8370fbd1fce42587f2907f215c42a481790b6205a3a2c85b0e891fe642d87f88fe3216c3f847dd90b61f723d6c85b0f5920ce419883e900320cc40047ff908a1ffa3ebc8450fad1e8642287a08eb321143ac47e590a61f92409c85110251cd642887348fcf21443f3471190c21c4240dc85f0e21206642e8710902f2164388454d902e153240ac8150a99204e409854c8efb206c2a6477b903215320e5c77b03951de63be81ca8eef1de40e547458eee072a00ac74500291d063a080148e7b1cf400a47398e72005239ac7350029138629484e089c714a427144e58a521392239c52b08e511c62958470889b0f9c226445187ce1142225c3e70895129e1f484a68a63149429851df8a5a477a8eac3dd23a9441e2969106a38309748e051bd83ee46f28e3c1f9238d46e61ee91b8a32707d48c9519583ea46528cdc5e32335458e1f79162a2eb1a1c8ba515d87de457288fc3e3223d44ce2bd9132a20b07d4882516187de45828a6c3e5229945662969158a1fb0f7487e50e58a3a4392863c053218d087e0fa821e843307d410c421b83ea086a23fc52f08fd0a360fc828c852307e4148428f83f20a3a27fc52d09fd11761f7845c88af0fbc22b445587de115286fc1fb21bd11e6297847888ef14bc23b447d8a5e11f21c3c3df070d0e2e1ef838a871b0f7c1c643b587ba0ed21d7c3dd075d0eb61ee83ac848307dc120423d83ee08f2121c1f704850a4e0fc82928653)) (q (ReplayFast.packedGroup 6 0x25c05f46718ce237049958c2526af4bd41308d52a6574cac9a8cc3d25ea09846b5532b860a4d42616c045060e30b415892f5048a4caa9a8c04526a2091461493558e6e4d4e3de83faa6a3011418382b126551f2e182804507c60c1c0f988150efa1f2c3c48c29048a4d3e158820298534bfc1ef823b047a4bd402c80210ab230a4616845919f7117c40f4305808a0f8c18381f30bb60ac467d8305268f33cc3bd4307a5fe0f7c2ca859b048601b4614430587ba0f7c18383051755370633892ff0e5a1c6c6098cbd19aa4bd42cd82450cb619242e288211056370466085db16de0b7c3004dc1a67a32b42ee829f0c0119c697f83dd07be19c41228257047608f465c8cbd19aa016401085590b2a00e414a8cad0616330422c845f103e1cdc3de884a861717741f181f307ba0f7c05183fb0f7a204c39a830d06162eaa338d2ff0ce235cc65e804507f61f1c3c493468ce3370465c8c0719aa36b43388cc09b5b00e42cd806107ca07cc2ed83fb0f7a1f1c3df873710261d4c6d646718072301c2cd806107ca07cc99e8cad0bba4d14411877b0b8a171c33b86750ce2190440d87f507f61ef43e387370ea6103496c8082a69b12f4666534b8ab2090a9a2c03919e537062cd806107ca4bfc39681e3006e4d146048d8b268e37043bf87870f02343c39b87510e764cf440f80810b8a11fc9a4c0f70c7e121c24b8d7aa68f0cd44015345806e4d0e2cd806107ca214c3e387bf0ea61e2439d93418102080c17c85c4a67f166c991533d87ba4cee2fa80b505294cae10193238f02481e39d8dc58c9217126e0c59b00c207cc2ee82a504061dfc3c387810e6e204c3a88dad8e76207c20686770cea19c404185c50b8e18a46ced2d90fea206a6ccc037067a200a654c59b07ca1cdc409881f0bc6177422f84591b7130c692185c49477177440942db9476085c97f8433185210ac0f1872d08fa12d42639323186230d46548c2d05b6071a5dbc76902a52ec62f1844e975b096c8be4a3b842e4bfc39681e3085611f49958a3b085610c410b92ff07be12d42639323176e0b6c6ce8d9909d228f45f08bb102d64b0c35791ee85b7085c97f81e30e5a11f41ef82db147a2f745f08bcb17624b0c23092070f610b6e10b92ff03c61cb423e8bad05b52ede6d68db500f21cb40f1871b03a6198408c81030c9a27ba5d6c4611b810b6e29483dd07be2edc5d68b6917a228e40c586cd0d6a05c496187b10f5e072c16d88189b8337142748dc0a66f13a45514bd988c227a25d7c9b705d627ba51dca3b07be085c97f8baf02d20f745dc932317aa062c5b5872d03c610ac23e8bd917924cdc96153398ab60cc299bd3330f614cd612d8d68a66714ac07481caa6630a34683532f851e341a888c12306764442996c7410f0d4cae65493238e46076c25a84c70a054bfe1ef8ce98b6a01d41214ca987be115422b8c7f8ab2008412148378bd2457210bc83718fe085c2678ce89023008406a4217842e32a4022858125fe0ccc1fd87c70f1220441034d038b0233ee0228ce099e71f141fd4ce581324c8a23ac4750c0d33869318206982f13e48ae483799e6305c3c2883325fe0ccc10b8ca900821e1c3b4815319f6338441b8d0299c34bfc1998ce107a61a6241bc83719c933ee10b8ca90b0215d4674843119f5305e40882171952010497f8333040e16042ba8ce919f610d460b4837842e32a402081ed25fe0ccc9968d030afe4cac9978836a657085c6548cf300824bfc199932b0f0d305e60b821719524bfc199881104a64ba2996c2171952010497f8333099a33a42c0932d0f0e081c997c2ef04094cb610b8ca919e6010497f833326571da40d58152a653069c0a953278f621dc40be53238f0e1d740614cf787be0e62672c4c919ed33863368ce519c133ce092812319e63384990c3dd07be04fe09f8687066133fe2f4861699cb0f741ef86650cd60cc409f8cf299bb20ac2ff4c4fa61202fa594c003000a0a1487483129023085c654829705760a844084a1b8926046210bc21719c91ece1ee9304842f085c97f81e303a6076c1ab834906aa340c6708c7f0f66313c0de81a7143633a48c78267182e044415980fd1301286e0d3866d02464bfc19983e30ff61d8c3b387a30f860c4c1fc839f102333fc9928cdc8f674bfc1a48ce106ae085c1ee81e303a60f7c991826704d24c849928cdd05360e7c58c8afd14362ca417492c3134a1ecc08c8811090214d4592532587ba48da595c29b073e2caa990ccfb1a061c8c396871b26414c8e02792ff06ae340c10b87230e5a1c6c8b791c319f64c8632d8cff0e06192498fc6ef056a2d2210bd2ff0e460f7438d8209042e4c7c8b391c319ba33fc67283570692340c3818ce10dde0e7c57282e516cd4c7e672931f18fe313c97f81d303b60d5c1a481bd19c2069c97f820907ba4c841618cdd073e295c1728a7ca643340c391871b19fe1c0c3778a8305ca298298fd2ff06aa339298ec56f26371924300531985d22d5298bc67d06554c562c682c723254c4e1dd8b8ca623025c061530f8af22172986c39f0bba469a985c39f06254c263ac8782a60f0f7c1ca4a8f950a0ef4547530581520a32888c1512222200a981c06108194c0633b812d09494bfe1ef839519c94bf61ee83df06560ca42a9801b043d4bee3368696a3df47bc27252f98096) (q (ReplayFast.packedGroup 6 0x35ac30d863f0b8a0a6c1cf881d21f60a129b9c03925fe475c12d8245009e4dbe6ab8c5900c24c8a8ebc3df0476005c8eb536d8f9630829b4c2e915f133ce6798822a3af0f7c8eb823ca66b1f2c9b680390086303c8638c20a657163c1ad87609b4335ac6ab859b1b8930e661c83df1b42153c11e82112655368699a8da09b4b156430f4da187be08ec00b80dc9873301c6c38da51a424bfc6d087cb1872018401c81e303a64da46ef858d058e31bc08880fd26de4dc69b68080a6df31bc3e58c3901fa0f740e981db048a33846b48d47175a0e7c64e81bd034e26229b4cc071b0e369469092ff1b421f2c61c806100720f7c9b79369048a08ec11e8ce1004215642ca8d47061636d422c845f26aa102a9b7cc071b0e1f2c61c803926db1d4c9b5c7c707f54da63e58c3900720fec14b92ff1b421f2c61c8061007202043e0882b05fe3694690935d8bba18026d2d2ff1b421f2c61c806100724cf46da93571bbe176c1fd87c70f821d4c4158c7f052e0b043008c6f05fa4c8a63fc3dd07be0a3c63f828c980f301c6c3857d1bc64bd46d2535785864c9297ac1f707be096c1ab91ec9b4b35a4603c1f707be15cc2b88d91180e47b4662c3571aa5301e12d8d528f97097497a42a585b60a94183c3070aea15cc65c43079b0e160466842a585b6085c15287cb198a0c1c6c380451ad2301c6d282baa6930ba455c4da584a630e2689c72d0e363692614c5590c2d0c1e10b82db198a0a943e58d1326920a943e58cc50ce201141f181ed07ba0f7c1228257047608f497a8ce1060e00842ac8c1d052a19b460d93570efe1cdc40985e318514d5e1ee8295101e306a9a4c21705b64d229a5c36726a20d7a9a4d2ff1ae6166c9ab8c25006e018412b82050efe1e1c3c087370ea21cec20580810b8a117c9a44d13842e0b6c6628d13054a1f2c1ef934b008a0fec3e38789040a081c1228257052e08f497a854f0ab23104353861ea6970b6c10b8d910b121a9c9a5824504ae4bd4612534b842e4bfc16d8d730b3607b41ef934b0efe1e1c3c090fb0ea21cec2e2863f0c2e18742ac85e90bd60a5c1218d771a1e01640368845184a00dc1768080a6970f7c1028201006e0a5c612861f00da4d2a9acc2a11a1d4d461ee83df02660cc29a3c16b25824d16885817c998b32e46628cd0a67318fc2e253318bd24582662d2ff197a4cc41228cc52672304a9a1c7c507e933162cd806107c6214c3de87370816117c3df873b0f8e1d4c01c80810b8a03dc243863f092e3312998c3df073232d26d2c4390cc1344e68982a50f96369497f83df072a355a6d2d3311b494cfe0308082a6630f7c9988671048a4bd41c98c20a6634cfc995d3071ad14c8e07e80809b4b0f7c1ca8d529a97158435547cb86664d9c3e58cb9066a34c23e5c7cb0666344e9838cb4995303f4616c7350eaa02ea3e5c333066a1f2a603c26125e91f2e9b38d470f96091412b92f518391f2e9778297264a0a84683430587be0e4a152c2a5060a0ccc9b387cb180e334419e8d46980f0ccc9b392ff07be30b465e8cd5196219b499c8cb51826301c1228392985b0ccc9b392ff07be0cf40228d351a964da411d824526d64d3a3e5ccb9067a34c2182d2ff060a35cc6c38cb91b16166c9ab8c2504ae00dc9918204860b0a9497f8ca90cda4cac9988cbd060a095c9ae8d98860b4bfc6d283050f9630b42ee933d1a254cc6995933119aa4d4499fc04504ae4d0a998d32b0b3619b40f983e307ba0f7c99893391826018401c8c07048a08ec11e80210ab20a5465685dd06161dec6608dad8f9e4d6422c4c07980e166c0f983e31b5a330499e8cad0bba4d143bd5339a5ea098465a53318cda0f741ef8671048a095c11d823d25ea1f2c01085590bba0a5460d4ca9854a32a46688d47008a3384997c245057532a697f8ca9197a34d46d2804519c2091410287870f8a4622654d32f19c20914654867119a932a667082452642166c1f183dd07be19c4664866b1952090c2ac855b066200a4099829518f632b402181f10bba4d1a654c3e307ba0f7c02c8021004601b41988c130ac2214c14a87bd195a07c46544ce187ba0f7c11d823d00464ce2338c0450577498c10242a5a5fe0f741ef867119c20a94199932f0576008c03683310ab619f411e8d911b52310466c8de7048a00e499842bb854a0ccc99783df0476090c1228595267e32e46c582bb2646080299fc3df0476091419992ff26de4cfc9b68cbca6df33549b6c04526bf498c401533f87ba0f7c121855b066204cc2ca823b048a0ccc99f8c7b240f010c1fd92070f7d4cfe0229331a67e200a997d2ff07be34c469a8cb11a9601149b4823b048a4dac40142a5a5fe0f741ef935f262e4d9c6588d4b008a4cc42ac9369047609149b58203052e0a94997536b848a4cfa9b4d3310ab201141ee802100da0a5460e8d0704ae4cfc1528202a66301141ee83df047a090c1228021267e080c14b82a526614d9e1ee83df26cb0cac194855b26c7008c121531787ba0f7c6c893171a614d7e1ee83df1a6a4c5c6d442bb99720aec6c54ce187ba0f7c6c38cd11bc6377c6a380450cfa0cac19982bb19c119c63388d8726573344995935f18714d860548294a6bf33440228ddf04a60ac4101935da68a1e1a9adc5590b2a45849acc45f08154cae0228ddf25ea091415892ec9b83) (ReplayFast.packedGroup 6 0x298a27bc09d09ee15f42bb8cb9180b31746c5931510af0d246a944f7813a4c841ee83df053215e4401867d06620cac1a88353023a332427b8c7a9007336463b8de7262a0d246b744f7808615cc2bc853b0a7a085c0f783dd07be19f4195833306a233446258cd526ce32b415287630fce129c27388371982028c39a805f00d2304c2148cbc854b054c0d584c919990a661818cb9262e0d446c8409d860602742c0857f2679027615284f70532027463b87b918b1027627b82a510060a64623932118d230140228c0901390a6614c804510ae30249af932ea6e7008406b532f9812011499782baa6e3006c01480d4a65f0f741ef8333065619f46b74cf787f6449c300485787be0e64122804507be215c1ca4299808a0f741ef8c8b05320cac199932f19ed0a662b08dd31906011410b824705324bb29b7c4c90381303e08e8c0ea6bf0d1c15d409d868e02741024c09848e085a3dcc3dd07be19f41a6832a89ef0a9440193210606085c6048d7f191e01049af936f101e0276335812507d2085c0f7877f0f0e1e143f3876910661294253911b02a21a5c34c86af02d61b1c28781870d864434426805f0f72072c39a809d09ed4dbe181933da67a4c5a9afc333068e4c5a9acc5dd0c0a0f1c8cd51238cd6448a152c3dd07be4a6c1a58d5307be0f7494d8333042e011415288430f12203e1238204854b0f7c1ee929b069631641ef83dd25360d2c19993510ac219941818dd3054a1a6440786f109963472407c04524c6203a6e9c3dd26c1215e19982ba9007085c1ee83df0496200c022885725360ccc9af4dbd81024cd411748579006215c02283dd07be36f41998329065600a42b0829519060fec3e387890f75215e40188571b791ff63fe81809b7b011410b824b26bd215e4018045042e167499083dd07be0ccc1a383290656047401486650ac219f414a8c771a52374c3dd83e3042e07bc3bf87e71026129c2ee85e309ce379c41b8dbc90070c0c1ee83df10060ccc94d9317068e323a401d3211afe0fa462e82170b3a092c0f783dd07be215c194929b065604740148c8f0cca158402082951006343c3bf87e71026129c2ee85e309ce362c41b8d7690af317410b824b10ae08049aac2970f664d6242bcc5d0efe1e143c090eb10661cec9aa8c2526de215c6c5536f842e167412585c526ce343c10b859d049619341698d7b045e01a42118d72a6ab1dfc8758c5d042e1674125805f045e4d546c5936726db0b4c687536787ba17ac9b053558f0a20cc42bc857267b36441a68d5290af4c846bf866b10ad4cd617685c4a6470af4101530b8bba215297fc4e908a14bd62ad8242a3db166c03085c50102121c2055173840243e68a286009b5b166c32385c49b53166c6ad4da1810246cc2e24d5b8c9a1712594c39f16510026230800921f243da63fcc7f007200cc62e4c7f984a00fc6054c6598a64cf4632430b8b36171216dc661022e193408089f6854b0f7c6b787931a59085e10b82db06160a9261cc5610529303e09283dd07be4c84198867d1ba5301e091812519624c8466447cb812e0264687933d1aed127e01c9370861b0b4416485eb05290c2e1ef91b104c6354c1ef91b104c60994610825f196a011412285ab048601642c0830d04060c2c3c3430d852e0a6463f8d0a86171d440408103086e357a152c2db042e4bfc15287cb180e30e41858297093e091412d82091aa630846ab936707c6166c69681f31b420c342ec88130cda19dc6b784b71ac10c3697f8d57184201840f98d5300720f8c6078d6f061a025439a812d1ac213140918c8a861b355c39b840b08be43ec0f983dd052a4db422c8d0b1026356c051919b061a1cd2607d2ff1aae3084030873703e6354c01c83e30cda303c645881326da07cc61092ff1aae01846a9803907c6025439a812d097235826d0c0390e9220749b782c71b41303e33681f307c6048c1fd87bd0e6e204c39a809526d9127e1858c39180e1f2c97f81f707be08ec11e91ed19c20164010854f0ab2165424f8c25184230748be92f5181e31040219334893f0f741ef823d0ab208ec010829503ee47b419985950a9e0164670830b052e301c97f849f1ae6354c6988d0f07ca45f497a81f3191e3644091866d073e34d41898d771b5a1ea224fc3df047a156411d80210b2a156c011805919c207dc8f6830b052e30e460392ff0072127c8b99335261619dc6d48d57264635826d4c3df047a156411d80210b2a156c011805925fe4bd46d48dd326474d5439181db0816117c22c9322a61707cc1f183dd07be08f42ac823b00420a540fb91ed0666165402c92ff07f61ef439b87a310264db497a8ca51a52048c985536d87ba0a546ab8d0b0816178c22f84591ab54cd614b917307be0e643458360a2e707cc1f183dd052a0d548bd8d571a1635bc336839f1a6a356c22c845f26aa207a69cc25901051f3639f87cc9a6b178c8b9919a893f00e497f83e307ba0f7c11e85590476008414a85950ab6008c02c8ce1180e1c8c0ed8d351a0e07c41fd87bd0e6e102c206845f08b234e42f180a310261cd424f8d3f264712c42598504a3af00cc991430b9872301c8eb825b1aa6475c12d824518fe4bfc1ee83df266a4db401c93731aae342c9b7859b00c2020407b80d7012a008401480ab0486356c2a785590ab6178c1988d2d0616)))) (q (q (ReplayFast.packedGroup 6 0x4e2c1338c5a857731c42b982bb008a31349c98c5a857731c462d8333271215cc9c982bb18994e262b98c5b271e4e249c9c33306aa0d5c1a48c4918f2315c02193918cda048c68cc3fb0f7a1f1c3e187a30ed634629c7c24504aa0964626938b18194e361f89174a7171634902538984aa31329c3c7bf0e761f1c3a9859b00c2171417c808098c7318c8ee8c50a70b163492253838a5a14bc9c0c5e908a94dfe36f819d07654df62ed937b8af233da33ac6750d920c4a508c1f703ea09c2507c48f08f928365068a11141d451e3989146a307460c1895379a4f617129bbc2591b8948360e6920ca6eb01a411752ff86ea090a70bc09925fd380e70b833d067e380a70bce07068e385a99ec547094d0ae615c933ca6df04940d484e92622129c3f38754a6cf444c899535f8fda1ea29aac4a5001a103289bd1371ba54d461a281a722351b4e36984fea69b17ac30d533d8682069c8898206a66717a422c532f88561972990c5f508b536b62b78dad25fb490c10152e9813202fa931d29906e5374e32386009ac3166c030840a9a870d1489181a710821da488d4d3f8bba0aac8d34ccd86ea0902664c59d25491ce63ed8738990f1a9438147a1808a081a3c7c28703320eb2180c22f06021e843c74c7b8052036a407c24704050896152809d044a31ec40783350b02011469f480f8b0201146438341101e1e1c3b48cc90356333263dc581008a31ec69fd263101d346641983130ff633661e38698999b13246a14cc982a6049425b8d3e997b205c658c8470d8531ee63d8c87068e353a112c2a5013a31746988217191e32c46a981230676010465e880f0a7214ec2bd8d8b26ce343c150839f25d20c4c11287a70f320a0265ecd31191e048c19d804107be1e1c3b481530356360c2648365072932c610b824702460cec020878d1b2232c49aa81fe9963048c3bf87870f461da418881530cee06ac6bf84bd1b0532b601480d68f1b15fc336820506221e8c3bf429985321dfc102853b0a6e0c443c6822c853343ac3d18298990700a414a4c7b867a0cec6524c77825a19dc2534c6985a62112607d3331035089e10b81ef07ba08a4113877d0e6a1764605c09505292f0e0078312901f203c10b4b8397862f142868a9c854b027465c8c4b196a0a9498344f7842e07bc391871b07be1a2c377870316ae44d41148b82854b32d46588333054a31ec1ac8cd90afa19b427b8cad0f664d9c6e9829719aa17643778b8c980f1a64401c833105913de65a835919b215f419984f7073e19b418987a90f4e1e8c3f6879910721a6437186ef0de2335466681bb1006466c660883709ce13e42538cc8854b32c40e981db02860d949b782a4980b0c4c3d5877c95231e8c3da480387ba0f3c1e88a9c854b048c199821707ba0a94656839f100619dc66482d3152229f2401c33302460a94656839f00860c4c3d58802952306ac9a642a5a6ce33542bc82a490071f1c353821707ba462466a9367195a0e7c1698b6707a629f2031c1ef0136018c00a479b95220eec5d544f7825a12e46644299845a1504188409d813a13dc14c8cb910060ccc3cd8cd906a631ec60782a580860fec3e3876b05492ede3e2911e8f3702749908299199219ac27b8c4b10060ccc65c879b26a231ec1ee83df066204745db8699008630146038cd5106e139c25387ef0ed60f4c0a94c07813a4c8414c8cc909ee312c401833319721e6c9a88c0b18f53016664866b176e1a64021872303b6141c60287c307f5301637180430ece1fac0a984a70342143c2908ccc976f010c8f4479ba642332433583330ac2374c6568bb719aa301c3cd869910721f9c25384e722ba330405185e3053630123cdc5611ba632b42a9821707ba1b8c30f82d30de233343cd80a3198220dc1de83d30a3629f23cdc2970f35314e39a87628f37085c1698333077a0f4c65a827f06961e6c63d87690086054a620c3dd077a2d82603cc0718f60d2c65a4c05a1f6374c656821705a60a0a5dbc5611ba632b42ee9321199219ac19986ef05522e3634c883d10564612401d32107ba0f7c194929b065600a433e83dd0ac20a546568cd918f6085c1a282d307ba2d3c26d83bd07762d5c28f8a78853313dc04e821703de0f741ef8c0910063014194832b25fa00a43328561052a2e3414c8d2907c617746b7826704d231045db8de2971b0f741ef8c0506520cac2b08029052a4bf440185f91812304c10b87230e5a1c6c5c68c8b190609a43818c9d0cb61bbc169864916fd2e361ee83df180a0ca4195856100520a5408e88030bf2302427b9321042e1c8c38d8b8d1a1e1c0c6294b8d8bf2085c391871b0e062e3468c8c5385a60d143778b56971b17e4391871b0e062e325dbc8530b3a45fa5c6c04307ba0d143779123171a21041dd8bb6980b200c60984f726420ccc1a48c051aa6322c6b08c0b808647a48914c05869230246b7480398120274602880298130f741ef867d06a20caa602cc05181231cc6058d6a987b0b043d94c0b87c6085c1ee83df06920cac97e8561048a099c1348dd3187a377c6348d2498130f8c10b93571812314c62c834925fa09141338269181631bc634c05f10a6167416987bd188f43ac1174c1387ba0f7c1a7929a98134d5c2c69321058e4c5495b83491a160b1c345821707ba0a6c1698afd09b60ef41dd8b0b0a3e) (ReplayFast.packedGroup 6 0xaac151807b1bc2334c61d858900961d82225d3d31b12018c638803f0a2612dc26484d11b9e376464f84e9035236dc9da93831a46378415581c7a62249f48c440638a2613246ec84b71b9e101c6db84e900c637242038db7038e107c6d144078a5a14bc8b141c78a2612dc6e793d31b12134464f804307ee1ef43f38125094e152c1f187c7038e069420280150ce6148c050c0a114890696296852f1795018e9e98d890a26134464f8043099237641fb87bd0fce1f2425b8dcf024a018c0d28db709d211842538547089506969e98d890a26134464f8043099237641fb80630f7a1f9c3e38a0b038e05ac25b8dcf024a0f8c29193b51a4607c423181a50a82101c253801509da026c3bc41a588c64f4c6c4852d106e37842bc93b51a4617740f8872b09021c6432c8513096e373c0e384d1193e010c2648dd907ee018c26e87c310021ef4505816b024a0f8c34585230a5e4e9c409867309d61acc28a8bf3034a039c3bc46b38a4614b42978817108e1afc5ff848317ed13ae296852f08ca13aa231d3d31b1214b441b8de10af24ed469185dd03e21cac24087190cb2144c25b8dcf038e134464f8043099237641fb806309ba1ef43f3812507c6148c2978463274e204c33993c90e2213ae3218bf488c713742a0859f094e13ac38840638f8e1ef450581c702d6144c2648dd9096e373c2978da323ba33f40f7846309d24e9c6db86b300c61fdc27244639b461ef43f387c90f8e282c0e3816b0a26134464f84b71b9e049429184a70a8e19cc33784e50fee1fd40318db70896118c40d40638a5e477467e81ef1416071c0b593d31b12144c2688c9f008612dc6e7812507c6148c9da8d23084e018c61d805f0ef2027c00a53a7838e144c2648dd9096e373c9e98d8907c614b4274849b1b6e4ed441b8d231bc217742bc8812838f14b429793a70a2613246ec84b71b9e14b40e353d58a5a1bfc29053d3899a144a3a6c74d01014f369da8db6a793119438853a980d2168c2054de58cd6293488d45138a2636249d484c71bb212d46e7842b1b9214b429791631b6e13a4296852f1bca2f2a9d4c5131b1210cc9d44aaf8a5a14bc23084e9155d4ea62898d891876131c6ec8c7103ca07540ee84cf193e06fc0d4842b1b92044c07f898a9bcb118420c8da29a93044c4f4c0ff13d1144e6f285130086327c25c8dcf0cd600fc63880050afa14b429784cb1bb20fd43de87e72752129a289cde50afa0fec3e188331a9219ac28993c9068a1a5a9e4ca0b1bca3524335857d07f61ef43f38513024a12940a1849907e61abc26d850927921a440a493cd27a314cc9e7d1d10d854f365f4851f15494f26335857d07f61f0c41987c70ed64f1e29693b1a2364ebe34c912983424eba289cde51a9219ac289857d07f61f0c4198c9f22521a649d893c8a2534f1c64f8de51a92144c34884cb1bb213a48948db6a78f37946a4866b0a2615f41fd87c310661a4c9e393b189d21bb49d88db69a9337942be83fb0f8620cc3de87a30f8e14b46e783f122ea35245fc84b9193d2fe6336876b0afa0cfc3fd81230d320f1c18945139bca15f41fd87c310661f1c3b587bd0f460f8c505852d0a26373c1f891751a9207cc33684b31bb212e464f833f0ff6048c34b81a506222fe4288869897f3148c296852f17f22fcc0b892d901ce4f2e3f987768a2737942be83fb0f7a1f9c33584a7024a327c28993c9899637629e3cdd90996327a9e2c16b23f614ca289cde50afa0fec3e188330cd61ef43f384a7024a327c08e88010a2601249e2833302ca06843788516a78b1bc434c45138afa0fec3de87e70cd6129c0928a0b09421f0c3788801106615f41f9851325c21a4a9e1c06f23014f062308bcaa77f1cfc3e14da58a9e36929decb95150e14345c949f581fe11844fa53bb855e334a985c2ab26154ee6296852f08ae1154014856109614ede1758b76a76b14b429780b50bea11729d9c67d065d4ec69c18de0a75f1b8c2904a4589be13742358469229d282e2968a0b148a1b8c29081a10996131c25984c9193e36246e78de5008615f49d6c12523e60532522ca4514161c8438c8a432757132438140e781ca039c39a4a45948a132c5054a459486327c50586ff1bca0d146f28a0b098e12cc6c48dcf008615f4092866b23c5282e5058a44a75313a49d3d1631b6d4e96296938ca7470e341ca4a0b94161c8438c84d10e09282e6ec81d503ba327c0e081ab14154e863908719273f1a9c38251e382a229368f18698948b37645228a3f1493142c5214a458a5a28f2506ca0d149a29142888a48949b14342878a4ca73b05840e0539b8e421c6438251298a5a14bc8b184550c0e115c9c18c710bb2156469180211bc246041558da307ca15e489483f8a73314b45ea850b17b54e5e9c684daa657014c9955395892a19823acc72b0e32196a3a6c7590e994e3e169822ea71304d425842bb98e215cc9c482bb271e312402183fb0f7a1f1c875876b0f124e549cc8c79099231b40d5815306820cdc6268c5718b60e6c1ca90d1272d4e661a2820518b631341cd839504b64e5e133836918a2332460653958a5a0474092812318d6315c34384b0a71f0aec638857303aa077426584d1097231b40e18c7918d61bc4335938f07f61f0c419869906860ce46268c57272704cc8d0538f8576011401c8c4d181a)) (q (ReplayFast.packedGroup 6 0x1032204c03f0a76385a0d2c0630ae612e4619842707f6366c3de87c90812113a0bfc7930982004c01f80630ae612e4291852d0a5e05fc6d8809907f61ef40d28c33084e366c239806500ce10e46e18461179628e4278928e88e712e42138d9b0e6e36c440f840988c210e46e141a581fa06920e5c5c701061af46ce41a5807e15cc1fd87c70ebe06b405e40f9807e15cc1fd87c70ebe016c07c849f017e095c12882971996358c8638cf482ff151c29f87930982004c01f80630ae6148c29783fb0f7a1f1c3f3875f02fe36fc2048c2f039631dc25084a7001e0034093812b034a18b42398cef23ba1a4436580f9093e02fc12b82971986431c6ae46cb8fc611ba348c481087d11ce3de90eb04a2332411780e92551072e01f857307f61efc39d87bd21d61cdc29f85230a5e1b2c27681cb1ac236548ee8cef00be0944664822f25c6171c24f85c50d6218ac0b480f9229d072e27686cb007e15cc1fd87bd0a920f8c29181cb08e62f5c24e80e70c5a148c5f386bd229d11ce3f38547024e12940b58a3e839718b427686cb007e15cc1fd87c310661f1c3af87bd0fce1cdc2a3850b0d261af440b881b100a1f8434884730396137c5ff469181ca1a4429a4409898205fc3c98013007e018c2b983fb0f7a1f9c39b85490a8e14fc1f1852317ee1b2c27684271b2a10243168bff093a137426f80e7229d1c463b9871097ff151c29f935497fb127420287348d2300fc28686908813109c6ca80790a4614bc204840b09be019451c928b02f52fde01f857307f61f1c3af87bd0fce14b42978c77094e34ec007811d179601242968d5d08720d2c6d7816517ba0684348c485017905fe3c984c1002600fc031857307f61ef43f387c90a8e14fc04c85db0bc613a4225844d0942129c006817f1bd234ac6a886bf19b61a446228427087236ac2308dca8d231efc39d87c70ea600fc12b8bf7268e020a0bfc54709821e4c009803f00c615cc1fd87bd0fce13a425384a102de04743e48099089a1f0c41987c70ebe1a440bf87d917e92fde2b982570b8d1f662968bdd25c228f20bfc0990a5a01e402487d90d7a2f7451e91f902fe11843b687f109c91f6634b833302ca068415780c28d23151c2608793002600fc031857307f61ef43f384e9094e04743e48099089a112c3e18801106602e40ea81dd0fb2012434886970666291e0e181648d231a442138439197e118466347d989821e4c0098547007e018c2b983fb0f7a1f9c27484a1094e05bc3e48099089a1efc39d87c310661f1c3af853f0fb21a4c2e185c70a5a2ff45238511090647e43f5c07d01791f6603186bd0a8e2fda348c52d0dca46840d085170d222e4a372c34f06aa34ba009c4b900c635e46c98d810ae219ac27486e51aaa30ec64f80130bb6178c5ff8d8f1a2232ec2c682c30e870d54922401389d20f9c70b87d90e861fac3bd8013094d327e297859d0b3631c667591dd1ae930ee6bc852d0a5e109c21c8d75278235f25ffc0630d7a00f43358571184e095c5fb87ef0f120abc1014bf78bbe148c2f0881b0fea2034274852d0a5e1284253816f02561394201843f090214d45228bf28dcb364c25c8d810cd6018c2b8852317ee32ec0f686e50a7e2fd441d873b04aa171a372c4e90cd615c41f38e170fb21d0c41987eb0ef61a4c25084a70b2e16642cd86e502de48ca5fbc57117fe34cc274866b07ce148c5fb84a1094e004c0b78c3b1c2e1f643a188330ef61a4c2cb85990b361b949194c3b8bb6178c6c786bf1a212ffe335844b17ef1f9c41c8bf58de21a4a5e4c4f109de453a505c52f1a0a47746d547e98a5a4e223ebc133065d1e4e3c984b91b991e4e2608db300c637743c984cf1b0a15c41fd87bd0e6e1acc291852d0a5e1f5c21c84271b8e367c2308a3917922f2c205816b02fa13cc032928a8faf13040318ddd0f26133c05c8d850ae20fec3df873b0d6607940ea852f186e09642e287d7083e371c089879f230d1f5e03184c11bba15c43598d8507f61efc39d8c371b3e10fc03087a18a5e127c2e280f70c7e125a3c9c03f099e361235fc58d05864ada359c52f0b3a166c30cccf923ba367a2a5c439186d14ee3e493528a2b00fc061875f26d5144e2f586188983018c2688c9b192a02641598515098232442b9803f07f61f1c3af85128a2b326c05c81d503ba06fc2968c9909d206b45514513835a030a103c575007a081a275c29d1909112e2748c7686a719f40998353065d01ee1ba879280c7144c0318c7109d60a5c03d8c9f26564eea03dc44b27a636240318c71007e144c3598dd9096e373c092851507f61ef43e387c90fce1dac3af84a700f6151c6918e1727991456289844b00c61acc25b8dcf024a37649e98d8918e214e429d8579094e37843f487d71c2e4e0c6db44eb8a26145427593d31b12152c669858100c631c401f86b30d7e0fea359c4c90a25152e28984c90a961acc64f844b27a636240318c71007e0f8c28981d503ba14b46ec81bf14de12dc6e786bf07f20fec6f0853b27060b0c6db936f1a451afe28980630d6612dc6e78dd9193e4f4c6c48c71007e1ef43e3876b0ebe01ec0618d2301324f32359c4d10a25152e28984eb0a2b134464f44eb80c6069c63844638b021e8203dc06318e2025c0f893d31b1200fc1f18513141606a40928153262202f439a8333052e) (q (ReplayFast.packedGroup 6 0x127a26cc52d0a5e11542ef84d90bc336ec2748dd08bbf2d0460082e316ed138664d82211946018c39587210e3214b4383865b09b319248cf422180261c840ea81dd0a5a13646248c9b009e20dc1638c9509c2088464483b10382036c25b80a919323214274839f05362c8a270c01309b2329c62482c7262a013c64d872103aa07740e080db015232141d985e10bbe322226cc4d909c24e0c633931506aa357226cc35b262a0aec26c8c6089c31c8438c87050c5614b427093150576318463c84c30de231ac2748be289c30d5462d87190e421c14270462b98da4c541aa8d6689c30b1c30e84e1092a058406c45e1869232322efc7210e3207540ee852d0de20e7c0e08705170513ce096867718091386390871906b60d543828c5b0e561c6416386610c39004e009938300264ed403184f30ade13842048c8503e217742ef84b30992131c64c8ca719220fa435645df80c613cc2708013276a321464d85dd055610242b785df194e12dc2668c9919220fa41fc87c110564c6a2efc5dd055607c431586ed192212d464c83e90bc1138627984ef0026138403193b5195e132c66785df099e32ea2efc5dd0556025c2b783e3007e18ac66d84b919960fe41fe87bd0f8e1f041ce87e70ebe20ac1a980c30c0a32cc2878c7689c313cc00984cb09c113c607b849689c3133c031856f276a177c2708d1f1a220f8c25c8d1b07f21f0c3df88330e761a4433584f08d234ed40318d2b0e2245ec12291aa8c8334548ee8cde89e31bb434944e1855607c426780630ade4ed425c86410e221a446c083e909e2209c270469180c6133c25c86410e2215bc348866509a2375433b83fd1aa20e74099834f065d1c46031859d0b361ba62688a0a8d230f8c2ee81f10d2119062ee81f10ade19041f1862b0d663734356c66b0d2345fc1fc46418bba0aac0f8856f1b02327c3208d848bbf133c031856f276a12e426885df1a22360464f8d851b2607c415585dd0c830fa437685e18cd644d22efc56f276a110401f83fb0f8e1f043af882b0bbe347c6958d0d06aa0adc296852f10aa176422e80950052030c0d091a08bbf00fc15586910bc217741558097007e15bc291852d0a5e21742ef83fb0dd21ab43de87c70f8243ec3af882b05064c446e08dd30c02143c28880e10c822fcc91a924a8bc337741ad85e08d230aac01f84b90c56373433585de8c570f8c985912707f117862ee856f10ba177c3718665232d177e2ee81f10ade0f8c1fd87bd0f82204c41585bb0c0113ce0318ca309e615cc2678d8e89e7018c0098ca309de335c9dc8dd1276a349c2a4852d0a5e11542ec8551099e363c01f935307d207c42798813052e19dc95b8d4c86030b4c18045498a5e16742cd816e8a7700a40b244f387d243ec40991a70cee19ac1ce8d4d06a637a2278c5dd21f6204c69f86770cd60e7469983531b2513be009938300c612843c0873b04aa15d400984ef0812371465144ef80c612843c1882b055e15d4296852f2772115c22a80210bb215648c0931b0f0e1f143c4803d0aea07b46e88da707f60fa42cd8d8f0efa13643358de889c3363c68885dd263513060998164894300f42ba82af04aa080a239c46127510efe1df8cd881f303f494040138026132c07c42db8b3a017c128822e846319ac37791b6839715d48a0416f9b4e4774680416d8b3a166c094ccab23ba32fa07cc013192a03e40948c9708c2325c05c80630e56079438c81d50a5e0b6a094c129192200fc031857307f61efc39d87c310661f1c3af809908121424296852f099212cc6538c990cd605b42e186930c7e1b8c24b852101ee068405e416d992200fc2b983fb0f7a1cdc04c83e7081210e460880611ac2103423584df0fb22ff4279885f127904a62158c9708c2325c0948433182104a605c81e503aa14bc03c8d4881f3324c07c8419192103e60318c93007e15cc29791dd190210241fd87bf0e76093c2138c1100be127c3d080ff192d004e05c806303aa0774291852f0982004c64d8c95037e329c1f380990ae203e4648803f07f61ef43e387bf21d61f243a9873b0812072c22885490bbe17840948c9323ba109c6408c1100be094439a91ab010608c40b686bd0e2205f2094cca7193632442b8803f07f61ef43e48099017207540ee81bf039611442a48547089a102439b83e708c211ac64b816f025210340308439182104a62b8803f07f61ef420281290e6905be24c84da825305bc2b8803f07f61f0c41985230a5a32641f89175191204a423986af17e911ce9e584e2839710242b8803f07f61f0c41987bd0e6e0f9c291852d09d213bc64c83f122ea32240f9866d03961af440985df0886206c3fa847309c2138c033840a88e714bc5f8850d15591026297859d0b3632048ee8c92839719b45fa417f955214345f340f9896a3264274842b192e02e40f281d50a5a14bc20c84331926304408989f48027133c3c984c100c61c8438c84b900260f8c2b9803f02fe03e46d88dbf0cd60fec3de81a5102607b40f881f31986345c69d86bf0e0236ec3768946834b14bc2ce859b19de47746ca40f9807e018c2b983e30972148c2978099081237540d2885301f21ef43e387bf0e6e43ac3e487530e76114422784ef04b2072c6cd91dd19ea167402f8cc9045e4b8c2e385c50d6218ac0b48bc88397166c03084690396) (ReplayFast.packedGroup 6 0x14dc1fd87bd0fce129c27684a50f8e1d4c3b585990a460534286805d0b7a292a02ec08300ba016c9e584e486e70dcc2cd859d102a13345054815868a03921b9c5b9102903962cd859d0b72039464f8433045a0dcc40ac4cf09c10dce01a83728feb04942528151094e1a640b586c724650dce2cd859d01ca327c25a82bb0b3a166c0728c9f06e6282c29b83a5098e1aca1d2c1ab0de237921b9c0e5099a327a150c25b2331090612b820481cb2504021859b0b3a0e942cc85370a82150c2a285950a4614bc49e8a0b07f61ef43e387e70ed609048ee9181084e0164116837319c64e941a682bb024a129c25291c502a61cd40c3816b09ca0a8407293ca848325040218537074a166c2ce893d14160fec3e387890f7a1e8c2cc85410b2a33b44a38815045a0dcc69b867d069a0cb45cc80230b7a0904102825b02d90dce02183fb0f7a1f9c3d18123238a0c440bc83730f6212dc3fa82bb09ca12924a3c36906ea34dc0918310927b2504021893d02da166c2ce83a50b32165c29b85410b2a47ac2de894719da4604213841f22b6016411689f58206127a4a3c04307f61f0c419869923d6148c29791dd04b61b9c40c87af128e34dc1b7834906ea2b4a4a3c04307f61ef43d1812306224b0c8e2493d8a6e150449e49418b36167429b85410b72014c270816d09a20114505893da3d60fec2de922e90bb33b43f6c26100da33322fec7c1105617f23bdcd3723ba338a1d2c59d0b36088215dc52f19ea47746cd42a18a5e2e74264850d0d6508b62978c2b23ba3062110c52f1ab24774673412b84ae3662093c52f18c501be00980630a5e08842ce859b18c6018c110859d0eb2166c50585990b2e150c2ca853f045a13842968837034a1eec2ba81ed06964e9439081dd0a460ecc94d837519ea33b466f918101460a841a1805900de0aec60c8201006e1dfc3c3874121f61d44093812b23360a0c04083a501c2453a110c063045a15d4270834b02664e943ac80130a5a088463c8dd5009a20dc6df885d1a0a092c0b281bb1bba13a43dd93a51baa0fa40f6872103ba34ac1d985e305420cbc33288130ef61dfc3f68203000a129a42ec34b0e4207741ba87bb07664a6a40ac26123791e7687587488577092c12b8c188443018c116857509c20d2c09987590e421c640ee82bb009a05940dd870504420a5c162825507660cbc2b085530c2e18fc2e288250f120d0c100422189c20aec3ac82210f390aee27080130576133c630479d82661c8438c81dd009a05940dd83b30e0a0cbc2b085530c3d08862708133002607540ee85eb25660a441108019148d08b627093a50eb2014c0098063189a336c66585710cd608b40b692b30f3905b6297816c8f3b14b441b8cc3195e178c0f88571274a332c33583e90efa1e74657852d106e330c1a5872103ba0ecc94d837519561f8e0f8829b18d108b6296883719864e9466583e906961c840ee82c5076632bc94d81f10bc60da41ba8cab0b3a093c169877d0e8e08b23ddc5eb058a1e4e05482908eb31344270462b857631822a6c25500c51386029801300c6312463e84e1194618ac2a6469386ea0caa315c575099a324402283fb0f7e1cec3e387890b121e4c3dd8c848a9b329c031805318fa15d4315854d192118ae2158ca70d2614b40098c4909c2328c41b8c9507ce018c0298c7d0aea07b42048c970c5632442c58759102a1cec3ecc57504aa356a3c9c575081217ac16282552672186a3acc52d002631242708ca3106e325439587190bb2178c64282c50cc2186a315c5750a9b01141fd87c70f1209541a1820489c3004c624852d0a5e18ac0298c7d03da1d642708ca70d26018c204857507ce1dec3e2854d192e10ac64886ad808a0fea2a6c7590812329c34983e70a9a20ac32385fd0d5a1bb464884c719351dce296852f015611723acc5db0bba1c4664a93b5190913860298c7d00c613842668c908c57458c64a44e18aea01141fd87c70f1209549a740538bbe018c02984e10c561c44651858f009e1cac390871903ba1d643b082c10cb60ecc3248bbd076e2e5a3acc35719191c462698c910ae612f464c83e90b1e102498a91c3058e1bfc1a882450c3a187c644863f0bb207cc33b86e5a50a1712315c5df09c2014c031872103ba18ac3728ca3262a470c163834904ce0ec46088711098e3242388cc8903e614bc2969163192a0f9c65386930ae2102442987bd246e204c2f18c848dcb177c38886e519211c4626380528dcb177c29784e10a5a329c8b18c950bb60f9c34980630ae21024372864912821ab2372c5f90eb11ab69a1877a8d2714b4335866d0d2332649c68c888c57177c64645e183ca075408c45df8996014a2a4c7030a411386029801309b3132c624422185761354630421983e215bc51d40538e421c64110870709c2088402984d1043237a43798ddc84331bc43778dda80a71384110801300c61cac390871903ba196c02984d9043231b46ed82c10c92347c1d98bc7076e0e7c3728ba889b314b49db8c0084330a5c29682190c9231d42a482c1080e349c6dd85e103e20f9c1f8917509861fa46a68d8f0cca0e7c2b98d3480a71cac38c865b00c6014c26c86491ad913666b382198a5a467a029c05306aa431c92282190ada15442a98591048a099c3f484d91bb633e46c28c370c92017c5a48b7f05c2))))) (q (q (q (ReplayFast.packedGroup 6 0x16e43ac814d844233ac2dc812b0ae60fec3e188330f8e1dac0b78cf5029a33e42648d05068a19ac9e3414d80ba088467585b9025615cc1fd87c70ebe1ef43f387c902de33d40a6852d0a5e028467793b508ae4e0c8b18cdf012a340462882ab22410286291852d0a5e13a425184a71796151c33980a108a108b6274933d1c2d0886215816f19ea1334682866b0ae2131c67c805d07ca016c296852f19e2088467793b5080e337c62881f108aa4e0c2ec8d01055644da110c52d0a5e11842748bca82df05bc25a8cea82df16e42b9812b07f61f0c41987c70f7a1e8c29683f122ea338c25b8bf91a0905362968125024633d49c68ce28257010c0228053195504a6130816c817b0784393806d04ba0dcc03dc5430d65017602e8571141615cc3f4405d80f608b42dc812b0252014c01a805d017a282c26384b5057610646cf8127868a0e9205ec4cd00bb017415d84b700ba0aec297878d23ba178c1f1807b045a214c3e188330f8e1ef42dc812b0252014c3f684b319f101762f1807b045a16e4095812900a6102405e805d024e13bc50541278992178c1f1807b045a214c3de805b017a01740f9867710261764297878d23ba1f9c2968cf90896115467740bd8a5e1e348ee85e307c601ec11688530f8620040958129017a163c1a8867d024e132467c86ab0dc6145c2748cef276a1c8438c81dd0a5a14bc38383b30bd20cbc014845c824f01ec116812b025216e402985e307c6214c3e3876b0a5e1e348ee81270f7e1cec01a805b034205240a68cf927aa4ddc0b74127881200d40a984c9035633e205ec4990f1a0fb42f183e300f608b442987c310661f1c3b585b9025604a40298035028614b450584db0a8a4ec4095812900f608b42dc8053102a08841a4878d0a5e47742f183e310a61f1c3af8035029202f43fa816e817b4c549c1812719de026407e80bc902b178c2dc812b0252014c20488148feb178c1f1807b045a214c3df873b00b64dda3c6c5e307c601ec11688530f8620cc3e387bd0b7204ac094805308121e3450587ed1b3e12cc15d84ef0fea017240ac34523891fd6676812b0252088412d834902d913be1f188530f7a1f9c3d1833f238a05e427747ed94161e8c2f181430a5a142426d83f122ea2fe402e478d99da178c1f1807b045a214c3de812b0252016c2c784b7057613246cf822104b60d5c10f80190f1a0e5c1ba805c8f1b1f9c296852f03e619dc22588131b2a176422e414d881206ac0a641298a5e04a2095c7ed141601ec11680370aea016c2dc87f702de1e34120812b068e017403782208f1b1e3415d87ed141619ac1f4807b045a00dc12b857500b6148c2dc877f0f0e1e143c087e70ed21f14419873b10a617142e385e30c8a1af426784e1068e1fd23fbc0370aea4ddc15888250f12072a0b7c52f02dd1fb62dc875900f608b43c682bb07d200dc2ba84cd0bc6214c3e38789068209023f4c4cd0bc51e363c684b714151e3629683f122ea01743f4807b045a095c6cc878510660cf401b84090f1a1e0439d877f0f4619b42ba805b0a461a5c34c91110d7a4b0c33a87af103219142e247e98b7212e4270477b8bb2176c3b98cee8bc714bc63844ef8cee0c4425292db0d6a47ba204c1250246178c15d868700b905b61ba839280f7109c03d84391b2d01ee2138ced02da01ec65f8373044101ee03d83330c9a016c2ba8255055a30c4100407b884e193438c84810b721cac3308ced02da10242ac805b034a32fc2ba84ef04aa0ab409387731b2a01ec270844380820d04374407b87ce07b4296852f098a0aec03d8b9f17422e8c100844309364b5a03dc33500ba01ec11046e980b60392277c4090ab616e42ba84ef0bc6190602082b88bc714b408e812509620aea0b6c4090aba282c2a2842702d91516296866b0cda0aec8ba805c82db1ba465f81ed19da01b450585710812157c2ae855b0ab2016c2dc864102da004c2708255024e01243f4877b0ee60aec6ca83e91026178c68a80a9006204cc2a2805c82db1ba465f8a0b068e01040b646418ae21ef4320804108660fec6ba46418efe33b42b884090ab616e427082550ef6081402286408ef70cf402e822106ea437a374cced141615c4204854f00b616e4029825d0096481406e833304420d2402e866d024610cc6ba83e300864d4c0f987a310260c4c1cf8d15276a0b0c6ca85db1b4d1ace1c4823a8a870d440d244098a86102402e4641886635d22ded339092d150e9e18ced00da078439383030a860e241214545860607cc05493b51b2a0f9c39081dd07620ab4100877f102617642ed8293058a369a2a1d3c319da098490b437386ae06920b6c05b0872365c072c57504aa1f64921820480b716e42ca859d0b36039402d822d27860dcc02984e102da150c02e833d0dd1150e2ca859d0b36016c116840984424f0c42e43738b3a166c02d822d01ca0ccc2ca8ced06e605b40d2834514150dce19d805d0fda08820d2c25d25f1016e072859b0b3a16e402d8a0b034a014c1a1816c834b166c2ce805b102a282a02ec52f0ef5016e2cd859d06e6327c01c85990a6e15042a185450a4614bc2688409099212dc1fd86b305761ef409287e7094a129c27484ed034a4ed402e817909ca1fdc3bc805b0e6a026c320405d8b3a166c25b82bb09921acc2a084d1081204941b98c9f0072) (ReplayFast.packedGroup 6 0x350a51dc56f1ba528e62b79376941f15e41fa45438b4a150a120c5750481282e01e9322928f15cc8fb494187ba451a49ec03b26a124ce01f83fa917f15e4881485d85524c32356c5810d5913d60ba84f4860b0d5418241cb806e072a429c2511991213e31b8a0e87f30f8c1fc484583e2211240ac26b23151aae02586aa8bbf050c2ef480181de44fa3fbc48f24c91fd629690e480df01bc67e47eda01e0b4c7f247e9839a076408b47e18b3616747f047df8fbe24cc1dd88d68fbf0ef41e988be8f430b7c17288da8f1b007400f91d28ef715cc425477995ce1214575475989f2116a359c5a50b4e1cba1b8c6b106e11aae135916e8bc7064c28145458e4a1c7c34491d28a8717942c1856a89eb08cc1c544ef83d203b40f344dd8b3a08ba251c4a306760d1c82244a39e9e0cf478d445188a20cf419d8f3c88a33c5c1a3903c8813102482983471e41102619e833b1eb10e961a581c0872f14bc07781e686e7143429942bb876e0eec54542b9876e0eec5444293a32a09a498a865c834b18e42b5416f81520a4a0b6c461179d05366df93b51a5504ae3368310817b497c96c40a18a5a14345ea407b869a0cb2020c5b90eb2133403d80bd197615d425b8d81024a010405082b918c104a633e86aa81cb01048898204814301ec05e84cd1976010425b8d810252363c050805b025635f41a080e482570104092857503da017402d8439184e018409587490efe20749a0412b80ba018429688371af20f9439a80a30f763442094c07b099a02f465d81291afa016c21c87f7184d04a603d80bd099a32ec050805d0a5a14bc2dc812b00263184094800922c635e2095c07b017a133465d805d01420104094c2b11b5902f626685b9014201ec0378d5500a60d5c0b7825b009e31840a181d503ba06f40d38a55066e0e5c1ba8d32814301ec03780a1099a02f412c8c2681430e9403d84b700ba07540ee81430142095465d8ccb080e10ac2698cc3198e333c0e0814d155d02860508575008212dc2668d8118c2049415c40a1899a32ea03dc0a10b72069426884e1024a04a4122807b00de04ac1a6816c8257010c2b983fb0f8e1dac122825502560d5c1cd412b989a04ac99441a58252028403d857300de16e462d8013007604941fd87c70ed60aec65b81a702a60ccc0d2825918450aee12a812980f615cc15d80450252316c1fd87c70f121282094c2bb008a01ec2b9806f0b72134427083fb0f8e1e24102833306760dcc2508c57025230321b9c2bb008a15cc02e83fb0f8e1e2402d87bf0e761714101806105f2127a15dc07b00ba15cc03785b90812313462d805306e60d5c12d8043181a0fec3de87c70f7e1cdc3a9873b05751026050805d0ae601bc2dc8013007604941fd87c70ed6102465b845118460694199932888a3016c2b985b9002600ec1fd87bf0e76171c2e287c70ea61ef43f387c90e6e049434580611ac247b4206849f0c524b0407184c9109a359c3f0822d08dd102602e805b0ae616e4009803b07f61efc39d85c70b8a1f1c3a987bd0fce1cdc050812500f61a2c03785230812114460a80611ac24cfc206849f0c5205e426e92c101c6211c4278779102e13d433984a688a3050c0ea81dd0a5e098421c84c9198e333c0df81a914b6120c52e440980ba016c2b985b9002600ec1fd87bf0e7617143e3875f0ea61ef43f387c90e6e0284092814300f601bc0ea81dd0a5e163c1b9835704b6086c14b82bb099230dc0df81a9045a296c52e80c50c52120c3ef42bb80b6171c0a1868b03aa0774030933f23da1034960884d099220340df853514ba052456b40a180f601742b984b70d1601bc02d85b918d6004c01d83fb0f7a1f1c3df87370ea61e2439d8d630142171c2508ccb06e630cc030933f081a4b64110d2c10fe2211a050c4b70142095466540a186e60964619407b80ba01ec1d280430ae60fec3df873b096e01bc02d8d63014230cc1b9843919961f646e140a18ae60fec3df873b0f8e1d4c3de873700b6018412c91ed0f42370a03dc3a50576088403d84090142095466b40a1808601742b983fb0f7a1f9c3e481250442114405084c9199d028629688370142330a228c07b04420aec12a8409808615cc1fd87c310021f1c3c4876b0a5a128c41b8589081204ac33e86ab0dc61bfc1a08450894701742b9804307f61f1c3c4806f19ae0814101833b270e35b46a68129187d11466618ccf029a13a428b4409824a054c10281a127aa05321d2c5b90eb10aee2dc87590666088403d8573008604941fd87c70ed61e240a981a1074a4f5415d820502990e9666b82550409088603d857300de16e40298043024a0fec3e3876b04420ccc0a9806f0b72014c027816f099206ac6b34221809e05bc98a8d6c82df163c1ab822080f701bc03d816f0b1e0d5c027822184b6087a0b7c5b900f6134427081250b72134427080430ae60fec3df873b0f8e1dac0b7812b02a6132411082bb84aa0532110c05b1b8905be2b9806f00b60dd41a68393048a37120a6c1ab199d04ae19b8341196501ee095824500de0784393825904aa308c65b806d00f504ae2b9805b0b72134490384e080df16e40a684e1002631440298cab097233d42ba81ed00ba0f9402d816f1a0a19ac67384cf19d604ac1fd87bd09961f9c4098cf90bb21dec3b98d0119de01bc2258ce282df)) (q (ReplayFast.packedGroup 6 0xb944d14997a206265c16f8998a2070bec17a9348a1db1414872c4b30a0d3e1690b8dbd087d374e0b4876f1092060412c80c4967f48c409e4b3b967626b2204c409167e3e147e144a389463ee4779833f1f0136b66e98dac9f0b0cfc1a38f848f231e4470150c78ee221340624da78d6a4a6496d42138426376261fc31506c9084e6d38212964718840824213987e084c0488b22a0b7450c0c04b4996920f4c5394f7f8a3e1c1277bc38f06cd30fe61f8dd89b930e3c1384c3f987e369e6d38d9c987f30fc6d3c0910425348e18a91b899930c5463ad1b903ae0e325bbc16906e12d1e0b4817c967f102477b445188a23722581cb0d0796299a50fc3d31639084e6ec8e130aa2153c31e80ef0426162c2c6858304f209cc50f8b77092210fc08c841103d2090c1c782f71b4e368c16f8b7d150233245ba4a1f892203bc08c81e91606287c5a18a73087e10441218b3f071e2d1c6648b1496073dfc21f841104860e3c63a8d2305d6298c57c8cc916052dde17b82df1451084e2ab8213055a2dda7e0c0611f5333641854f4ba1b205da327c64f0a692dde2ab8e131bb202447a5821303fa174c139827916ee1aa41ca4b77871e2dda354c3ff0d52164a7a5ce131bb20bac04885510a9e1c7c31e80ef0922045408c8793039a07a47a58a6299df04ec0f34b7796ee33ba7bfc2eb16093d2e1dd83b315f93c5e01b81cb00c24522778c18122161b02752c5510a9e18f2623cc470efd387e6ce8c3e9c2f1c7c38b87069c27367461f8b229c07168c9ba4de1807a370498482029bb32ffc41a4dd383fa380c708833b1c9d3666284870690331b1c40c4c878e3e1c5c6434bc78f5e0dc2560cd99178e2b0417d89ac9b3b0bdc6ce4dcf85be2dba6e4cfa91de20cfc7bf4dc58156035a6ccc2f71b312ffe17b8bfe9b7b01d411f4db79c26093c70f470b8b3a0b6c38585c49b5b380c7114da785be2de26d1c2df16a9367617a82df1379362635881691b11366617a82ef133d362629a88091ab31dbc3d7884906e205f419f86c09a9319248424d439a8619343258f569a873d343248f4a9a7f109c23c4d358d6205a48a7406b80da01ac1c64d278d8e205a3e7d0ed045d1e463c887cf2299348e1758a189a2b039c41c4d01829233f68fd853499eb04cc1964ced83be044266cd1b3010133260a492e09863124408c42139862084a633d3cf0a6930c615a8c311669318e3ae92e8987f0bfc4d34c31856a30661758afe818b1ac436140c1818a000c0604bff85de2bb259dc48516752f1e17f82fd132d2ede8e88534957306441d8421384262ae42c2858f1f812ae61098ab9176e174c7e04bb78e3e1c5c38185510b0e2edc159829b1dc61e4c80c4bb7842230fc5e34ab98e3e1c5c3818c31106b20d456082e5160d20d617e82eb1571193e40588350c9d2e0e5db87a88427318c1094b23935a1a961748b068427154459186a51646084c7cb87170e3e1c0c5c1821105ee2ffa5c1c29b0e3e1c5c38182f71832319c5c18ff89647084c7cb858f164608445e387170e3e1c0c61fc2eb17ef2be41e68b0a96471c5c2c7871f0e0616445918bf718ce2b0461f82eb05fe3f6c82d8c710872397263ac2eb1611319e1278fda987f2b04326906497ef163c38b871f0e0615545c183b30332065461f82591cba012c92d4b2396460bf4349cac3077a2af2109cc630aa21a4c10986a58b1e31d2109c69317ee16e42a8871f0e2e1c0c1098bf90b260a6c7bb8cc902dd084e122859104b6099c10982110d4a33641598bff1d563b3c6ff82f905c631c2352c21104ce096c2c882450aa20acc14d8bff05f20b8c352816f1d563b3c6388dfe8d4b3f2c8038c711c791a4e5fb85b918ce33b4352869316ee09cc67a84391f6d33d63268b3499e302a406b4b778aa615442a78b7719370dd4595d36306591a4e3528c670b7233bc3268fb70d2610e413946938aa615441478f770d263e1c3518c9b079a2caa677cb15076e2c9a352c5510d4a0d345bb8b39077a2c7a676cced17ed314e629815299db319c2dc83ff0b25332638f8051199133ae215859298cf08442c78c6699c7124431e4cdf839a07640884cd98aa21c7c6644cd399362ce41e08b1e98cf1c7c38b870318cd33263c98c9f87664aec0cc80da99372c5c1de8b0e98cf2ce4628c3cd16212fde5fb864918cd2fde6288bf718a2154455f8c7597f20a6c3c98f7698e300e402f82db0f3a0202634c1e90379319e57682ef1669318e32482b51669314638f87170b1e1c0c6288c3185ee30c2628cb350e3e1c5c2c7870305fa1c7c56183bd157a30fc1d88349079a2aea61fcac3077a2af40c88bc8800f16742e2881d104643ac3e2800707f530ee364929897ef093c12c8bf71ec930c61778c1987a22bda600c66d02460c4a5ffc3d107922ea25fed37907f52f1e38f87170b1e08443818bc716912fe615a82b31d492e0e2a8854f17052fde2a792171c412fd60a9800f01852fce0f4811097e3048c0954bc995860f4c5284bc7879a2c525d1c77b173f017c3de87c70f7e43ac3a9873b1b792e7693d8a38970708fc010829096ef1c7c5a0c3af076202c41484b2396920ef45934ad78aa6153c1ba8ccd15a7008c1984aaf83ee443a279c3e909e52ab62bd9172951300f49b34a5d87ce34d252dc71f257121862b3886094970d148914a478aee) (q (ReplayFast.packedGroup 6 0x2c76077809118612c662858b9290bf14340c3885e962f0bdc0b848438e8e210a589c21323d52c3e15a829b1ff12ae618e8ab8961b146c8d94b038a32067a55ec1690d62356255dc5350d5e4f3a548c1fb07190e1e1728af886c71c7c3928319070e1a2412f84b906c529de1698afe94df10f408a4a6d8ab6158431e4a69a50a26020b8ca1d166e05c45994a65871e138a4d5d14325b123a628c915888e32a441ed417182e211c447486350c66084c4d5869d11ea23dc2b549ab8a3e23b638f87170e0923a6109871f0e2e47ac40cc51f0e0d11c60b884710426206447488ed135629ac33286a706661b8c38f871707761c14284853310121dbc3d78849163605a435880c502fa0dc4360857102460c4c3c5869891d70c7493548e984261c7c38b872511d223b435388eb06321a243828703097e194c1b08365071e29468b280dd00960452476c21323d920660b88c1904261cb438f872b0e2e1c9440c839514ca2c0c0b488ed0d3a1c143818509223a14cc404876f0f5e374c0be818125860dc403c8223066e09dc55d48ed8c6a18cc4768a510c6a18cc47691d3079622c2532ca7307962c5240cc1711832084c59a88190f231e4453283bb161d206631a86330e3e2d04476881914a30f2c45949ab91ea23ae47b91d290331cb438f872b0e4a474c88b81f903f623aa3c8c3cb076e29a20b8cc19042605c45a18b450d261e4488883bd16491e465a283cd16251a4e8b98b4482e311c460c82130f2205c440c8b350c6625b40f4816114a223c48f0869291e30ef44784693983207a40b08a51166a18cc10991d3077a2c6457e82e50d2626ac8de8b2094a3064493b481988e205c43c88c1904260e5459a863310322b0c58e89ab0d4920666698c19166a18cc0f4871f03220f345fb83b3161a0b949578abb09021a920b8c7911832084c5a486330c6e2c5c0b88ac3163a29dc5858b3d02d203a489041718a4a188c1e98a67116622c40b486b123a605c4181831d06e230ec5344171916222cc8e986a10c46151453684a902e2206453747919832084c52891d102c22cd43198635157a2b0c3c8838f06321a841b04abd8e4a23a438f925b157a47861de88f291d323a491a838f0f412af638f925b02c2084c8e983190d420ef41b08afd071e0b9455e496d92da2b0a8e8cc1914a22cd4109927d19a546561c4838702ea08fa528c4711832084c3928b490c6618dc31a8b1714a22b0c53b8b0b167a1e441c780e909c6059c890c9ab25512946109871f0e4a0f4c53188b311620b948e98a5106321a841c7868909c629b424c81cf03be478258bd121162e0f2c53b512187a60f345324b4186462d024b6c49512d944460c89280a21f06641484bc7978e1dda4d7c1df023126ae240896d8c3e4862477c1df022d23ae932838c8f2323fc480856a88e311c44d346a58a6a47448ca4471935e25b447789ab132e091460c82130c461a9431b911101c6121429a88050fba11c43c88725246a25b44d58c190d4a18dc88884850a6a20243d782130e3e4a6417488eb15f2448458591d309c60c6434f816706c2050c67e496da21e25b2477c8ef134d4aa6292853519fa20140d1874491df26ac4cb82451832084c31186a50c6e444407184850a6a20143ee847125521e461748535101223ac4748afb23a64b3c4778790a553265c1c7936925330f2c9428c190d4a084c93e82e92515462e28f918aa5170edc57e527d8c661c7c0c892bb076207e4148832324f94a161748a62a50318cc38f83b1076607ec18e829124fb00b48e952798ac618f293bc71f257648cc0de526583ae0ed28f0d1e10179431e0b48d8902921934863817ca4bf01340b2525b83220c541d851ed8d4e47b2925c09104ed48d60fb81fb070d48ce2f78792a3db1c7c38b91eca46316942eb41b38e5a1cac0d9815d01d6079a917c09104f1481e01b9149039547be1758af8a3db1c0c8f5c5e50c35069631d81a49c3f18fc70f51e1890249da8dec53511de20228dbc31d076146ce25485e291df21240b8868b258123b647788ed0ad546ae1ab87029a0305a468051a78e3e1c5c381468783f60fc4343856aa32b4b3c09e9279018923f621b827291f723ec47e856a8d6b06d406d44e386320e220b8c6b502e21c7c39287f30f5e138a8c5c69d0e091d3e29a8dd310111cfe29a880910922014292816b0d5e10149608cfd0d86205c3a785710dce0d1439f516f86460ec2658c7f11961101629a88090fe61dbc357816b09ca47e40be8405006a0202271c4e3252612641818688960b1abc36149af935e0ba458449ab960a26aa8adc0f503cd2b0e56182df05de2b42561cb0b05ca2b0a5c0cb7b17022d5c6c48b5e934705a44d15141802e00840f480da842745048ad9113042645d42e8865d0b16163431b916ea30f477421f517585be0bbc5644e2b84aa091c71540e5824a03928b9c3d314e1456e88982130c6e12542e791470b1a162c8ad916f812210fc8ee8272a2b72afc8a6c2e515fd451e24a85cf0cb945068898495042544fe90b91e09a6b061469a4f6384b209341298f62a26f16442c79096a227444c4d3912385be26da890caf9077a0f4c57e8a6303220ec4181831516ee2bea889c2f505d22bfa888c2e91601443e1748a18960b0ba4582510ba68a1b02881cb6d090a2da24d1d1fb0a61265e881899705de) (ReplayFast.packedGroup 6 0x26424bcc97905d228a24ddc2eb137500ae9b8881101aa05dc888401d803a00ac06a536b872a1c5c396872b0e3e1acc39281f90bde02a4994856b06464d8c0eb9338a6a320449855341882201da957c3950e4a4ca48738323255d204600b8810843b024410e532b8386132c0de529f82ae06f293ed067068a3c9a93cc5d10c2219726e4c2091b9148662c48616a3db1a7c18c835ea2030824168502184c20e54873838c9ce302c499443ff87da408210ec21d12121c7c1ff86130ca604545a480d10f760ecc590cb21155630ee1de8a9496430f4c1dd8bc090c34a7c5f743ff843a179448483ff022a0b1c93e863d07fe2d2438f821d022a1eec48483b3058e0324068808b0bca30ec73883ed0822218413c827303ee434401891010c2e2c840d251018c2a4daa739d045066a3ee2430c115058e03244d7808b0e4a39cc13781f71ab221842a14e738ba61c94131839524f24ce2738c0ef169204542f2871f204211e4738827904e610fc1ca81f721a2162c266823324320692738c8370ba6185c28c9101096e140a61dc3ff043a04544848c3b082210949854c3b81de179423c88371876185c2e9858b087d30ee38f87170a324e7a1ffc21d0bca242438f8725092229b48c5863d0b4a16b42d78c3b04e64cac10482c319be33b41d992af0fae31a41ff8b8a99df0bac8d943ff85d646cc5a8421d9726242438f821d07fe39cc6778115169203448f68279058239c28f6c90919de045406480d1172608745a48e7307fe0e5493b91eca50349dc16551ed8e3e39c61d98b8a99df39cc1ff821d172624242488a6d231639c461d8279142209dc31e85ef0e3e0b3c0688cef1ab2008c19683af171543c61758b709ce72424878811507fe03445c98e7323d949e631d863901de4d4403b9021256549de1609363223b0dd413950f1972624242488e71187618f42f790f101a20b3a677c109021e33ba878c491172639c461d863d0bde087413b8279231629b41ff890914220b3c0648109021e4474677c0c904161cb4395872509ea439c67790f0a23b1cb438f872b268635640f38023065a0ebc0cf928123d9418e7ef90eb10a539c65c98491231629b420f83ff12121c941ca8e7103ea082c12d932b02ea33b495782cf20bb497498d93289ce71c7c38b911d0e0539c65c98491043a2424396871f0e561c5c93c43ff843a2e4c484872d0e3e1cac38b8209261609cc01091bb00ea41745a4843f0e2e1cb4395871f237624241ff82ca90a3214432686491ce52146738864b1cf90ffe1ff8850a0bb24242489276843b242421b81150192087412f905d20c34ca4165505da0ba2e4c21b84252042087413181f7169226bc08a89090e3e1c5c39290631ab2008c8308703237219f41965061921210dc08a8b9320ba0344830506389ea0e241909222a0c347b4546d143151941765c984370e2e087412f8909022a03245a485d30e5a1cac38f86b310a20b2a810c3ef23163fe6077847890a307dc2f7932926c618f418a831d21aa069210ec909086e04540688b49135e109421887170e5a1cac38f86b3172603dc12282970e4a4d04104826905820e2c1d9936f14da0874195905d10a2192c5c54851a0c2418c7fc902108c20e7c428536f9212034431c80ef08f24574940936b971647b617591eca683242438b872d0e561c7c3598b93268249da9b4c6af196332c496c536781da01da9a0c26f121210dc08a8b49135e10942e987170e5a1cac38f86b30e4a18e4077847900ee0fbc9a092b307194d06484934107292c8638f8725095a2c829b1c71f07624ca29aac04326f94d4e01c937ca6a316b41f6863908224aca9a0c0c905964d040fc9222a6570824084810f26554d3e030914b806e452a9a4c64b02d94d1e01b914903fd4d0e0398d58a6831c7c16592cb26514cfe0918734a59b13d4966533d8a4212ec283533984c64e8a995c1f50192033c396872b0e4a0e5412d817521ce0e34677ccef24452a3654683d317514ca62f78294a64707a40688110a63700a41974ced839e33b20bac0ed02ea01da986c0250042005c11990e700ed4c2e104827304f20e3c6ac5309a74609da971d0f104ed4b5e38f87170d3a1c0a520ca4105d6289295cc69f23914ade27a8860a51b13d494652b383f615ac1929222953b0edc1e583cd153926be0e789aea55f0e5412d838c8b2708342c9529983f207d41665285858e0452940c71f0e2e1464383527d8b4a16bc139527984e646ec93bc63d0bde0b2a832c50f17b9417672a906520ae4174938c06124d715e424f526587a62e6a90cc71f0e4a159c34484ad006147b68a191e194f20f4c5ab51d187762d3a8d9c3cb076e29f25c5d1b3151a0eec5c551b387960edc54c518b8aba49e28a1d14305d645ce1e59159879a2a0a8a1c3cb079a2ada6acc72d0e3e1cac38b8d58a24319f48cb511d89921c1a888c72d0e56374e05380a503cd1de63bc899c8d6b029c35a4d59a376090a61dc5a50b5e09da618c8050a652fde0d880da9727125490c4b49839a49c25a2c1d707112d0e95e8242968312b40a04b3d898e1c1258bc2ad05363dba484c17105be24224b6c71f0e2e2062484cb1716de25b459e82130e3e1c5c484890714fe462c8e94b3d879e05c2477c1cf11dd25b63198b3d042625b41e88170967b05c417a89b705be05c2590c69d0d11)))) (q (q (ReplayFast.packedGroup 6 0x284401584810cba49e416282c70c2609e493b80470eea032c95b888323a51dd638f80d5014e0ecc43c42dd8d420d7a015c17b06c6242443d802b058e3dfa015c87b043a24241b180250056034c06582dd0e4a242406580d3004a0d8c5089277256e09c4036822302f618dc10e87750c263dfa3bac535100a1dd4069871f0c4621bc0c892bb07620b1482e89b1079a226243dc21d12120d8c012802b01a6032c16e871f04f20b1c16092bb12da21be43d886d93a20ef44e242dd84124ddc13c886f00f221b2015c363004a28440bd8637043a2424311802b21e6184c39f827104460b72015c81103d628449858079008e0354016911113b2059c8fc897d07a625aa012c21d02f600941b189090902197430982c50e3e00ac95d887993be0ef44f9402b83d643cc408838f00564c2a39fc20b1b324ce2012c909131a032c069817b14060d8c10e871f004a0e5443c81f504ce096c10682c125761cfc43b83b710fd1cfe31986370c6a087448482450e3e1c94873856b2612199419293b323921cfc440c97d079a25c239fc6230e7e21ee1e683b713cd1cfe4e4873f139521e60128909131a032c069817b0c6a18cc10e8725036e022443c86111102220c1ca902100620c942b5487982f6263401281b706c63dfa436d2bf110d06de1ca8909019605ec31b86350c660d8c10e827321a20dec11980f510da194c30881b707da0fac21f41b783ee032c069872d0e5600c40db856b031a2d02436c0cb10da0644830486d81964a02012c909131a032c069817b0c6a18cc5018363043a08241c785351012212401280891efe184443d897310da2cfc43c487b90f62cfc4374973806215ac18f815706ca1a2c36092c10d62275a012c38f041218dc122930b149e009c012861123a625dc3328623237a25cc39f89d4949f082498580270c6618d438f865d149e0b2c9b0819107620d34675498d843a07ac0bd89091646461c4c68079008e0354888816723f225ac1e58970a30f007410580d5005a4ce4879498d96460874484836302f60e540f586370c4609cc111837b2222035402882dd0ca6461a16ec535100a1dd44d88535100a1dd41e5898305ba26324d8c9b113920b7607482dd04f60b2a591c21d03d60e3c488802b808e00aa4bbc977167e275a488c90906c608749a844f58e3e1c5c1638702839314d48fc880b03922c8a0bdca0306c60874484872512de21d44888a1126d605ec98c938901a6032c88686a526ea13d4873803107120c8417f82e9076e2d920bdca1112de21d4396872b0e4a082413c827124ee01e402392cd0196029c052910d03d614d40f3880902ce0dfc3b7817b02860d729d8c5e5274f18542b5537794221c9410492cd24ef09e4138806d1ab12446484937706c6280c10e896f26d644349d38875071e4c6406580d30e3e0bfc1748911076e2d940c892bb076249dc044925ca74f0e549ba8209167d4dde9b59377071e4c649c4c2ff270f0ba41e58a80a6ef4dac484821d06c6280c4b7839504124dd48868b3ea6eb0bfc9c3536f85d64dd29b5c21d175d2cfe59f92cea673184c1068915a5ae474a44ac91511293dfe21c865c9407280c515c2e916e1280e10e89f093b31c7c95c8613190e474a1b1c5d506c608744ec49b9a6e2497a447c2eb13050d8e4478725140648d410e85d506c64df443a85d3137626e42f285430c2e4aac38f87170d3a3dfc9b749b9843a17544bd836326fa17542dc8a2b0d5e26e2515c71f0e2e1b0c1e6884d14562dd2501c21d0baa25bc1b1937d12f6223c48489bb0baa16e44d98a0322120b1c1118abd887a09ba501c71f0e2e26cc55e83cd1012280c5ba4b458e3e1c9418a8b45076127fe3b8925686c70d8c10e85d513b325ec2ea896f137616e44ff4363843a17544bd8909111e27643929235043a175443a85d3121208242d283630ad617bc2a182ca86c71a841b149d98baa25bc10485b9087a09bc9558223221227624d9c9b313b1223e2ea888ea1e743cc1e683d3130943ce4ca83cb13a128261748a0907a628b248ac2e91229366601680d4913f0ba444f488f843a223c43a84250ba610dc2d28d990bca185c879863ca5570bac4db50f38e3e1c5c392851f0e0a1a9c34e84b70a86178c0fd88372672077c23c4d9984d22424165821d1212223c43a85d304d2169438f85ef149e4daa680d2ab1a0128ae4068a039b3214ca447c21d12f6223c2dc896f14064df451582eb26dd223e2e982690b4a16e410e838f12f643cc2f2863d111e25bc501c9ff1375223e43a871f0e2e26ec50189b7111e069434f87050a1214cc4048849018a0bac4ec50f392f621d42d285b9121243cc501488f85d6223a501c96f137627e44ffca0313fd43ce396871f0e561c5c39282cb0e0607e434f81a50bde43ca4fcd37713f14e1e1748b5c93670bac4d9537da6fa26c298cc2ff26314df617589cea6ef2dd417583d31321293e52782caa21b1224633c2e916dd2dd64e082eb1409293e0fc9361157215aa515c983079626c24fcc98307a627024dec9bd130626cc86389b0937f27fc4dcc9f9137126ee4df89ba93ff0ba44ff4a03a21a1abc0818c66937f0bfc4df49ff85fe2dd24ddc9bb13fd27e617589f8937f0ba45bc497b92f626fc1748b7c92f726fc5014979949e28ac176897a92df25e417f82eb12dd4dd64e7936f8796) (q (ReplayFast.packedGroup 6 0x445a4c2c71f0e2e1c0c643869f23a518e631c915d1ff1081601b9149040925e6030805f1fc525de021913892db15e48bc496b80c2017c7f043ffa31612441ff491583ea083c01841b3837a055c0d9490587760f3c58f4881910229cc1dc8a98913f1604977436f8d620dba447c6a711071c14265836690f321e454b83b914e122061e783bb164d21e61e783bb164921361518de08f1b475488791b88b4b16240944363945627c20e4ce5f01fa3b0a0dbcbb72581059e396872b0bde0a5473880ad03cd041617f8104818b223c4c8402590f2213443c896b10f2242406285a505d2184c01281c906c6245c1e68902804b21e448480c50b4a18dc17491030c22184c32881b70c6a18cc012872504120b243ba8a2b0a6a2cfc404876f11024ca4010802d261615ac03c818102ce1e341de8a6516b1220638f8ab924b624148e94879843a031448488810b4a184c441887906c7242406286110ca206dc31a8633004a1c7c0c892bb07621dd4161856b06460d8a440c909018a16943088613036e18d43198025043a1dd438f88830ad62ae443c45a5836e25b42d2487b92ea21361748a248b4b24240129101109a16940e4484d8b4a24240129101043a21ba2d2c909004a440410e85a5110225dc1e689b08b4b031490d85a51456213417483cd1212009488092991702245c43d484d92120094880929910991696062921b043a24240db802522021c7c0c883b113e20c0c94c89ed0a6a20243d78b770b4a0f3444c887b13b91696484802522024a6410e887710f6270a0dbc909004a06dc062821d0b4a25d444f8613122916960628909036e184c0129101130a16944bc82e9236525e64bc82e923a116964c280c5121206dc30985d50cba120401292990b4a26cc96b91d3079626f24d9c909004a0314309910125322e64426c9731366213443d86a5138b0ba45a64985818a24240db8613004a440410e89c912fa26141dd89c4939308744848025036e031430991010baa197424089f1253227244e8898f10e2362443d898693a306dc48480c50c26175432e8481043a27c41e589c8922b169494c89149393242410e8025018a184c8809299139a21dc426887b0d4a270a4dec2e9116926ce174890293630ba4511497985d229e243dc0c50c6a18cc01289090e4a0b44167884d04160834143928c909b031431a8633004a242416882cf0416083414392af0ad5211e6f98ebd01fa39523c6c16702d229943c6477583f207d416445a5841a1844168454398c61e1a0dbc21d036e1dd487941b79406242401280c50b4a06dc174854307a60ef453e454395060eec5b341b7841218dc2a182d10ca225ac10481b714122cfc3c682e907a629ea3c6c2e916bd169610e89f307a6262a2a1c38f1689031601280c50a861c7c38b851f0e0a13440e24543a6d6150c98c82ff079a04122a1c21d121200944dd854304120b2499d91010bca0a5405680210056242401291011d4a160c98584391a7d150e48480c5004a082416481f9220208744b7897b26d621d438f81911572496c1d8854313120c0c0b48b3f16ee040c95042dd82c207120bdc553005503163c6821d05ba242401280c510ea16940bd938726311e3617f82dc8b4b0b7417f810505d20f4c54042dd843a21d4062802512121e340bd85a5132208741e5937c82f71c94104838f05a248d42f2861505ba05ec2a1478d843a03145ba878d25562a323c6c21d071e2d1443d45a5843a4aaa062c21d137608744b7878d0b4a24240628209043a262498c910d1b111e3610e897a8b4b08744dd821d1212031410485a512de4dbc4de45a592120314104821d173225e450089db1a02264a062c0c5043a25ec4dd896f13122cfc3c6864d221a27ba062c909004a0b240fc82d10bca08742dc85a50b0625ec43a89bb12de15ac4c48169018a2134423880d0ee21eb429a818102fa2ddc0818143060627e44db936f131b1a7c1b24989a6ea26ca4bec3cb076e26224bbc2e91459222e44582e9121d25ce1748b52901702a41654025901600944b5c2e916d9244613c837b04e521ee1de83d31311202e012821d13d91e360b49109018a088c42689ff04e51cfe326864b218518861a08f4e86c70e5493b42dd84120e3c6e482350ad605ee18c82dc820b0ba45bf402b8bca185a012c90902f60d8c31b8025036e041439f80b90a6a202c310802b00f209e410482c712da0b0438f92bb03911cfe1b1890902f618dc01281b7020a284405c821d0a6a202c310802b00f209e4104873f0ee906de24282e916d104164848105004a1c7c0db82c704120b0495d896d03930ba40e48623879a0edc5b341c9969e0ef45ab41b78172280c0bd8637004a14d44058621005601e4484810506c606dc05c86370a6a202c310802b00f209cc0fb838f21aa276429a880910922014292862305d22d6c3588b3f102e1b043738a2c820b00940bd821d12120414105820903ea02e431b85351016188401580fb03d6035439f911102ce0ba450492a922b229e2082c17b004a242408281c90f1a184c3ba478d8eea1c7c8e492d70d461e323bac2e922e647820e4c21d03d60d8c05c817b0c6e009429a880b0c4200ac03c8273020a0e541bd911101a9041605c817b0c6e009429a880b0c4200ac03c8910805704140e480e301c2289a012c17b06c608744848725004a) (ReplayFast.packedGroup 6 0x376a30cc52f00be018430c444f889e1ab2623c1250246311a6e6c66d0cd6311e6a293a51b991f3e33584a68a73162c67f4537812e311c29c85370f9e0a0a623c203188e1dfc29f90fb0505311e62382029cbf07a406881c29cbb474c3304b4d969a46b20cbc19b032d33ae0238cea97af14a42928bd69cab067436f83b09ca3209c9ae4e2b839e06f26ccc3ef0b1236620cbc197006137ce23b84790e3e4a1a36dc19d24511b5e36b86db0ad537868788bea9b9303bc23e4dbd8166116a6dbc5e70bd213fa6ccc5e90ad534fe2ac861a8fab1f943ea4d0186f605da675c0ab0061338e05280ab08f5332609a803083131e240e5409fa1f6027c14281890e6932b633b8310990f0b0c9584c7b85660e7c16991a8901f16044074c7180660202631c0550b221d82602c53524ce1392601c6ef0aee17fa5e3d2050a9e485a08fc121023e048c5e34bfb8c1648925dec0b526412eee10990e2976f006c6564bb1a192090a1a3cbb1068e0cf478a4bb19dde0cfc7be467f8d0619fc3974b81a1fe0c2a33cc67b0cf21cba36ed15d0dba17d41d94b7f8c2619725bec20906cd2de630693a696df082413c4b69817206f23ffc603249e030228bd11f0ffe145a5aec57d0ff619b45264acf96ba2b3c174899e8b6316c43974b5fa6324df25aec2ff05d626625acc2471fb12d360e881d901a231a494f815d01d52d1628f870896831c7c389865a967f17242e785ec967b02e41674b2d8e3e1c4c32f45d18a1214ca0aac5cb0ba217b2020c04100c5053e0aa8005029d2c9e1ab91989533160c2ac85d6849307b4124805f265a07fa52fc0610c9215bc12c8fa894a7294c1758a5e94af0ef452b48e585fa0b944728a98964b02d499d92cb00612a6654c83bd156d2ace5fd8c030a1e2aca525c5771495291e01d8a4694070a1c8df45ef8bde280a4b6c5f912d92c8e1a89120869f0d3c9c94b0d8d9e4ae2475c6df11d52c0e2c69136848300dc1204a0b8af6282a579c6d716192ae636c8ab8959b16d46de44f78aee13da522c52b14891b2e29586ca910707cc60244f585524d621ffc6ff06cd087617e82eb1591085689383f483671a9c38f87170e061a9c48484f5058608748e181f50e3e184c10a84390fd223bc1d983ff0366274227ac4f51105289e086865c8b5f012c50944f5843a085427a8a010e3e1c94484861323922b3416582d10b5e02a40eb8a2695b310f432e4acb965a2ccc2418b34936326c452c4ac5977a0eec55349b187762b72482c90514d513d627a871f0e2e26c2546c5830c3528a61728b6e940301b450047ff8ffe1f02338c5810ce11a6e2be804323d21a6a27aca29042a10e427a88ef0fd20874392839919920e341a58c6913a324c44e84a29842a021c10e8a009427163406e49db951a2bb227ac21d042a041c08580871402470c38f871707321a9c27a837713b60d9227ac72507323324353872d0e3e1cac38b81e722220e3409d8705036a2c0a10ac21509ea268e24a811492630b9417e8a8111cb0eec5b2474f87762eea10ac71f0e2e08544d845af95e60e62271c5af0479085656588e514260b0c27a8115134608546768cdf09021c7c1d984e30e9e0b9417e8b78836707a40d981c28e9f0b9417e8b7d16ba1d3c51444e3843a1c941c484e3069e31a449849a3942613d408a849119da179410e87250692268a498c2fd12620eec4684a13843a2b2c30a92310bca239427a81150922280c52748e58e2e1c7c47289b18d4e1c0a271c72509c5239635388e489c7138c1c585af2369239638f871715961c1447282c309ea337c1d98ced03ea08741ff8b2513a1268e1cc8a030719239656584f505a21a9c59189b1043a13d43928ced0bca1244501838b164e1c7c38b83670e0a050c2848ac51426268c4724a13942e0bac5094ac5958a0bac56c4b2789ea49ba591cacb09ea2c8c1684b2583d206ca591c5e509ea04542488a0319be2c8c1a58c6914060874392839919922742591c4f519da087439289b2962715d4030820495e70d341c64aeb8b0e48c2566c71f0e2e46aa565c21d1bb12a36575848315cd29ee0518bb094e748b42314a71a3be4cca4d8c11509eb242427a871f2392032424a8b490c26289c10e8c87257226c432e87170e0e134c31b863322c2034414b863f084a29c40fa916906b627648d78a7314f6382472e8e5126aa394a53dc24d1fb63f4c9a98fd694e722bc1dd88e094e303245a48a27052e0ccc07b8a711c4e386472e8e51048e15e49774a7194e228ac7c58f9726a63e3a538c05f00c23f52532c2d313fd13d635384f4949f3d8c7158db689eb13d48d348838e3e1c5c4414a038b5e18f227ac6a7162613d450185af0bca338a516c57d1f85280e50186a70e3e1c5c59e4a2b84a64d1a501cb130c2a087450186a709ea2c4a501c5af0bae280a513c357069a4d8c16544f587fe1c7c38b870509ea1c0c06480cf043a132c1b38365073207ec18b90e70632488c07593b10b5a01da504c36706ea0d92501c5af1f0928062d7823e93ff094463849f98cd619b472349e78cda1a624edc4cb0e09275e00d8c7a8fa719ac34c444f8fa6113a4eac2df1595274648982eb1393294c1dd8ac692272b8c1dd8a5e91cb2bcc1758acc91bf237c17e82e51225237e47282eb11bd26f605380da93670e341cc49b18e5a1c7c395872523b2))) (q (ReplayFast.packedGroup 6 0x2ec6c583dd267635dc2ed81ff058232e41008217048e02e404e8d31066a07fc14b80bb1b160bac5564201842e07fc1608cb9048e02e404e8d31066a0a5c05d8d8b0af608043c1882b07ba4cec6bb85db188218120ffcd5307ba02ec6c581ff0f66317411382b705d60ba458f83bb077a1ffa113c0bb1b1607fc3d98c5d056e2bfa0ffc0bb1b16343c0e5829f07ba2bf4391871b077a0e7c5858d310f721c0a05dc3dd03a6076c05d93251a1e072c14d8afd1aa60edc1cf83bb15f234c4531834b16d2027205dc1d303b602ec16182c71a1e072c62e81ff1a6230246098d91191e06f41a281a710ae29e20ffcc5d042e0f740e981db073e31ec3cb87db1aa605941828c8f037a069c53e4165842e099c1348c2505b6361a05dc3dd197209240e585eb058a0a5462e8d5301760ccc1a18335262d02ee65c803d0052072c10b8247052e07fc3bf87870f121da43ae82991a6202ec18481a1035a360c3d1802900320f7499d8d7707ce05941ac84bf1b2235fc2bf866d025a089c6564309997200f41ee81cb267635dc04c80c281770f740e5933b1aee026414b8c8f034e0ba405d429987ba0f7c09f87b9061235fc6c8893d191d092665c829707ba11a4687933b0bd60b146bb829518ba0f9c04c82990492354a14cc03d042e091c14b83dd03a6323c8e58341034e07fc53e83bd0c322a0c17f86131501092662e803d0052085c12383091a620cd412481ff05321dfc00690eb04550c261ee83df06960ca2124cc5d007a085c12383dd066a07fc3bf90eb0f4609245a7854d06b219b46c84249842e091c01e833503fe1dfc8758e031ae60c241248c25088a18663c3875d077602ea2a6cc5d042e0f740f181d3158e0c4c00684dd1b0e09b4612811101fa26d2234c2171972091c14b83dd04f60b2405c809d044a34c41cf8335169e354c1ac8d910afe19b4100877f21f61e8c5e1827e888b04042118d7a886b10a46b941cba6da085a08bc5dd0c09000608b8445186e10d403181cb09021cac38c852f0cc2193400080911b3a2cec4dd400188d2072c21a80630c9a1cac38c84810cc2045c2228c370002333c29791650a9e15449e187731b3e05b46d941178002333c21a85df00a6018c0e584810e56079438c81d503ba1984326854d058e045c63681bf0202069c4c8454d839610d4031864d0e561c6424086610002333c2ef872103aa077423482c10e0e0ecc0e08b8b041223944894469839610d4031864d0e561c64240866103ca07546368117020227ba222c001199e10d402980350c3201e4623806300b6072c240872b03ca1c640ea852d0a5e198408c864d04b2040c4fb888d112202044fe87490ea61cd44128445147239c46d94435839611a46368101086a361401f854d0f8e1d7c1598ec28a9b10d46c2846918da00fc1fb4469886a36140e58001199e10f461b86190072040c2348ddb238609142a5d171010111a60e58001199e10d46c2843d186e040c30c85870af211a4325926b0f82091441591650002333c14b82c126ba347a234c435141e361221ac1cb09021cac0f2871903aa10d4203938318da376c08b865f0202192c4f744359b6610d46ed841b1b3e072c240872b0e3214bc32f9348886b00046678435238609a46b344358836367c0e58461090207940ea852f18da045c21a89e9186d072e6e381cb0a9510ee1618a128397371c2158d85086e018c2b98001199e014c02183fb0f7a311c1f18619039636cc9da84071a3e31b4188c1f1012e1cd20e5c6191b8e10ac6c2843700c615cc0008ccf00a6010c1fd87bf0e761ef4875805b03960104128822f266a127a0e5c7c70ed610ac6c28001199e10dc02985df1bba072c3fd8d45274a136a0e5c43700c6000466780530c321f1c3a9842b1b0a010c0e581491a71072e6ee8dcd0f8620cc3de87a30e6e0004667843700a6311c031805b085636142b985df0a46471434b869909b6107c9d28d9f1a8a102c234846b0cea0c4469a8312812703f452f40018876018c2ba854d0002024c3268dc6812710ec2a680630396024c6c282ad0a5e10bc24b8c3701ee1864903443b812610c46c241cb812636140e585750862018a0e5c63f01263614156843b0002018c2168dc7039630dc01b861904061e1c3a881030101072e0498d850c7e10ec77780018c82024c6c284071b660ab402d85c5103a209439b87890406072c0008c37083a367c40f84610856371a21dc54d0126361421a8253186d024e0498c370b020ab412992ee8127160402282ad012615349764093887610a46cf8581008a0ab46e3809301ee1d346d9846107f64bbc3e387bf048a091c3c487e51ace33e4231848d00da16ac31f8ccd22be3d8a3a6c4070c81024e29786410a5a024c8b18db28127371c2148d9f0c82011c2c08045055a11841fd92ef0f7a091439b93a9012633e2320cc6d007a0ab4320854d0e9a30dc21d8dc71d7a36142c083fb0f8e1d7c0808ec29ec7377419e8d449d8702fc6e080991a3e4ed46d94ebd8e9a30dc32084350a99190675e8d850c8215fc2668ddc8c8331b43a68c371d7a36143208ec29ddf10d40314ec3886a004a320cc470c813af6636803d055a160410187871d4b1f144994e71a706376a426d27f10951d36636803d055a094c07e884d1b66026405f86190e992136296852f276a347c426857b2702) (q (ReplayFast.packedGroup 6 0xccc016856307de0fc41e288f907fa142c7a88f411e3e19dc09689fd1e190f160e28b3b07de0fc42798f511e820f1478f82c10cee04b4786459f96760ccc59183d1078a13ce285893a878b0fac1e243fd87d623e428583c598f63cc20d7c4d10d16149419983eb07da0fbc1f88c6d12be3d447988f411e7206bc1ce83fd119a1b1c2998805100e20fc37a82b507890ff61f68f3907de3d041f58f3107e23d44345852507b214cc4048805100e212441f83c50dea1c3436386c112b50f1619986eb0bb615e46818ef506a23c7c0f984f30b3e168440b41af87d6257c798868b005a158c1e288c1125e061c1b98807052a1b4441f8f0d035e0ff436443c5878a257c1f58f31005a158c14a8f0d073e3c7c5918c7b9a063bd2636c3ef07e21b6c1de83d311810f161ec83c51181319e48782eb12c124b61de892c961719dc096494b910e12144a546c98dea1b24363892e9187230c28f8948825b04b454ec39f062643a48cd491d83220eb2422c84521f63942481c1ed007a026491c40e981d2240a43bcb0b153903a607080e910ee30a448e4537807a14da62ec0fd013215e44264c478af2212a620c57d093d245e174891698530fb41f78c28981314646044c3787da0fbc59e4c2989223fe24afcbc312be23624b2c1a10a41257e4af896292ab25844b281b712a9257e286895e984b37ec6fc84e91bed30261f783f10da52f0e5e1850f0a2225625e1c8cf0a1623325dac16109b52da618a835e96cb075c0e781c096b309ac8bd4b3d8c6e11da59dc193252d2c7e0c6815703812c2e1e9874c953b1d3454e93128f2f2c2c1a1879696172c2c77d83391dd52c2e19b83451f112b6e37e86f90e5d237646e899c94b329641e98aee958f0c541cd44fd892619721c3c2ef070d0d1e27e84da83fb0d1c0fe45e58bca179c3974a8f82d2060246ec2e9159121ce43982e911b92a0e6e9915a94fb153c6144995879e265253cc2fb140929ce17e82fb13dd28b62a88d4a945328a43268d489453420c32590929417319c4f749fd85820a42141c29f050512863ec924309410a0e16985dd09ba002c14149f786ae099c97c49e98c923f9a4e4c4f90a410a7614e803f020237024dbd35f062526d617d82e5136d244e3368312800f15cc00348a5914a3d7c1278f9491cb1974484861f0e621982452c25516b1228e0ab80d49017202c168489185821e4a0d1c2b3018504860d1812102a5223638a87250cc1215e30982ca85ab0b548a746ad873e2f0c14242f38ce21ab41798a728fff05ac82d92e48847108c32e47cb81de18dc249847a829f47cc0a741fd83fa3e8a3dcc4372051024e01980928f3b17c427d845a82cb0b4c0b2479786820cd4792478385521814877919a8ee7095c78b474d953a2a3a39ccc3d04491a5e24092268ceb491c19846418aa6185a30cc1e903811596030824d0b4602043ce92a48aaf0124664454d8d6e0e2c1c683190735150e93d877a89ef1b648db429385260452271c573093d131627191b10cc10c3e336839f061d11a645288a3006111163928a01071510d62f4845a86770bac5da43099e96079a16dc5650aae187a10ec21d14522bb20fec1fd068e40cc19d8f36856f15e42b9857d21850a662b98a2c8493160c30b82278ab215442eb42018aca155c30b41ff862e0e120e5c16b268a2c120b2c739045d02ee10b83dd02ca343c0e58201013a34c405d8227184a09340ff839f158e09a46a940bb8402027469881650396343c05d8d8b07ba1cb438d8d870cb619241cf8b64844f089c0ffc1ff017605941654227844e080404e8d3102ca072c68783dd04d60e7c56342278402027469881650396343c05d8d8b042e1c8c1ee871b048e093c65c8d531b0e20541ab839f1b221c0c3778b66840305940ff80bb167905960ff82970176362c39183dd0e364cec6bb83e70bb6080462e822705b6059407e8c25049232e414c8d3106120adc6c88703067219b437784f704122b42124c20118ba059407e8c2505b6089c1ee933b1aee02ec6c585db03fe0a5c10b8a0b04921dfc32490eb1b0e380c21a416585b6089c1008c5d03fe02ec6c582d1053234c41848165060a354a0b2c1ff0402089c16d80bb05a2362c62e82991a620c241ee933b1aee1f2c2ed83e7052e08240b280bf18fe0adc6c883390cda13da0b2c1ff0176080416882270eaa43ac0b28d52861331741ee81d303b6323c0de8337034e27241048a7885b7089c1008c5d0176362c10b87230e36074c0ed8245049a091c1278c251972354c6c38305102a323c0de8357034e364438186ef1505089e17282e9044d030e01d81a7018509262bd90f91415089e1008c5d07ba4cec6bb81ff052e02ec6c582271972282c01e8542844f0f7499d8d770176362c1008c5d0bb607fc14b82991a62092463f822725d236443af883123090a661ee83df027e30246098d7f1b22291c6474249849207fc1ee933b1aee02ec6c585db07ce0a5c10b81ef0e461c6c1ef8299056e364438183390cda1bbc27b9135041208a456d42b7a2f6099c6a9429987ba4cec6bb80bb1b16080462e85db03fe0a5c647803b25d21d7c41882eb0c01092605d8d8b0aee15bc6c88d87181234c41138cc51029089e1ee933b1aee080462e87cb07ce07fc14b821703de309463f805f25d21d5439a812d024635fc2628c8e8403) (ReplayFast.packedGroup 6 0x7e40ce449d920e127417288e6893b07ec0fc83ad0322241c172849c89db00fc988449d87a622b224dc7a1120d11be0fa81f7087223f2236c925077a2462234c1fb03f224720cec2010595062e0ce818a88cf07ec0fc91d488cb007c90680cd24a9101600f8b4c87fb1ac40b4876f0f5e21240be8b770d82050c96a43f197ce2f442418bea87df0ec41d685f30f250fb60778a1a860301842d1824d06010fae32986570cf10f862ce85750496171a1e2c04327590ed61e68aaa86e727e472786771ced0dc685686772089062e0fd81f90dbe0ed20c2ca73159d051e2c18616828b02445b7412d8afa0fea074c1e92655038e104826e81c31c7438240df8366197a017c52b035d007e00f8944805b15cc4a3859b22fd007e00f8938804f147c26d401f805e009c016801f08d204b41f583f102d603a435380e101be1db440280e309b6050c0be40e398121424299895881bf04b4604859f01c22334074816b0a521eb43f880df0e8a060c0c2892f1a4646e4494830306e1037e97292d9025a3024070886b0b3e23340b584650d5e14a437183eb12b2037c29a8809101a1dbc071894d08da206c339925725c2050c0a2814681c730a4237890c81bf037c1f683ef0902119c23c894c81c3038444580e1025a03a4353816b0b3e1abc46781871852253c29485670aaa158c2ae890f035e1b1463382df239223ea070c12d01d21a9c0b5859f08ca1abc37183eb07da0fc407080f71852038c92b818102fa050c26d85090a6620243f9884925b24b9436086c3093601842dc85710ba210fc34c848110821d4412c840481c705ac294876d0ede1fc440492d925ca14cc29a837309da231c233877681c303a42cf8465025a05ac070814319fa038c1e2887081c705ac8fd837281c31a9c0b5852907d60fc426d85090a6620243f992e501c2038c42f848107da0fbc06f846708f224da070c8090f5e2014438818b0e8a038445a418b8306062c46091b91a460c0c5bb88bc81c70fac35383f109b6142429988090fe64b6424e849b02d6217c1f586a707e2136c284853310121fcc97286e301c6218c0a3c06502d61abc1f083fd036e2aec0a385710ba2345434c40e38a6620243f992e500ca1b8c07181b7157617462b887cd103d03a60b5859f08ca04b460488b91242248c074885e8b3f1194096891b0a3e0fac1f886a717691196232816b06661abc09683cb07920edc31888090c5a167c1cd85d10cde22bc17e88d08ba3174434688de8ba30ccc2aa801f043e0edc1e48567005e0cbc47988e11ef60bec26885d08b3f04b41e586af02d618c4404862d076e0f242cf8731004a19bc34688f30c26196c21b865e8d1b1cc4016801f0daa0644382870709a2184c0e2861901ad19be39888b3249a2302318c76f109205f41a286c08c5b142428f8533119d167e31683cb07d60fb4337843f0b72072c0a1859f0d1a1324318468d90ea30a45a4861911a2233c24188c68cdf05ac35780791de21a2c318c62d079604b437183eb07e218c446184da8c630fac1f68143039616e421f809110e918b6240859e8ba3473c43f459f82d604b42cf83cb02d618b434585d10a3e0bac45a462d836e319a2e8c3eb07e2136c0a18cfd18cd167e4b08955068a33f22cbd0d707190ff61f583f1221605f4345876f09b620242e843c589021224242862d11a104b62cb859f120204b4493896911520f2c46c83c5076e24d40c88e5f122e22621e2c3fd0a12258c29988090ede21240be83450789167e09685970792249a2cbc3cd025a22840968b9910ce248c1e9863111722024406859f0ede1fcc42489210d8e142c48f852507c21abc0b592c1278a4b64582881b03021a3c34685968c6314cc28583d31242167c45c462d986e231a2cfc51b167504b649f894907a604b2237c0e1111111960178027005a007c234412d805e009c016801f08d225144a4812d0a4a0fac1f683ef07e211bc3b6876f0fe2202429a85330902142426d81610b3e2f0c36d8df31182231c978846525ca2322237c949025a0ccc1f583f108de058426d85090a3618b435789388c5b21a4299880910921b04347868d0d861fcc1f086310cde06040be859725b224e22cbc0350b2e049488d87630e6e1f9c40984a50c5a3584972466f82d624e2318c5331012212436088050fe6203429286310da219bc0c0816b0d911b4629988050a4a4f14364cd2712a518c696c863112a519be01a880d024a446c3b187e70f9e18c6363881a88df0f841f583ed07e221942cf88c902d606040be8079028600d426d85090a66202440287f310921f7497292d90c621b04361859b00c20494347911b0b721d8c21f87370fce204c39a8481103e1f3c22480e70c5a11ba318c66f0d1a1b022d0c6b116ee244c36044f38ae237921fec16b12ad04b60968948878b4b044ab412d825a132434583ef07e20ff427f895f07890ff6279929712be0ff22cfc6af119113ce38f86c50a4a0fb41f7818303b211fc1fe8511113a235445a88c9118e05ac35781ae87fb1a2c1e2c53307a6202446a88c910924b020d7c631181d04b6096868b09922cec27981af07a223da0d7c1430a66202442481af078a06444a292c112590f1624091cf07da0fbc0e081d108f22514960894a835f050c8e78895239e06dc44382e9121504b626481af02c20f442cf81c51676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53e021814e8d2f19246c745fb824a0fde021815323220fda287c97b12de26ec97089be84fb19ac336827d19950f562968d4d271a374214fc6990a8e461213ed3a5196505fe19f8b5c82fb36fc6958649053e0b4c422411b9b2637a49aa8dbe81431424287817d0e421c64382868b02361c1c309852d03aa077413e84d10382221c050887f036e05fa13ec52d0a5e2f545e58bdf0906226a0bec50f07aa046c28481d503ba14b429784e9273217ec72f81c1028609f40b5817d0ede20241e6853517a612144f9450f87aa2e5428783cb1549143e5b6811b0a12077472f850d85d227b21eac50903aa07749d0850c8237046c1ea8b950a121c8438c939f02360f545ca850903aa0774286d39d0a1d0f5628684d10a1207540ee81c102362ccc1ea8aa48a1b046c44b83cd17d1046e08d850d11320f2c1e48a6a8a1b046c28785092741046e286852d0236220a286c5090e421c640ea81dd0e0a13440e0411b8a1207540ee939d0a1a046c444872b0e322cbc5888a1d0d2e193c44ec345036d222616f83c916a1143644485090a5a2afc28693a107922b52285c9f30a1627aa444c2ef2299220e9688bee8a1b2bbc2858ae88237220c08d852d0a1a228208dc11b0a5a06fc44e88a711120f240b085fa914f2ccc1e88be891432f7c17b8b30913b046c26888978a124e6a441c89d17c9193e0b58cfc84fb292451e41bf94d60bdc553411b8a121c8438c81d503ba14b408d81bf110e143c327887f04fa1c14050868b036e2aa213ec1ab04f9193e28481dd03aa046c0df864f04f9143e29684eb89d22fa45ee850f154913a644a8aab0a162a8a13ec4e10a1207740ea811b037e221c296827d023631242708b3309d2160c30d85eb09d513a615f8ca284fb21fc441411b84fa14b4284811b09d2467c44b889d85ee2cca44bc52d0a1209f408d84e9233e14b417b8888912b14342888be28bf714b442a8b9a89d31c8438c84b70e01046e13e852d0a5e458c28487210e3213a46dd87070a5a14bc8b1811b233e22242fd8bd3090622546d744e984fa225c28481d503ba14b429784e917be2f745e58483113a2f8c28881c1154522762968bdd17aa142439087190e02226e34581b717c1225e28487210e3237443838896913314b49de48978a5a14bc08d919f111217ec5e984831b862256324888b886e018a444cb310a162ce213ec5090e421c6430e827d0e0921fe2418aa70a1a2f7a314c5610aa6186a13ec5f90a5a14bc8b185090e4207540ee85890c3607042ac85610bd6275c95e83b30962460431484e110fe345c0d5827c90ff21fc39081dd0766193c274850d1a3609f654a8a6b04fa29fa43fc52d03562a8a314c50903aa07740e0852d0a5e458c43f86291926366c0d593368c5314240ea81dd0382221c2308628910f14b42978bcb179a143454f46298c52220e21b8c968c5314240ea81dd038218a4327c1ab154918a62dc8629086e370a314c52d0a5e13a45ef8bcb0c52193a43fc1dd0a1207540e08c951a2e06ac14d8a6a90fb10dc6be48758b16186a439c05f00c20172438c01726e521ae335866d1b024e9469940a181422a8227dc0ef0922485423e434789f60d1a3bad2790c621dd432f85cb0dd921a6398926c90cf44fc8a0823e8d931cc430986c90cbd20162c3880490cb19b42bb86ef0bba1a6441c90fb0f461ab2431c269231d216609284a490af4dfc198485596322e5241fc0b50bea0a4240bc4910401203e0798030900f01840818cd91b510ac6158889e900b09a48be47f3824a129a2afc55f0b5616a403b80308fbf1b5c1d5819e8fbb0e3c33147cd814e2fda2d8c34904b62b5c10f45ad8b5a16c23d6cc0b0e69007e00f8b248f43007c5bc4557803e155a3bbc01f19d51b5e00f86d6832f007c0cb4775803e39723adc01f24a9055600f81548e1b007c91546f5803e2cfa376c01f17f51bae00f89848da3007c48a46c9803e2762362c01f24b91b0e00f92588d83007c986468f803e4b32346c01f2565069600f81a48a8b007c2a240eb803e03aa339c01f22ad19be00f8a5a8c73007c9114631803e474a316c01f155d17b600f85ec8ba3007c87345c7803e4372018c01f006115ae00f856a8b3f1bb4301456990b21bb43ad875f106620c434c854710a9159e10084148ac7048c33688828abb1c7c330430f86720c3a2aac045101d14ae0549362893b15a424e42998b020a6212ec25d178d07fe0b981fe8a4f18e46e4449d8d6e4ada236c5291b4d11a60f88a5c87fb095c589418b81e64d0200ec90705be062c00e81f503f2215c47a420181de11ea0d7c16b251d067629a83fd1011062e48382eb1285007600e82df120d060e9968240803b07ec0fc801d11fe23c41e983ad032222c200ec49d003a28442ea819c803b00740c189250aaa0f2c46b4183803a060c23483cd08d9060e00e83cd07a622da00ec1f503f20b2c3ba890703f60e3c10083d30a561f7c44d88d31176062c1d783ad02d21ac441b88cb0d8a060c29381af003a2312295c77503ea07e41658201077a241c23480d105d221f2100c9071256229c4b381690d6214ac48381fb03f21f7c0c583af075a20dc4ae86c50306149c0d78951003b00743e58200893b241c24e87a08aab1dd4483852b81a20ba444b449d893a241c17288730eea0344456449d893a06843ef419d83ea) (ReplayFast.packedGroup 6 0xb421282f1184e32ec6ba806101f20f1608182f3855a28aa178c425005a03e41e28c1518561604022846107f619c43e387bf0f121f9423182f305e212321e2c02d078a040c212852f02ca2f6465f43c58902178215ec58101f214bc02d825704821e0439d85bc84371e0439d830a83c3154c2eb41dd8a5a1a420b2c0f904a619c2029c2570ce100b601680a109660002016c02d1ac60284000852d01f222240168d710cd6131c6aa857d099621fc09687c310661a64371858f191900b6050800109920784134805304b601bc0b280630ae6010c02d821b188a05940f0826900c615cc12d806f048a014c021805b0436028400084b3186619ac09285730086016c10d80f907f600b48e289770f7a1f9c3ff885882cb1afc0f0826900c6016c12d806f00a60914383872103ba14b4297887f184e21cc15e83570692082469983b102460f149c08d7902ca48dc688416587ce07bc0518164878b364c031872b0e421c6432d8d8f0d2e1c0c98f42bd83c21cac12d826900de018c07c8719057a4c5432d869716aa0b4c68882c10f2615448c942bd984e079407c81d50222318407e89c683c3117415e83c503c2014c031870701f207540ee8357164e01040de8c6109da309a22ec2bd078a134c38380a10002131c259845d1b250af61e284d303c2014c0318707014200043908719009e131c15e887f1b1e1c0c6c9856f0dde03e405080010a5a14840d084b31bca36021e2c1e100c6014c26983c50142000425985730086016c1fd87bf0e7613cc0928c3314723742279c0630ae6014c02187190e42013c15e870307f61f1c3b580f90142000429684f28b1f04943e3876b09e725940a944ed84a2069c52a44d383c2014c0318707014200048e184c710fe18ac26984c9096613b43bd87c70ed61d7c07c81a702a6003c0d144ed988a30cc49e9191128d134e0ea81dd037a018c43f862b034e03e405080010a5a148426484b30dc6364c2798d80857b0d5c97b41e187360d241ab85870e0e07d41e2804f238645a48b287190e421c0c05080010e5607940f081d503ba1c9c296852f22c614842fb91cb09661a240a082bc878b0e6c0ea870703ba06f41ab81e502220f1222ecc9118c2363c5238d80882b15f444343c581420004390852d132e06148e48520857b157c2b5422987c60f946ba421b849e2e8a0e3c259100d00b603481ef024a016c1f2852d0a5e251c01687bd173e17643f387350fe60254224845d185d05f621b8cc682370af444f40f9911203e408d8cdb0682225c653411b81f20d0c1a2889718f903e62ef80a1000203e408d84bd274a354208dc0f90452177c0508001023635446a089f70b1e307c0be80630082071c2698d32838f094402d82290e0e177c6448035110505f611487070bbe322401a812507d20ccc1349199220a087c6998297002e013c20a8c571a6e069c03081c71a124ed41618d3b18ba353208dc0f904521c1c199872103ba046c1d9817d102a09a42c39199220a087c43f8297002e006c0278415276636ac6538dd518f234ac6228d9307ca018409281a7038f0c443aa84ec82fb077408d80f904521c1c19980a100020754296852f00c6014c0be80b90076069c0de81c70436318c167938109a636fc1e28c448437014c01d81a7038e018c4448dd51a5631146c983e9024a07c404b887323461dea0e3c2290666099c4fb919922564e2c6958d93052e071c6f4417d80c61c840ee811b076603e411483330a5e086c13389f7009648149c58c790b6215b42a88de900de45840be421b8e42077408d83b301f2086c35fc0a1098e000210dc06300b608a419988891baa31e46958c451b260fa402793150ef616c46f487bd1a0a43ac10c8251254a19941b4832a823703e41148707066607540ee86bf037a1c44031805300b6046c4fb858f0082086c12287eb181a00d44508c61110715cc5d147eb83ca08a40ea89f70d7e04440298063276a028400087eb185e02640d1875f0f8e251c2698c268fd7014c0d3872b0e320acc07e898313020bac161865b1321086e39581e50e32075410d82c30cb604440c2411b8d7e4ed413d82290666053463c83c5188a099c8cc912b27160a5c6f4864902350f160d3803b0132375409283e904520ccc43983c504b634140f782b319510f16439803b0132375409283e92332364c2b9877b0f7a1f1c1e287350ebe1fac45547118d7e09ec07c82290e0e0ccc40a82692332441443f8297058622240a68c79188a364c62e8de881f303e41a280528d7f013c19982c10ec2154444840f9868a0ccc2c3822904d2087c0279105052e2054383919910fe14b42978c11192231242be83fb0f8220ac35f8ca327020b0c64a8c85014603e235fc57d0dde22fc08b87108453177c199872103ca078438c81d503ba1c9c2968d2f271a358c1f488891ae219ac1a18345196e323402988150b0e49144418c23052e0e2c673929b03de0ecc9da86bf058235746b6870318b604442bb85db0dde03f489a89dd045227022efc337066a0ce44448ca719b622642ef48a18142134c000489b802e4a4244ccd71100a336a44bc0a109960002024c0490981222605084c90001221e19f91e4845b1f243f3822c9107161c12f926090ff21fc0218039182121fe6488035184d105629784148edf09344fa44158b521052383c8050bbd)) (q (ReplayFast.packedGroup 6 0x81e19f8bf0840b1fec8c8812c83db02c400941e7871e1a3a0f2c45908ae17c42814063821e018a000c0010fb9077600085ac83ab00041f541b180022a0a0c3c0010bc9060e0008ada83030004184417d800219d20b6c0011ba50536000867e8273000433c40f980022ec2050c00109dd01be00086b280cf00044a040658002491a031c0010ce50176000813880b700049244053800246ea025c0010c5900de00090d8805b000439740138002079a006c0010362198a002c00f000a02fa000c00d000200dc0094001809600dc031800100a605f407c80450dd100060068053005a016c2b985790afa018c0008c7d0302328a000c02d014200040dd805d04d6470c8bd8de880bb02840008cd727aa336a02dc00d014200040f6802d02ca00b4214800d00ca0174649805b197d0196006802d190232ac02dcb5900b50176203800d005a03e42d1805d0d5609ac8e19169052e0194033805b194e328c642886503b9019e00680a1000212f48bd8c9880cb00b4355829704d645a440a8407001a03e4032835122f6322464a8b0b19090196016826b22d2470c006805307c6016c6518c850462329a02ec17d00a6330c1fa913b08e5016e0508001037600b439087190a5a09ac8e185488097003405084d90001003601b800c8083151c34c400d8306014c021806325121f04415800d08824ed49c184070082092c02580530ae605f4016805d00ca016c6f48d6d13ee335a032c02d189a316c4fb8c7880bb00b40a68d0d13ee32ba020c00d080e4e0c220817d00a6010c03192890f8220ac2b98041009637a463c814d00b7191c896404b801a101c9c193b500a6010c03192890f8220ac0c1804b00ba00349c1817d00a6010c03192890f7e1cec2b9805b01f2170c4bb86470cda0f5202ec0530ae6028400085c1096631ac68d912d1ba1012e006844100a6010c03192890f8620cc3e3876b0f7a1f9c2b9802d00f203e402e400d80a6010c03192890f8620cc3e3876b0f7a1f9c2b9802d00f203e40508001001a012c0208dbf096636c402ec1250cd6446c3e787d323e22164905816b0ff9012e031824f030500360318183005a012c006805d0496109c65f400d801a012c032872b0e3205f424086590a5e05b2032c17d00a6010c03192890f7e1cec3de873700b6060c07c86470b82335c1f0805d008211846f4840b12ee002c2a3844e809705f4029804300c64a243df87e5030600b4326824f00ba01bc230848d01ee4702006c17d00a6010c03192890f8e1d7c0c1824507e600b4025800d238616bc31582970132040405f400d830e018c0c1824f02fa014c021806325121efc3f287bd0f921cdc02d818301f20174020846119b6102c13e800b001a019c0328977089a0fdc2e0885f0915012e029804300c64a243e3875f0306091402581871985012e0be805307e600b402591c3087618ac14e8d16830f018c221817c8307014c0218183006e4a240314183806e1efc39d817d00a6018c02d85731ab5060613591c282fb014c016843d00c615cc21384391b2e01e407c80a10002148c2658c970086105426484b307f6372c6e187bd0f8e1f0c33581250e6e1f9c3b58833094a1f3c0a987d309be061c0c0876d0ff21d14905806508d6207a0b2c06d04ca484a029c6bf005a10e40294113a28a44c203ecc4f040d014e6be802d084e35d40298d7908c201f4297802d179e2f343cf843d0122018c57385c107e101f6016872b0e3249d2029cd7d005a109c11488891b2621ac9da9383080e34446c78c610556177421e806300b608644138a3a806f10f4016c02d006e014c35f8cba80a700b401b8c1500a6313403e8063084a32fc030889718fa0f8c01980f9014200040f281d50a5e13242598cdb199615f413e812d024a1ef43e387c306221f9c3b58833195e2164253911b0fa64ed421b81870d8e330c66381130132291407f88850e6901f644b8c7d07e600cc0be403780fa05940508001006e060c0f6c4cb09c1060e2188897192100de03e803703da014c01680f901420004296852f040a4e0435f8c611af20f9c04c84c90966364c6c0857f024a0904031887303050906297852d270235e41f380f9084a35d403082af1205081607c80a1000214b426484c7096631846c78d9322f23604899886b024a1e145448833275d01f6050800100fa131c613405380a6028400084c7184e00b460a807d81f201f43c382ad08c501f602287c525a5014e17880a10002131c01680f900fa018c1028d7d00a6331a102c02d05e20f1403e806310e6016c0508001098e03e444b887f09c205f40f6857504820af43bf87870f121f9c1f380a1000213242598d931b0221ac09284a70efa11243a0417d81f20284000852d197615cc26484b30ef6336c66587c70f8609f4092876b10661a64894815280fb05f40508001098e21f42c0889701f211741028437192e105403e8670882b03e4050800123e2370c25e93a51b96105469e445d884a018421b8d96840b03e42c0825304090f1620380a10002131c0168c2f1af2330c6d7888b057b160407c887304ae081407b82bc85e3101c0508001098e00b407c82f1185e35e466183c500a6018a1e2c2f1080e30bc0168cc301f210946ca806107890bc624080a10002131c016872b0e3214bc1788661087e4774527827313b50bc60508001098e) (q (ReplayFast.packedGroup 6 0x2e4c226411f856a0acc6ff8ee31d563b3c033c2df05c6019a00dc091052e001c08f858d262a1d8408a8cdf00361254314861b0bd6179c1d9832f05ed0bd613b809108b9047e08f844d1726117216cc0a907de0a3208fc07b052e113408f827701220b6448486610e620bd216cc07b247e047e003820f052e099c08f845d137a337a08fc45d089a0a5c48484950cc2001c1078267022a480c3e5873101ee01ec108834909b20eb41ab83550c7e091414d8a9b17ae036c95e824b1b4a02542ec915509be07bc276811f1c5a38ec71984e11c7d047e0f7805f006a02043a48753104a047c8068ff107ce4cfa08fd0eb006a017c0f7859d09ba214c2e282d90a7a047c39a44ed83de3c3c7828f131e1213862ce866d0ae20f9c37244df9f92389477e8fcd006a15c420c8fc11f8d13662f58c87246e02c48dc861e89a71aec0c342f7852e0eb417b8880897b007439886f50e05129e7438ebb0bf63afa252c58d0a250be600e87310dd6196a17ac2f505f111ae111821700ca0e040c3856a80f701ec22ec2f5224510a629086d721c91056014817680f7001c14b807b0b0e097c21b8a5080f701ec24a844c87eb088c10b80130ba203e203dc4150cba01ec20a8007052e10a48c7825b161e001c14b8115009e2d244d78223042e02a41fa80a101b510a60038115009e105414b843f159a01d412d83f5161d105614d8223042e001c00e82970b1a2944048825b022a2d2402793150f76113448486610e2a1c4c39883b3082a11cc30f85e90852031c0f481e701f110a643c933d0a0a13a47fb4415a62a013c048843f19d2079c67191dc87d707440e043d5837206d400942f987a22652170c31b00610b7e03382f913fd0ab6193856a84271bec09c40d780a2035a031c01d0829001e00382ad07d60a5c03183d5089a175424a811516920b7c14d82b51c423ddc7db883f01520a347d787cb07de084c2308fa708923d9412682e085bf0f54031844d092a045400385d5055a1eec214829b1c2a3d7412682df159110a61ea844d092a018c08a87bb162e001c2ea9213159a01c421442e19c423d9402f8fb705c210c47d0444d85ee373a1eac007052e0362170c1030072152a06cc9970baa384a031c43d000f0ab40038bf9052e0a6c15a8f770f261564054828d19aa117417083eb07aa09cc06c8495021e113417b8109056a335414d8f77071e08cc1ba8da300c63e1c19b8ef8889b090c07c8191257903663c9855901520a349198e130cb603642268cf088bb0b84156800717f20fac14b865d08ba2d2414d82b51eee1e4c054828d0ab20fbc235827317fd11ae66a837501f2090c0f492c888bb001c32e8d9c85c30ab40038bf9008e0a5c03d8a2719e20a6c15a8f7680f736740488bfe800f11ac21582e10f761174156829b1c2a001c23583d5083e3dac0308f75048a03dc271807a88d7117417087bb055a0a6c7ba8e1508d6133425a84cf098e3de47b88ee91ee615c4245c035024d11ae22e848b04e611ac0038b4905c20fac14b843f19d20e3c1ba890907de198439891dd163a07a41e7874c891711ac17087bb055a0a6c7ba845d1c2a2c5c3268007052e11cc4338f5d00ce3da42c588e50c120f4456144738a9e1564472446b85c21eec58b82ad05363dd43268dce88bb0b843dd8007012204340838427162e10a63dd82ad17fe213c998821305363dac2308f6c85df15cc5fe42e1855a10a414b800705c2045424a861d17fe0bbc139442985360acc74a42ef855a0fac14b92b10bd610a4010828f0a9e4bfc3c642e18122109c156829717fe0f54400821305360acc74a8e9f1d3620fc2308e9c84270bbc4ea407b85363da2033c05f0b3a096401c857305c1001e14d82ad000e10e403387bb1eea385420f8f6b00f610ac7b4407b852e384c31f8997048a11aa033c297132e0ab414d82b3000e10e41398e130ca6195c31f8245003a3a8c74a8ded256217ac058828f00b6107c74d846b1d32162c30f856b0b66019a003c297132e091470982b305360ab41f5800704e601ec3dd8f6f08ba385203dcea31d2a3a7c6f692b10bd6008401480b1051e084c33087130762433c1ba90df00f633a47408ea71d3615c44034007852e265c14d82ad07d6098423987bb1eea3d7400384331ed1001e14b8e130c7e265c12282df000d11ce14b899707d60984709863f048a0acc14d82ad1d463a5474f8e93107e3a742458e99083a3a6c03484730fa21d1c16f84dc89173a742ce8e9f0ae6171440e873708e6109c74d446b8ae6118e2a1830a88bb040c891444f8ae64de449942e18e1617141708cd8889b005c97f889287ab0a5c1ea899688930dd4674444380be16746d044078ca2101a220c583269910ee36c83b088530a5c9a68bf887eb1e4c054855907ea0a3220ac66f0765084e00e871f042618c48b78d58880f00742e585830caa016c2b543f5803a00c4121819506420fba1f5c2ad05360ad41598f671f2e1eec74b43e1826600c21eac49517fd0f168f78b1486a30c241c54311832e140a184c7150e4a197a178c03b0ed21d745fa42bd826e05da158c06506590abe2ee8782845b1b5c28241a9824a06a401d822d0ec6054a155d11924124e3214ec34905a109f612982b084cb028495e424b8422082430f417382e60502120c07300e2004a118c66b10b108a612c859d173d) (ReplayFast.packedGroup 6 0x334925849a819b1254066800701da1cc4149826302e10a4e06680ed03ee0e6c3158293073103b606680ed073609841318b93022a14b486887bb075e001c66940ed81da03341318261135e2d2408a8b93071e088c10b8ce9087e131c6d282650d7e2d0a076c01b000e2f240f485ad019a484c89f8da50cb9033606685d501da0e6a149c3df03661cc424a85c90c12037a076c00700360a4c06685d50731033626280ed019a0e4426c839a8723006c0038293871e2afa066c0ed098a03341c8829301da03341cd83918036001c1c78bc8819b1314066849b052709cc24a8292819b1314076801b000e0e3c46d849503d204544d7888d023203341c6831701d503b626280ed09b214bc1c844d984e6125408a865d0c564c52076c49501da07a41f6c00716720f4c53540ed8cba131408a82b3135e2d241f6811902da03b41cc8273262a0d2436883550282197408a8b49009e369406d861909764552262c0910937006c0038abe888b02441cc42479f023ec47d58b0b1edd05760ae8e19049a3d7a0aec24704a6389a00dc15d048a006c24a8445022a126c31a88670036057424a8445135e136424dc73107be198432f85c9003a1822222c24502ba11140d98a01087a09141cd86e4888b05743988445021a49d2222c15d0036091424a88ef093606cc1cd84448937125439883df0cc2197c2e4849b0c1105760ae8495098a04544d786350036091443384d98c6a18cc3928245071a19d42a681fb149e173c2b544658966132c0b94387862e0e6a0aec49502b90b6e06380cd006105760ae8b2d06120e1c2e485cf098a26bc08a801b07be2d241328245000e08fc2a6838b071a19cc1cd801d260a0c5c2b585f7015600c4066846483ff16c471482471c3905761c385c9098a26bc08a801b07be2d2413285cf048a08fc003846500360e1c32a83df0c3e061c16d8007098a26bc08a8b4904ca091406380cd0062056430c815d03fe314456144c5887a0e1e1c3801b07be091424a9125022a2d244d791c3149e3694132823e870f125432e8da5003a091490b8087111a006c00383870216041c34b8464870f091436f839b000e223400d88ef0fd20e341a58c6908c9006e24a8007048a0e6400d84c50e622eec52889090cbe0b942dc8387087a200408a933116122bec50c8b012212091c26c44c58e62091426286de88cb0b9412284648037006c122800705ca119656183d314c50e1e12290e1084a1b7a00dc245073200740f484950b5a1b6c37285cf14a210f408a8119019a03ac0ac84650992006c1c383cd15851b9624a86df848a4494452858d14a11b6e24a81e90b5a08ea00dc01d00360d9a0b8c1710cc11b1e53a83d316951afe0f4816108c9180651083d3140d08562bc82150c0101f601e807c8d6f4bcc21385b68d67088c11e8053842e014a0aec3790966050200dc15d00351aae0eb80b70ba1119600e846503810ee61dc83cf15291a5e06380cd0cfd1a461dc83cf15090d1e1a388368d1f1b7c876467f87be1744018801302760e321c0c381002519e60cb8dbc895f12bc883467587160e341a4839a8ce70e2c563838c8be717441cc444384a2110a246c461091a1f5453d428f8be60a3a337c2a91d59198e00e80308cb30f7c2b582f700ca4652316c5a70d75183e98a8114827304e403283648c13182430785ed09e5037e39880de8c571cc40d986608bf703ac5f945f18122268a2f2ca2f23f22e522f0d2e304f11576085855c8bbf0bdc1c4416982d24c9c96145c385ee0e320a6c139029917062fb856a8b7b125453745b184a609347b045af895214822d6c087243d163e2c391648abb041c01b85c68ab315f42c0896d1f89152e02687cc88973d6c86090bb214e112c82a454982b600c22a1c71d0a85112e091844b0cee26da02ec05d0961150e2fb82f68a7b04fc26d441582724a9a1c0c02108290ac61c082b08223074c0f181108a5f1cc40d993948a5b1c4c2ae452389d22aca289c4e916d90b7e16f8b988a2314140b6819e87030e041bc82768a0b043c084801289e70bdc01644df89be1482277c9d724bd13b674f86711d8d138690484df89661b6a26ec1eb07320dec00944d99f223e342308f8e88e70504018445d8bce1b642b5444d8a222a1a0a6c14d09b50fbe0278cf085ef1ae435b856a85eb15440b7417782ee004a177c97113964b844e642df94622e8405e8ba4856b096417742b383a6078c08c411f8e361cb432d407b949a054a033c0390ae63f02003c00722e9006e0ab80ea800f0b7c003807b05e9001e03d8007052e09a4133801b18c6019c08f858d0ec2006464382b280cf0a5c003801b18c6099c1349193262a15443c980668037006c22e41918e0a1c742db85ec8037001c1a48355041e099c134801b003a0a5c0f48b1d032212544d78b49023211cc30c80ed01d6050425d826704d245520c8c01b0322001c1aa826704d20ad4033842b098e2d2430c42b580f60a5c00d800706aa083c133801d0c3a0ad40eb875b1692107c9b342b58a3e186214dc6bb0305064614b800706920d54108826704d2006c0c8829b1b3a1364997811e8537337c634419181520b640c8828c823f01ec08f406780f60a6c15a8fcb203238f4033900685c710dc08a401b80360b7e2ea844c8037006c22e42b385360acc7548eaf1bde019c756401b8036)))) (q (q (ReplayFast.packedGroup 6 0x13ce1ef84f28db73b5c0d38f488db317d414a86d19caa2ef2364c60d05ee1b12172c2e505fa294a362c1b303051afe1d38c390661121e4f68bcd090e2f9235bcbbd1caa4cea178c1a705e107862ad81e08d232b241758aec8d0f026403e46758592198e2f581468cc3074c0de464195322a3231bc3891bb118d617e8a788c67069423e45f187120872172ca5305ca2a022f2caa707a62fb22f0d18d00a5153e2a78d3e8ac3158432045df950e2e141e38b9a8b9f0dd403283ec8b9717945c8816b145d16f63f38c768b5b017c3b7453786722192151c2a30a6d0f263c883c90d21081602182048aab001c98e454d8db217821f7c2c107dd129616184a48a0f001c2aa44fd811e022433140538446014a27dc0391099027e0f8809e8603001c18044c58af2211224ac2510e15124e0fd86c487db184400e86ed0c6216da1c4c01b070b26d446e435186820d0c79440f581ea004a184c031010f0654043428982c2488200fc5f50cf2007a0b8d37f2719023609f82890d0d021600e83ec80d715341e683d31515018e1a183391f05006e24a808d003605c403182c500d62d241d686130989018e031801b02e2033c064801d011a1254184808500d62d24596829d07361b241d884c4853b0e2491a85d080d7018c1ef8171020e042c00d80cf019200742e8801301a2023414e86130c16184417b806b00620654590429d82e2043456c421f8bbe07dc1c241718b7a02340428063003612543f488ef111a2dfc2968389071a07dc1cd840507622c820b2c8030bfd023600d8165010a20040318637011a13f424983090f9605c4566838b039e13ea0b8c37506ee19d4339933b0595059624a81fb02ca006c068806302e21b2418a8b2082e3018c0468165053a006c0fd80cf010a17242e7821f02e20c8c2b5817585120b2a0b8c0630036059406480cf02ea023424a8085053a173c10f817116922cb406884c122320b2c30393290a0e21a429081290862136a0b8c01b019207ec06785d107be04340b8835082eb006c0b281fb00c60dd414e85ad0b960c5c31c842502e916b6031837506f2006c06481fb019e042c08681070b5a19fa14ec08d2249059624a829d011a018c4778115061219740b2838a853b023400d829d0b9702141cd408d811a006c03181fb0c22182c17b85cb062e0c6431c86ed0c6208e42e484130b6d172e00d808d00c603240fd80cf0ba2184430582f7010a0e6c1c585cb0ca219542d586588b97006c03183df011a03240fd80cf0ba2184430582f7010a0e6c1c5817101a2184c8e182ad9cb629620b8c1fb0216041c03681710025023624a81fb0036018c0468315080a006c3098b20811b1254156801b0c22018c0fd860b05ee021447781150716481403682c9011a1b1490b82950ab64c6a2e0cf91113e415a2a6cab507962e9a156c063003607ec1ef82ad0ca2195403285c0855b018c1ba8377003618440fd860b05ee02142a686ed0c6216dc24a842702290216031801b0be2033c064801d0ba20ab42ea8091092a2e4c5a4852d111a02141c6823504661bb431c84ad02e61344344432782ea18e2042c01b0c22182c17b82c70192033c1c783df21a2021413985cb0ca2195403286ec810b042c08380850cfd0ab6031801b1726182c30885f1019e032424e801d0dda0bdc11a870c852748d43864171827618e206fd1270bfd018e03185d500c62e4c00d80630526037c163922e82bb3e4c338905881bf17c4031c01b055a05c403191b1019e184c14984950b92451c21e886901be18cc10f815d11c64b5c2b542ad934610f40b8c01b02e2018e0318660810f007415683b280c7125400d8327010e18d416080d10b9210f45a4806316411ac635893d08c6b021c8d882930c691a5e09d80128cc3006c19380d114b118d621e815c8c57085c1268c208bc30c741d74327864e268a1e0d2e9249e44c2193c43d010f44941e08327010e006c16284950bc1187e0ca85048bc314b42f040878036289c08682c50a5a00741d783b30276021c31c432793460f04193912500360b0c24a852d0fd20eca193c01b05a212541e0801b05920a1c00e852d0fd20ec4446801b0c22021c0468031064e1bb431886b68783449430f801b0782034414982c71cb6182230fc01b078203441498a27058e4bcc45286088783268c892861f27160a4c97988a515aa2bbc1e08adc8c3f187c0fa8b210c56006a30fc6351345182630f86088c6b18d41498a5925e6229232fc607059118d600d801d0c57125420242bb8c560aec1e58b888c570aec54b461f87a60eec572460994ae29822f0cb49076517062e486ec8b63033426f923c8a7b2e9c1de8b8889b32dec5a983c116c5111636b8688880f089409c42938732006c149861317250a4e1cc829317250ab614482ad07610a4e24a844500360a4c162860b07322d2426c84070a5a0eca26cc4d9052514be29e836489b3006c262c0d11641126e99d84f7238d0fb631885c087231a243764293888a268a0b8c613224905560588294819b4394290401b80360332076c155005903360668495000e1cc40b840cd819a006e00d80070baa2afa066c4950526197444680ed0446085c0fb80cd0936024411a8233135e09e408a85e1262a0c5c16d83ec852703b432e8223042e0a4c04889af022a2d246d2826504850a4e6d2823c81db) (ReplayFast.packedGroup 6 0x148e16380b9044a007420f8109021e148c35383648a47033c06481370c7217cc9b343278a0a05c406282c7027e09cc00e835906960c9c20f89af0a4603844d94327803a056c1938398833f0b1c4544171818a0b1c454813f8a0a031400e82c70446085c458813f080610fc2488109021e4cc40cf8365026e18e400e88b114120d941118217073205c411b86c50d021e820cfc0d10446085c00e834b097200dc8ea8639033e132c369413f818a14144559253003a04fc458c6f70df61a7c403413f82ae0b1c1b28a09027e009a0abc223042e055a455c505018a20449b886c9115622be201843e91571a9c16383651412090c6ac855b0662215c8d7883703b22222364d3711022088c10b804d1a021e4a201c4031599141606286c90a0a0b1c13980d1030922a613981848a0b031436480d1058e22a44538a7d0ac21c3464d85049153031436480d30196007445488ab087e16d403a8ce908921e84456c75b006212b40b948aba4a6183430a80d1003a22ac3f280d1058e1412455c37526c922a606286c9114f088c10b889982b2012a364c0c5058e226406286c90446085c386856110ee4dfc44b8395114a0dd41d648a583b2073402e4897809a497c2608131075914163cb8b5e825f497c4dc812f02621412364c0c50d920b1c44b889984e60e6a44bc60d0c2a00741ca82f706ea0e6c11a82330c721e8435184ad0ff91b263068615018a0b1c4dc86c91103007421f8b5f030a09cc2248ce90f2e00943a046c996be0614139801d072a1f941ba8796818b031416482090439148e364839888df2db41758be4818b0b242918881018a148c37b86fb0c1a0b242c6846f0229148e44b82c9018a337c074858d0c2e48ec43b45138a260bac29148978592031466f811519da46bc44b8898914333bc5c548998c1a16340fa839505ee0e6c12d838d2232136c37c86fd08dd225e16480c519be03a42c68ced09962eb41a780e12745224e83887731cc911be1ca839b004a11bc2794891937625bc4bd92cf1311222e674843e81eb09041bd80f4910f221c78d83452089221e19b83391e9d1ff63d085ed0d11031616480c5041206122f3c0fd09d9100e1c78ce8851f1e3c3fe40c5818a0b242c6861719fe00ac2f38883110e071443e92bb0a1214f4444843f080625bc4bd89bf051e4b92444d2a3092d221e4348733072a00b41bc81dd875e21da062c01d0c2a183406286fb0fca0e5421f83df03b903163068615003a220c4428b5f137606144b78395004a25ec28783df05ee26fc0c1814909b6126405e910d0189221628f81c49107050c28745c3869e4684097838c8b4b16942e1488186ae15848cb487f937625bc32789be8b8728b42e1839490fb07640e881bc90f3088c10b45fb82b2057c2fd46df86fa1b7a439d37f0f1e116a435d19d254d21a61ee887690cf0bac5b9485f876e0f3451b48599c36340c731485381e211fa426cf2f113e3bca407cfad1ee63e0c5858fba8e0f1c1c01640f181e2203a422c01d1cbe057c3ad44898dca0aec5c5848912f91f9634e86a7092e1f941ca46cf8d9e038441287450a5d209625c834b0d11207e9cb83648e2f1c5c2db40e18e2a038240bd2dd073120565389380900f014c3d0470780a618f2123c247113e1c1a364c3df0c2a1b22401d08d20fa40cc5859008900301bc8a847ff8bda1c12342c68525751ff62e8838c8ff7069c76e457f853215fc2ba90948ff340b48019089161641e229ec53d0fe70f341db8bc48fe328fc5a38bb28fd7064c28047e994da04e23f2c1a50e81077634e86f703ba1e82383cfff205241dc585907e82e30d9426d81710a5d0cd63838e7280c7018c7df8335209d18863108fb9068a3bca3eec0b507520a52286c50d16d91d3e3a78aa48d27088c10b81b9036a09040d8c1b9036a06c2146cec1051a4162270c0ad00250f469bf860709c10f3e34983d1079e2ad23eac5ed0e051f4607e8e748f1b01941af41ed815a07b202dc05b0f191f364d083bd13351f2e08189988f930b4c24a418983120c2a1c4c6ab04ee0e22355c5d50711113e0ef86aa851f1fc4618428da0d2113c82f419b851e148426f819b05190a3e26f828f0199073e0e7932a8f7f1c742db479f8956178a2fec5790bfa4622170ca0305c20eba351c69d0d4615aa0c4c18910490a4e06980cb05251e4e0f5816d82da03520abc157009517de2e880ab051617da06fc57901be0fea3c8c023033d0e2e17b838a8f1b48ec2b54789805a077435d419f8042067c12044f188be13c22a4c1630a911e160d288168f07069423b4781a43229f435084d282f705f40bd833080bb148402e84da8efb0edc1e68bc08edf1bcc66e476d97820eec5554553886a154c67f4621868618823aac187028d1d363a68f9c84330864809474da1220cf481643b5876a499454343b587960ed23a3c7471d9606ac7444747835a069c7984745863226323a0c6fb0dee13ca39ad2190e5f1ccc0c3472b83ae38aa2a9c55310ad150e39285428e4f010c8fa47218036087234bc01b1bb104de09b86968e33006c30e4711861a0e9c164470b800e1c2a227c59b089d1c2e12a889e890f1c2c243470d945a4862385c79f13de12145e74483971e2e5c2418b948e0f0ce41a18f808dd715d497e46e988f211dc0e881df02cd1b965cb89c709122e5236fc1870c2d)) (q (ReplayFast.packedGroup 6 0x29fa116c791047d061e31a8ad115ee0bb44d041778806059a082c10516e9059e1048272818b1b0433f406382ce29f40629151018a160c0b3824902ee33fc00e814714fa034416282c70e660c241ca8a2d07be061c1bc90fd086e2d24214822d0a26018c2ef430982ce03143998177071e10dc159830882ef03140b38437084a05da21ac0b908690bbe1778b98870f39d41268fe885bf0c8c1474177803a160c2dc856119fe1e0c0bb424982ce031416f824886131584316875485bf031413481670ce906b60d581ad1d1902d600e933b016a0c220b3c45302ce031416f80c9019e007489791510be616a49b3863907320e1c96e445382ce0314131845305be119c16291af03ae2d240ca863908424d9a229c0c504d2098c0b3860d0b06173416f801d0f42114c21b8425169226bc15993670c7212bc293863d0426038436784ad072a0c943fe4453818a173416f801d0f42160c131816704d2183437e8437084a2d244d782b326ce18e447484b30996149c3f481410d1a0e5221ac0bb113e0a9216fc0c505c6059e0628167086a1b5495d82c505be4ab41ee8583225e454491881e10b4e060c0e290d70ce6437a16fc43502ce007406282630c1a160c2e687a115720b7c1ca4435886a0612203c2c9061a4cec203443582ce007430680c50b7217343d0843708a6032c212801d0d46147c57988ed086a11dc0bb44bf937625ec4b7819d1311114e062843704d216e4164933b084a1ba40bbc487137625ec55d89be82cf0614062826302ce007430685830b9a1e8416f8177058a15341ca4177818a183400e81670b9a1e840bb82690592160c00e826305be09a44bd802513120e544dd84f711d625bc0ec8bbd033a11ec24342df85ee0c8c63a416782ce06120bbc4370189059e00e80c50b9a09a4306858302ee0ccc25f83df05ee059c4dc86a30f2e446416f84da82cf12fc0f58177066603142e68269003a1834351888302ce114c3cb416784d20b2400e860d0b060bdc1ef86ff03061e5c1bb8166897f05dc199839482ef05dc1c78b5e82ef05dc5af4407815a11fa0bbc01d018a17343d082690d3e1b3c062801d0b9a1e842fd80b903d609a42c186fd02ee009420342f385e63e6c6208fb882ef20449b8801d0f421a7c1a59221097e029c05287fd0e5205da2fdc01d018a17343d0869f04d21b3c0628269059207ac00e85cd048a16e414b85090a322ef4340834b086e10943748487109a13b409f81a70bf51a0616487a10d3e18342c1898d097e1ff4394830d02aa008405681808bf7264c4c786b1130d179e2979209103d136626c8b5b16e23624512456d80c6141429145538a42207a282c0fd0a09148e7328d031c3914167508edd0e163b2a254c64f17b5114e88c84da88933b5c07e8e6e87eb270c4b892cf139908a6114877a86b3450c5af427f873e09fa16fc02503050316062821c81e7293c30440e999be17ec63440c581e60314162811509220b0c16f85eb243229f42408cdf01d20ed4303827304460e3c1218021061a16c4347881f02860fd42f242df818a03cc1618273058a045424885ef0c2a12042f581f906b20e548688741046a0df43fe849909721e5c16f82eb16a10d6606280f3058609cc1628115092217bc30382230902337c08881f911620e3c0748359234a207c0a1834b23722b141fac3f508924b6c3d8880d0ee214d43f844499466193c5d943f585d62daa1acc6c50dfa132c2d981390d7505c6449908e81e7061401280f2827f179c42c40f3827e03cc21f80c50bd60b0c90c818504e6100c2248b5f11061e5a079c13f018a0b0c24080f3016a2ef499d86d90e66454c1bc839904e6088c44840f3830a04fc06282c304e6088c10b80f321a21ccc20a82c5058622240ec81d1015a4cac18685b1241226ec5af84e900c503ce062813f071e0b0c1398a7d092e22240798242827f0314161813f087e05c420188a882e304fc30a80c50bd60b0c0fc839507360bdc139823521a21a8c3fe84b9110104fe30a80c50bd60b0c0fc87e5027e22a420f84970c2a0b1416181f902e2015c4428365141207ac0cf8359015a03c418d830c86b3088c10b8497026e22248ed801e833f07e40d29343063a059a00fc223042e07e45de8453003e1c44120417183f20d2c0b1815b099603c4476847f177a114c36c413f83f217ac30a87e5092e0b14161839507360bdc139823521a217b43d08689097212b425984a900ae03c44768bbd1111031606282c7027e05c4068819f04e60c9e5278a58833f04fc062817101a2033c0648505058e067c4578223042e158453e801d0212043c1fa8733064e1e0412183650046215c452419f8a0a22bc062817101a2007425c813f099614141a583590446085c2b08a7d01ee0ccc1638297092204240879331006e18e402c8733043a09141c786bb030e185c2b685e510ce067c681849f1c461bc470e419f8ff21bc4401417b8196034c0184171818a067c09f8505018a0b1c0b888af0446085c53e8733064e1e0412183650042008c03888110aa605ec444871f25750c9e111821706fa1cd45044171818a14140ab86c8827f1414062801d058e02e430a860d027e09cc0b881b3064e0894291843f0d021bdc37d869f0e821e22340c0c50a0a04fc163827302e20c9c291843f06ca0e6400e82c70e8a0c5c3d084130c71) (q (ReplayFast.packedGroup 6 0x63a1c5c38b095620522d4c69d0dee1bec403456390d621da132c26510e100360ed800c845300e411444e183f21382141c24f050514ee95a814688f3225423c453781621afa289c2a90a6d144628d879e8a1f0e3c2f843e183f60f820f7c1ef0f590ac638a82b089cb043c288446b83f611aa006c1cd001900061ef800089c302c43ef4489867e158a15ac0390569113e3128627102510462c185cd0ad50e2e227838a8773117495d43438b9a109c1a143838b9a10fc2da827286b3222c1394351882203c21a3d0810ce23eca194c42706510d0e13085b6865b006429d432b82be056401841ad835a1b6a080c103020237ea194c42504f10c8e3278ade826704cc191421f9f22340c82b41cf843e075c0e7432399ea1a141944247911609da0abc3a7048104ee1dc8904804f0cb4195813b235d007e709801f004d01260ab80cb0b52038a013c027048e05840244315a106227c7da4247804e2df40c24027804e2d7c1e681048097088c10b804a83072af4138414997360ef45c2414786a23e641a28eec804f007c0248027058e051c2408487110a133c0ac8148804f01240a384810dca3dec0138133090e133c0a4c185004a050c00e815f0a1e109c07840278292051c02486e51ef6221416292532232009a0a3c14700920b1c442814310fd052618a8184828f061423e814716bd01260248184828f419c1a18f908093007c00e814707060f7c2708049041a082c191802506b2183417b8183029210c4219842b083212d413b927d046a121c3fe87a1064a03c20a4c9bf12de25ec4dd84db0932091c05e80790206143c0a4898a8647082c161820d003a132c26091a109724a740988235075a038443b4049828e0d6400f84e100920d1c7bd801d0706051c306861509560c8c24444ab85ee15ac0d285cd046a103c2db4489891211f4975404989c2007c7bd8147137201242898383003e051c2708f7b009212ac2608019137200743d08323061913860a38b5e8707051c00f8b5f137625ec4c4896f0d4a443450590c713150d1e24b848725d50c56218843304f1051e00f820916fa0d7c1a385610e664d2c0a3831502c607ac1c1879305920c342f5815509c1051e104801f068e2df40a3835e868f082400f801d068e47b43d085cd09c90d1e00f8b7d04120d7c099814323b6223c0b1871b0c5a0b241a3843d0112177c97a82708c5b204415e879287070e0c1bf875504e1051e2b0813304120cc40a385130b4e0b220a3c56102660cc453e881124420b1405382432476051c138434781c6088c1a345138cea09e2043c32d010e0caa272c23504e112ae2e6823504e911f621c92c488f341945f4446796a20bac5cb445b881e18ec23b418f831e02da203c029028212ac22d401f80c610c400f4379885e0b1c2168272833f11dc23c80711ab106662158062803f0614233801d00c6162c00f819f071e11f402a82c70586099c20385390c2e113c2638419038a21dc91d90fd039a07640cc837900ee19fa269d0cd00610886357816b04421392203c01d0b16183417b84c70856106425a88ed080e16dc3d0832501e2121c5af89bb137e25ec44e887e88fb007c31a8062833f007c031862d0729007e1118217003a018c2c5801f06ea0df411a819f096a1ff20cfc72f0c2d007e03184010446085c12d84670b160e5400f84c7085612d40cf861714fa158439984d2833f33a4111801d0c1a23b40cf847708fa01c4289401f8802088c263842b038a07ac00f819f890e224200fc58b059233a42f58365033e11dc3ee801e8c6b10cc139462d8866059a30fc4190b6d0ae615c8b868bf7007420b8853092d17ce6db86168aff1f4476d451d8862018a25fc22304b6085c16488991371038607087fc88cf133c031440781c216dc3fe434792de26240b4897a80c7018c057826d84da17c2197c01d0ac233fc3c18486853315fc14c8fa30ae23e7a123c96f12f626fc4d59210815f147405740f181e211f2057c063015e15842f88247080e12fc953826708720244233839507be0de419782c916be1ccc310802d090e0d1c23b432f848e018c1ca80af0ac217c4203808f0112099c1628493065e00a418644bf811e022413390df009204cc3eb84fd0926032c1644407815e158412392a700c617c413384070f2e02445af4407815e158412392a700c617c4133809108ce101c16489b90196056427e44078be2099c21c80910d6e11dc5af84870669091e03185f104ce091421c80af0ac229f4048801d08ce0a5c19984070b1248646cc834d0f0617ac25b8487048d101e03185f1071e099c0488079080e0d9418184be8bbf17ac2d38c83066112fe4b7898912f62ddc3d88771151d101e03185f1071e023c044826708ce0d2c21c8091003a056c2a484bf0f1e121c2ab8406827b26ec4b7813d131116a604788a309f9169e143831b09f902be28e80ae8aaf03c43bb84788a3b00942f844af859202d423c86e9010e03c2057c06308ce10e42f880af0122121c03c84ae815f02240478091003a183430a847708fa169c33c81d1015e03c49b888370fea14742ab81c08b4f098413382c9080e1b5414384fd010e06542db83b10d720c6c1ca4091812217c2289c8370cf2441a257c96f13764afc4df4467884e018a229c3dd0c3d0c2644b887685db2b141dd82eb16c10926553823f85d6) (ReplayFast.packedGroup 6 0xa6442684ed062a1f842e282f1104503ce2f8808f0112007416482e10172143c21384390866007441283650a5e089415e831f0c5a155c0d84029803e182c014805681cb0e641c440b38a060c4427f80b30fee1162000c057003e182c000802984960e12000c057003e0074000836706ca00a42ea85c90dda0c641cc402980ae00041b3802901ca30fc1cc40e581ca00a402b800106ce0e6450480f281cb00a402b800106ca0d9c199801f0c16184414b801d07320bdc504831903920c5c52783ed0dda1064209840f0ef21f340bd813e8053015c0008365003e182c00e81671dee088c10b8029098e100420c842b096a14b407281eb0c5a0b2407a831b14060e9c120803081eb0a540aa80ad07010396296816704463bdc1b283030666182c0d081c50bc60b148ae92bb033e03d412280e500d600b64f6802d13c20ef44fd40f5820201ac07a41018a1627b207ac0a505d22d841de8b7281cb42bc7a490a91f6642cc2b880e4805b14cc40487af2526274a014c05700023bdc0b38365003e00b41ac848f00520f442a940298446085c32b865302fa00a49b8830c805b015c0b38223042e3bdc1b2801f0c22007407a8ab90dda18c411b83830b660af432b848f005a454c1d4881f03620b2207acef702ce14bc28d8359014f088c10b860b0cae194c09c86ed0dc2014a052c9ed12ea27c496789d28003015c00f860b0c22007400085d50b92195432886ed02c2132c0ad80a508ba0c74279839906bd02960f586510caa16e40a1860b0c220074052839907be13cc36b822d0c1207fc23c8a0d09d221840e58ab0814b0d7c1c48ce108d605f2000c4cf00ae0a5c0b0816301ea488405380a5102207ac080800107320f7c26e83268003091400084350301040613c82ac81eb015c0b081eb0972058c265801f099e182c308801d059204041ee828725be15243fb8131029a0d2c1cc82f7051e03d411c83ab072105361ee835f02ae0e22098c05902860ccc14b824502ce09e41198223069604c423c8a0d09d221840b48a9282630a64291856d093e4d1c7ce4101859207ac02b801f0c160404156839907be0c340aa80ad09ba03ca080c60b02ce09e4111838f042e055499d835901f2140432b85e080cf00b42db86d680af17c41da801f0baa015c21c852d111a109c04780890c220074080826704c20e541f682df0ab604c403380cb02660c9427e406790fa213c03381cf00d61882098c267084e10e40478089003a050c19580cb095e019c0e7806b095104060338101026207141638147039d04c60808067003e175402b84390a5a109c2198245052e146c09882c7058a20dc0a392bb0b8214f4012848508ee2e3a098c87d109e073c035927c8203019c00f85d500ae10e42968427011e10cc04482450c160a5c00e84cb09720cac18880cb21a6213c22a818f05861704035c2e92205019e20389c680af007c2ea8057085612d420084cf098e019c1ca83df026243cc03582c712221e4a035c10110ee01ac96f84e88263007c2ea8057098e133c2158067072a0714163827321a208d411982ee80cf09e416381c503d9015e098801f0baa182c308801d00ae082c16181a510d2019c12d839505ee0534296887726fe0b7c45283b2829b184430582f70cae194c20f81c90b6e0fb40cb814c80cf069402b82c70586007c2ea82450c7e019c20f81ed908e43ca033c87700d64dfc29084e900cd069602b82c7058604c400f85d50c16184400e872b034a096c1ca82f7071a072429681dfa57607760ef840705d2188a0e4c3df0cae194c20f85ce834b007c02b82c302620b1c0e2851b0966175414b8277044607741238481091e4e040d2840703920d1470480fd1d0d06960e2850917320fd40d2830303da14c44b941ed90121ebc1b789c4834b06840d280fd094d077600f85d504ee015c1618131058e071428d820b0c16184400e82350dda0ee424e84ab08aa123c423886e80af04c400f85d50c16184400e827904e60e5486883df05ee08d4119837b0dda0bbc0f58057058a065c26d868303b9065e29085af0889015e16480570d6e065c26d84ad03da00c20cbc521032e10a2177c797003a007c37686110c160bdc09981c509661a2422e81df90da0ba431383bd169d04ce06980cb115904c600f81df026204cc2ea852d111a0b0c25f8143072a170c95d877d05dd0406080844885df0bbc0e7c2e916a104ce0ef82c3003e04c425f84cb0baa007432b8653083e0e54163860b0c220f7c17b85c30b9e165a098c1df058e0b0c0a1801f0c1618440988133039e211c203c3cd13e5073e42382ee8267175432b8653026504c68d0834f02620eb443b413384ee132c0a181cf0c4a04ca0e7c481039e247420384d905d2217c3f983cd0c9e27ea033ce5920be416483490db00cd101e177862721b61bc40e441df8972007c2ea801d04f209cc203888d0a5a0e0c0ef86ec880f007c2ea827304f212fc162801d0c660cb420383948c67007c2ea827304f212fc24786070ca6195c24082c50972132c0a1860b0c220a5c00e87eb072a434411a84f308ba18cc254c7f310be0f34254463385de15b442a862785d22d5a312c23508d5101e13986530cae182c308823509e6117418641dfa1a21a220d2ce411c5e395c5858e5281e3205433c81a501e218cc0ef840689a70c8426944ab90fa))))) (q (q (q (ReplayFast.packedGroup 6 0x19c08482c101a203ac087887726fe034429084db00ba4e3434183ae81d7019c02787090a3e03ac35a80db015246bc1e440eb80ce032412d804f03ea050407583948283019c16080c9234e043c084804f04b607d48d791d5032a0ac41ca841f018903ae384851f0a32043c08485d109ca008c0bd817c80cf045421580670036018c07a4067a402019c38480f5041203aa07ac01b016d03ae0fa80cd81d20ed205bc00718322cd2033c25b01ea12cc0fa80e919da337c0b18211041e0d240a08067107e0eb409d406781d6242400d81cf033614843998429019a02dc38e80310826019a0e7d1b90275058e0fa80e901ea006c0e440f58416083410481f504b6091407a413f834e3b3a07ac11501d2124420f8395076a0da46769367059e181c08a84b30a1203a4240801b01ee05ec07a838d09a611bc5df8531171604fc0b186491d9a3b549388dfc82c703dc38781631d1e16fc01a81ce827f03dc0ea8649027d075607b870f0b7e058c01981ce82c7058c2e541cf839e25e43a4849f20c5073e4bc808081eb469c07a41c9800e06c41e58a6a8373001c0d88acb094506d6314854f053506c600383c4834b2284241419f803628a45c5417182e23e720cbc5dd02c1064e8578e6f21320ff47d9418f8ab245e203ac1f700ea00c20beca910cfd05ee38a871d275649420b5c64915d905a615b8169212a15dc84941698ade15c484b41639cfe0d147074131a1fa04c20b0c5770c0a449c88f4139973611345ca40278272009c030874d004e227c24f896d1f79057625b814082af018c16641558e2a1c7492884d70e0505362be93be827f0afc09f83f9007e1f1c3af92e90182069c7a1413f9e66422c5239094827b2d5c1758ba8827340e47d2833d213d04ce30e854f0ffd04c62a6856a825315dc2b4411f803a13dc8d7927314fa15aa078c013026e14da044c6af0a4a4afc0b5864f017a14d40db8c05006a0494404880d00c202043d7884909c61d2481887a30fce206c19f820718ee1b342d0407793d23f92024c089015a007426580490e621c0437a8b40809302b408f85d50cba444c056811f0baa2d040448049083e10e426580f1072a43441bb827304160d3c09982cf21a601dc0944049823e444c20f84390baa022425c84cb01e202b400e8b4125ce1a242c98545072a04c4139804905a104c6105825b0b8616dc1c6856b0bee435a08fc0f10735022604480f1015a19742ea839a8113444c056843716824724056843701e2047c1cd92e7168209141ca841f0872123c31f801d0262032c06985d10272136c09e938d071a096c044802c827b064c288803107d61b0209cc69304e604ce16081de826302b421b80f1023e4b9c20f843907360e54395887d059e0b4486286c104160e34094c49303b9047e05684371682472407883b4820319bc76740f58e061efc3ea40f181e2444a079c03f1bd503c605680f108722b62078c0ad070a17545a091c90cba123c08f816704120e3c16882cb101603c414486070bce03cc0dc81b504820af434940f389be2c82078c2d110160a241b240b38a2638c2052c0a5143902b60009112814f16343a140a5966e2c6c9678b32811f079428040898532102422881fd08c636b2035c02306a100b60e789c6804f387473d833d1c91007e10d820280030074000801f004e00b4035860d01121a7420840898b5209c2013c01f005a01ac10482c705860004306801d004e1044135919d086e211c4e383b713bd009e0358209003a000400f82c3058e082c016808f04ba022403c860d0c26109c21c86ff0b12007435184d10d3a12dc1c58027027a03c422d8486811f16a413b402d8002007c309802c80d7007c30981848093229c4dc401f8092000400f870c80930004024801f0b12133403585f1048a08241948297065e1702035c049086e10e45b7801f0309015e38a87168093000400f802d899a018a00fc001099a007c305863f0002162400e84b709a2132401692a7025219ec2f882450baa0124044808f084e02cc02b82c50ac62d94065875b08e5015e0e284eb051901262ea8001254e007c13c8389058e088c0e2821721e60754423402d8002132426884b7003e182c14b801d06661a8437685c90be20914104847d06ba09e4138852d0112023c11a83110bbe0b248ae845b043e05740358100805315cc114401f8002134400f8001070a1754014852d09920e542c48129254e007401685a503ae2d941d88876805b007411983b502660712014c01f0002195c32993070829007e1c285d50002162400e86a10dda18c400f888d00520d0c0b3402984c216d4016401f870a175400f843902cd007e305800106ae123c00f801d069a00a425b84c905ba1fac162891d014d00a6000838504c21754111860b06ae123c00f8481071e0d341998245052e133425b84c91642395427580290a461414052402d899a10fa014c2c50ff2227c407401fa2c2197a000c0010c26007a000c01f000210f421c852d00ae182c01485f10112023c016835f06ce09c41f08a0300920b2405880ad0446085c0b081eb01ea0dfc00940498446085c024879306fe0af2016c00100ae00a42f8801f087a10e4296888d084e09841f680f3058a10f421c888d0a5a03cc2f882610a1e09142138433066618fc14b882506ca0c0c2d3933b0a5e1ba4284802d00d6) (ReplayFast.packedGroup 6 0x7472f80d1018d01d6088800c807b00f4672807481df09142f840eba622493c08b40e19c9a1bbc72740cd801a21e413940c799be1b0c2f8404980360122062c00105a101ee336812300f502d6534801b037d029690e85f0811f1774142408d84c217c203bc25f04d60e2203ac03d040501663798604809b0cfc6004037803602b2015ca7f05d2262a013c00d0d2d004e390800d802600341714013801a045407a801b03320034009802b05a2431494c80e9006e05540134037a5320332013c5c30729004e0068115000e004c01580ef09020d541c780a504e5004e015800d06aa058a006c02b003a00dc009800d169226bc013807709de0994063832a804f004c00689af1692098c0158037003a013401384ef04ca07a406381bb07c20b6c1cb82d9026a07942e983950a860e32013c013001a098c0158037048a0134068925f026a130440282cb0d6e0a5c4d78b49072a0e3439281550402009a009c0370056006c0068013262a0164277854b03d226bc139839721a205f419a81b080b300dc0099315001a0074015804d003603440a0806304e6226c26084d5098601642da824301c21ccc36f4013801a00dc00e802b002613bc2a580c7135e09941954013801a00dc015804d01a2226c26080590026096c16083950b8605541844013969209cc16585b50a561adc2b3400d806e0074015804d0212043c097800d0026031c075403781ea00dc03a8263005603244d7801d0a9210949b34075805600dc1aa838f099e0d6202cc4cf087d00de015835500b223f4087838f003600dc2a5854f01f100de084810f006e0d2c00e801b01a218e40a08063058a01cc11b84d5098604c407085f309c9016621b802b0212043c1aa834b071e09cc02c854b0482060202cc2730212043c01b8333003a013412280f7052e03240688639059601d402c8241046e1adc35484e1099e063c25c84cb09fe1c242758171093e148a013c32d003603dc2658431084a023c08f84eb004d01962168062805700ac171802b00ca03d403bc01b0a39019607a802b04d20b2c06780c90b9a174c00e826300ca01dc8d387d50bda0e5438a85d1011a10c4062818b016a0802062cb490192007406783950ba209a406882970b9a174c1318245003610949b381391142006c07b80f0811b033c0648109021e1084062407780ca00ac03b839504d217342e98263135e2d2406780d1084a4d9c09c887680cb00ac13482cb01a20a5c2e685d3003a098c2dc8245003603dc199838f06ca023438491a70a1210c421b8b49135e126c100842500ca4d9c31c831b0e9e0fc4358879a811b0b2c2e685d306ca023406880c9086210dc5a4849b0b62136a09cc2cb003a05d4249843b0ad5047e09c8483068d03c62418064814310b408a4077886e00aa032c85912d60bca02dc61b0bd21e12015c017022a01941ca802b00b609cc00d80d100ca0dd403b402b80560194050402b80b600ac032801704e607dc5a4839521a208cc11a863902e612b43d084650e1100ae032805b04e64344032801700b6006c08f87970c3a006c03181410a7200ac263820101e1047e032801700b6006c08f8077003a0b2c1398b490a561adc11982010c7205cc8ee84b5087d03c609c80f0823f01941ca40f1803603dc24184190325019600b801b071e03c4032811f03d205dc068851f163e4a5438486290661047e00b811500b6005c0328167071e006c139811f0a9e2d0a08fcb4900361854162811f0337006c0cac2ed049105ee19d8b5a82cf1c241c7816682ef07a40bd406581e2005c02d806502ed05ee90681bc82ef006c1c78273022a2d244d78223080609946ac8dc9000e2b2c0bd81e9074a059e263835880cb0e3c00d816702ee04545a48065058a158453e81410486047c569406582ce07ec20282cb164205d400d873316420ea4029802500ca372435d870682f7001c0bd417d800e2b2a0a0c58b00c503c602d83648113131c21f401780b6050488e8017028203c4044805b003609cc314854f1655050600b805b0f2e03c400d81b0802f016c139814106ca0e3c0788089003618a42a78243002e008401192b123b60cc464f8cdf076505060788719011103c604480ef80360662044c0ef0112016c139838f028103be044838f01de043c084805b04e607dc1658365026e03c4039863881130224050c05b0141022602d80ef04e607dc122839521a2244411987970c722e64229842b01a2006c24080f705720aec5c58abb0c9219141758089144505ee30086c7079e4b3c50f8a6681df016c0778163871e09cc8628141800e1204052c223014903be02d8273218a0286139801b21a201de3cb81b080bb12442f7405b80ce016c16380f480b7016c10480f480b7019c02e805b009e26bc5a481f50036001c1e281c903d2031c30c80a1072e00c428f8acb19a603bc443405b80ba2d24033825b03ea034410682c100ee050443b83b30e3a1c4c38f861f00b505065a4887726fe1b741d685210556136a077c321072901de38484c70e120b045a491af234e1b8c12d80c901a20a5c4d782450036067c15b8b8b10a2350c0a080ef08f61e7438183950e2a0da41c6911900ee193432585ad1fd501de03b802900be42dc85a87ed215608ac4218a4a82832e2c0d28077005242dc80781972169017602e80f481d717441ca405d8856)) (q (ReplayFast.packedGroup 6 0x99c6b240e38be2038c1ef839506aa10c410b82230c69038e2198217044610c413b40cd9bc61bbc6ef40af8e5a1c6c04580a7806e196a045c5d5042e088c1ef843d01c9020e40e882321f61d4414280030105015e12c830a80a710ac26d4027801a09e200bc01d00b6014c048801b0116009c02b80af0b1a029c8e181330e36005a057c0570116016c04880cd0d2d015e013808b00b6006c21580ae804f022c029805b0122006c159800d2386009c057861511da00741cc8419099e0e6c50487450322015c3d0402781220acc013808b81ea016c163809104f21c8202dc43701ea04bc162803101222d240be405381c6051402d843700a5016e11182170df21bf400d82631001014e0a285830df21bf40718053003a147c00d808b0c522a3402d82270036160c8f5809104be045495e824308d60d7c27781b881171bf40a2858301c6088c10b86f900a6007428c809100360a5c3d091cd048a097c0458189022a2d2416280c9235e127429d84250a4e120c26385c0828b038c0488145028e060c0448acd250a09e20c1c01d0df21bf40718053028e1e8430a860d028a024400d8491030609e402986b314da19620c4c1b30f19060e0a3851f0122060616382c319be05f68d7813a828f147c37e814501c6088c10b86f900a6006c265814723d606d423583610391051e2c683ff028e001c588405b8036016a0a2c0e30446085c048800d0446085c0a286c5073505161be839881c703d439080910036038c031800d05660de408840e3812209dc13780e3086e183a09fc13f1e69050e2f48874827706041dd8a3503020eec09d819b0286060c0a28bbf071e1e6c104817d0eda00744ef874f033a0bfc2408ac50e622c343ba4145936206041dd82fb13be006c4984143830605f43b686a703020eec5df8183027606340a285b903122df40a181cb177106260c6814502fa1db425e89d0828b05f43b68183028a277c17c818a828b060c09d801b158a05140c4418d827605f43b686130329062e17f8ac483130bf44d8418383062a541db8a8683070eec1e58b84830300ac00d823f158905f61e98c3a82ef184c348417384a202020b8c00704a6452a0b1c007113d044e00386eb0fb1025e2bd80070226141a032c06505fe058a032c0651f12025c82981710e1640ca0b8c09720a6001c0328f8902e210bc727810f082e40f20b8c163208a040c0b84163800e01947c4809720a609540b1889f2065058e0b181718866393a0b1c0651f12025c82980070ee6058a0aec06118e1025e21e8e4f012e01947c48253000e160421b8425208a40f4081934e821f15d412b8188812f10c48194065a046057404b905304d2470c087817100360454032864082e302b40ae409782ba05cc8e18eb902ee40cc2b98171142600646438ff5054e025c0be80f7015905f68198eb9021e13ec727417182ee05742dc817082ef05740b991c3021e463c900800082e705746a780cb015905c601b80ae82bf00dc031415d82be0554727905502ba2014829856f02e240cc8cc82a118c609147e886490b3a017c24a8a3905a6208c7fa87510582475c75c4171a0aa0574402905302aa393c0acc03902b105760af81551c9e41540b8804f02e6414c2b7815d20660a846318fd1058219243e48ff482e709a48b5415da0aa05540ae8e4e82e33c940aa8e4f20aa3ae415f81a702ee40cc2bc884b0f8e1d7c0b9415f86aa057c0b8903302ef3c9475c81a720aa131c82781c50e1205d63798aaa82e703f4060417186aa3c940af8eb9034e415415f83330af23c9428a800f07ed059e27c8bbc82bf057c8298167086e41120b3d05502be414c13491691fea177400381551c9e0d5479280350c964dec819815f0862414a0afc1551c9e0d54792803520aa15bc0af9033085641140e38163883240f20afd05502aa393c1aa815d9e4a00d40acc6490ade001c15a853f19ed055613385f0826b099c11d850f04b9043e04880ac81e715bc2e28829225903a685b863f0c9202bc85c40cb84ce0032063c3fb109603ca062ccf30615021e08189ee80d7026445f924f2481012e10485f080630004048800101a200740744023826a2d1409a851f018a01ac01190d704be082c135801d0b9a071406382cf0d16043c3518159051600c40c5804a80d704d41688023821e1a2c068801d026a147c70b804b01a6008c21b806a8047147c065801d06562d9400e80230196034c3ad803106560572011c023026a147c9288585003a03142e685ed0cfa055410482690526021a0aac023003a161406285cd0cfa15ac09a851f1c2e0344345810f059605d48e3835303060d349d9818d0382074421b847b0097121c4bd89bb036e26fa011c585003a03142e681350a3e385c92880cb01a60344087826304be0b2c025867d0ad6471c0ba83530272008c0c682430382079c0e8843708f6121c7c88f2706822d7a09cc03104660cc2025c0c5026a097c16582630b9a147c70b92510196034c068810f053a33a412186b7004601c4025847f06ba125c243901f16bd04d600080d1025f024417140c5818a03440878184818b03142c1858705a10316087851f110a434c86b815f02b2031404888450042157c2eb40c5910a147c16e916d0189047e0ed8660821f007439886130dea206207cce69049a3f7a03bc26900ed03c613885f0818f) (q (ReplayFast.packedGroup 6 0x20b441985770666279a046c00706ae0d5400483490666021c04680bf0a2602c4787864b086e3c2a05fc3550692021c04680071e0a3c842ee80c5086202fa062c64b086e3c6a05fc2151e2902361a4808706ae0d5400486ef000e0ccc32480b11e0a177460180a1104e20bc33590fb21d61f1478e82831dfe023425a8e070ef63c52058c6ef0aee19b4052c699107a20ac30140a18aee059434c408981ae00348c74087858217d4368816e80ef1a648f3877a80eb383c7268e7f040a39a2039c87704121822037c1230cda478a033c345024619b454e405d815e157200bc01b002d016e87e8872804f1df40a440218d86337a00cc01b00320b4200fc2090036034488080198592005e00b861d0be2006400f8017094a11f200fc7bb0149006600b85eb0282185a00bc0170122006400f85eb052200849928a8d269a153c2c682431bb2003413a4019803e48dc2f582910162348c2208dd9003249a49928026808b0244088401f8122007c022858903f2016c37b86fb269a0b0c1628115022201bc3d081e104260174137405b8cc6011200fc045003e0b140508062808b16249a682c3008a03bc13c85eb02ee4862022c2c50332045200fc5892699005e000805b008a005c309806300020244900801f0735005e000809100ce0b1c00b801d0b5209ca033c0010c26018c04884cd00e90116022805b000101160008091008a00c40c08278808b184c10e401f80021a9c00b4009803e00242128f588013019c7ad80091e6e007c21381591c21007e0398f3d00ce3d6c0048f371e9e011421e81331eb23bec323801e808b01dc0338f5b1e9e011470880798c96021a03bcf3d1e9e03dc03c843d00ee045203cc009012210fa03bc0671eb6002479b8579087a3844030849f048a01dc0b88efa80ef10f470880671eb6002479b858f0c9604d2039c4391c22107c79e810500ce3d6c0048f37008a00e43248a5f09e204f2033c07300ce3bec0038009113e3cda039c0671df6094c12a811280cf00240228ca51e52018c03391c30196384a033cf29026638446528e9101fa01cc1348067015901ce02280091e52018c2c6800701ba483c30e80190692321c03291d51e260e7c34b89a4801310c40044051858e005c30e4009801210cc70840098012040c08740099eb201cc74880511eb6002405f8259008a19244cf8007135a15bc52f87730616000c77d881d0582082487d8f13139e0edc0474009821e3d640398e9100a23d6c324856f04b201e42408b4908323cf452f830b001220747a38737015643dc25a808908be0792028c05100ee02fe20c8f3c80a3014402280f7020600046e28bb71e9e24242fd4077800e01143b98efb058e187400b8e1f135901ce7ac8259000e02e401980fd00e63d6c0628f47013202fc3ab874b00ee105c04080611e7901de0038079008a3d3c08a80770c9a26b2087c42b1e9d03167ac80731eb602e40228143085601de03c8115000101ce0498f3d0c9203f405c8079008a105c08a89ee808b011470880371eb6031474880771eb219740498f3d02b201ca03bc0451c22031474880371eb610c479b80771df6094c08d4077806e3d6c00380c51d22011470880fd08623cdc2bc8077093e002c27d4077886201dc0228e111e6e09347818f290b56031474880371eb615e40228e1101fa00cc003863f018e33dc27d87bd0f8e1f042a3800f0f461d7c41580c10c060f5c1e3831300ca0dd411e40c5800e0114708801b0c7e043c77d812f1e8e0514062842d1e9e040c0a38f3d167a118424689a905823c4a0a3c145083603120a2c0371eb601147088f59028a056479b4145806e4cba097c10f1df6013c00380371eb60114708801b0c7e02ac0978f590cba09642b783ef01aa3c4c2ee80c5082e123c79e84570616146c410876f1ea9031601b8f5b025e19747ac856f008a384412c863f1e6e00e420f80c51e7904be0878efb0b0e013c218807701ba00dc7ad8f37008a384431f8134821f04bc79b8431000e00dc0228e110c7e3d6432e810f082e3cf2097c0371eb6011413e8e10820b10dc7ac4047820a27ca022c43d0036051479e8045008e00040974145887a006c0238001084501160998efb1e6e10f47ac863f003f01142ba800704aa007a09ec57304b22e046b041358af20a5c01c8cf70bba3c4c160827d1df5044e708843d1eb1011e0a28245027a207439b843d1eb204d479b841d1e7a166c2178f4f012204cc77d84a102263a4487b8461008d05160488996827b10f47ac81351e6e107479e859b085e3d3c09987d91df504d600381331df610f47ac82550266227c77d4047808e3d1a099c5f104ce3ca2097c42f0cb901b60368134808f011c6e24073882e3cda038c223042e2044038807307a904161748b7281cb01dc70940e3975e0bfc50540af8996038c05d80ef017202bc0b182a4815f02bc26887230e361c1407281851c26041410483cd16bd039661e80b901c6027405784d101ee039409980bb042e04bc6a38d2d1a0e29941828267183904be391871b0e0a04bc37886f31ade379c1aa8063270904be0978d291a160ce41aa813c825f085c1ee812e8267039461e80b901c6027426882170e460f7438d88050e0a35bc6858d2d0de204be169839f16cd039607180bb01ca20146b240e5842e30f468e82d301ee375c4ff8c350be2) (ReplayFast.packedGroup 6 0x12645f78be9148602f45ed400986ae0d240028155028e0144384833300ca00240528149096a15dc0a6904b1c96122c823414d86ae0d240028155028e0144384833300ca00240528149096a10642bb814d1c92410c81c8035038d05361a4835700ca0ccc002805102aa051c00486ef0aee0534722848b2081053602883570e12191c32e8bec82930194816902f20521bc4323804917d902962bb80a480134144726904d0ae200d40d58127209212d40049030828f05241a4835700ca05540288005098e40bc0a3843e82930d241ab8065000a014415b804302aa0ccc88f87bd0f8e1f0c3f3876b10660474259904720920564723411d824a1f4c3e7911b0dc6139c4b240a5a3ee1f0c41987c11056001c052400987ee047437880090a2e199427384b0828f15c48148e43219600d4081844308063f3a0a2c1a70ae2383476b80350832071c769414388e20132061c2bf0bb602648c2924f0185050612d90e0826b040c2bf41338902197439f8ab68263393471e866d00f61a643c590f4825f0aa41cf80a3011d010602085fc825b06ac0d38ede82571bbc3368699107220f43d1882b009a0f0c301411b834e3ada08bc2bf0149044e0bf807b0cda00d434c8e691cc2399c41e85db10561552087c1ab0ff5035e33691fe818f37c415f8e4c817f06ac0d38ee0814b1bbc2bb829e810b02142a38160811b069c01d81230cda0e7c8c1815280c7048c01d81a710ba4a0c0a9403980ce41ea019c14d025900a615980ca801315c4046400586aa055400280511c1e00cc79a803900c63d5c0148f4d06ae00242b88d430206071c2218f3b1e02096c5664033800a0d5402880291e9a055470780631eae197412c8d430206131c1aa800519420d5c0048f530e121bc450280cb15ed00a6215848100660d540aa800500a2383c0318f5706923c8c1ab8029052e08241608f1104b20e7c0528f4500b62b841918a14814b3c441cf80090ae219b4234859b083e3cea014c35502aa00140288e0f1e6a018c7ab80a504b600a478040a580a20d54002806302aa383c7ab800704b22afa019c35706aa0024002806300a23d5c2b881551c1e3284747803304b203f40528013083e3cec030815d1f821d2431f873719f6125a052c0070cba04546a18093935a08244cf408d8de201da028c5f102aa0d5c046801b01960144088408d8be20824889406d85820bd2031c43700da00141aa808d08623cd403180ac811b0d54002806d006e10c479a406d86aa00141ab80090afa10dc212826d0b0e09a42dc834903ea01b4046863f0036172401b8e0f1e463cec7a68e8f1096018406e87bd02623c443d18103073e0c3c42d830122122792046c43704da161c13491cd011a02b47078f4d1d1e3c0406e8f11049a0b4c3e5408d84d2161c8e6843707e6109413680f700c6383c7808979049a127a031c58704d2018c528406d84da02e40368115015901b613680090afa02e406387c70ea60fcc7078f3b1e9a03fc0ae8049239a09347804005800a0d5c1aa800906661bbc06b806d010b15dc34c91e707f10016002806d86aa01b41ab800906923a1428980851d050016002842b000a131c06b806d06ae0d5400486ef000e15dc1998699108220f43ae882b011a3d240d6859f05fe0302002c0d706ae0d5400486ef000e0ccc0028f3301263cbc2bb86470149024e1aa80051e6605547058093083e3caa002c35504da382c21285b901ae0d5c00486ef000e0d2419984371e56018478a85771e5e02fc34a80ff0066192c3018827105e20c43d187510eba043c0408005049a44240954085820a0212087c0ff00661d4c3af807f001644f205fc0bf107904161a486b681af01b41ab835500121bbc00385770692151c336866b1d0a3c74302882f0f8a0fe425a8f14810b01b41ab835500121bbc00385770692021406b85470cda18147428f151d4a20ba06bc35500da02141ab80090dde001c2bb83330d32210441e87c5105618142ed8e8b07f23cb205fc82b011b192c301408586ae0d5400486ef000e0ccc042866d011a176c004857717190236199835706aa002400380850cda1bbc2bb8699107a20ac30186490c963d0c2168f3e810b0d5c1aa80090dde001c2bb834906663c642ed8605105a20cc042866b096a3c72042c5770d3101b61ab835500121bbc003834906660234042806d0b2212ec06280bf01ae3c6478e85db0cd60282036c08d06ae0d5400486ef000e15dc1a48333020a03740878f191e2a3c1445f8827105e43ec3e287e31dfe01b44258e06821f1bbc2bb88651e123c1c45f882f0f8a09b44258e04820b0214046835706aa002437780070aee0d241998113020a043c08b8865105e3c543e2877b02aa381a087cf051e12043c7834113809e0d241ab82c1018a1ad459c8551237205ba087c66d0dde15dc60388be816343ec3d180b0820b3c847a18f0f073e0aba06ec26922d102c633686ac810b17e41ab8709011a0d5400486ef000e0d2419980b10b22031405f80d71e0a177421580a117da197459686650b92021206bc6ef0cda144c05085db1e11031616083ef0f66032c8b340bf8c92192c05f85131e3610b479040bf9e1610b478740b18bf21c2400486ef167208241608aef05fa002437785f90e122ce41048aef17da006c4f980b11e2a3c1478c82e7098902c600486ef0c06)))) (q (q (ReplayFast.packedGroup 6 0x1b412c816a80db425480d806d214a016c09d4075800e269c104899d04b2425480d839f00da277c02d90a480cb00ec003800300a20d5c32e8065134e27bc03c80e880cb014432e815506920d5c0fa802916920eb46ec84050275018e01d800302aa0144002835706aa018c263842b017e071408a898a80c705a40318ee502b23b42031c1a7000e03043ab875f0e761f1c418884b212a155429f8a388077000c1ab810301fa018c01d8ed11db610dc0ac8ee48077019407b83ef0006040c1ab803b086e404a01dc065009e03dc031800302060014004812300a20d5c1998437210e45dc036803b2145019607b83ef009e018c00180050012048c0288357066605a40329095203601b401d90a480db311c3ca812e80cb1924001805106ae018c07b83ef0206001400480652012404c20f806d027a117c042406582d2040c032806d083e0564843406d82b241d201dc0ab007501962ee839f0c92096407d8103000e00d41f280610616207404190fb0e6e027c0bc812f0502358416b86ca80c7000c081815506920d5c2c88431085612d420c90b7026a42b41b8909b0ade0964324830b018a0fa42cd82191039010e4cd801b15c500ee06a81a10e4d000e004815500a200141ab80031cfe00ec0218e3d073e01343d487c5223e131c734404380a20554001800506920d5c1aa8063008601d2031c1a1034e028c6ff4043898e00ee028815500060d5c73f800506920d543848e7903561bc403a859100760314031403b80a205541ab8e7f001200141a483331c7a04c41cf8571028639f414b8862800700240aa8051000a0d5c1aa83330076000c33685770dde00cc0218065008237d2032c6ef09761c247068063838a2aaa021c333000a000c004866d0dde00cc01d815500c606840d580a300ca12ec2898e388067010c0194065814602ca031c0030012001410280630dde15dc004815500a200141a483330a2638c406e80870225018e25a803a800700ec002800902460554028835706aa0ccc031806d00ca164425d80c51cf638fc00381ab0de60f6c3da87b721f61da4047800302a501960278e6b008615e403281a1035639ec04d80a31c7e17748fb930f0f7a1f0437190fb105613d44e48e6c8147013c16092c681370a5c15480db015238fa032ce6b0af2048c199872680c738040d380650976018c73540658e1239ec0e2817480c715e4393403b800a0024091815506920d5c199837300ca39dc04d8e010076069c03181531c7e1d8c3b387e70f8631dc1fc84e71cd62ef42638e6d035239ea04dc15506ae310c002800902460ccc03683130f561f1c3f79301013638fc0628591141e39aa04dc12306261e9c3cc87a90ed20aa42ee8b29011e0544090809b035d01b6004815506ae0e741cf80151c7d01960048005066615dc37780410dde15dc1ab815506920dcc00480050666144c34c883910821e8c3f387c5009a447c1ce80651bea37e46f784c718ee04146124065801205540288357002a38c471b8431098e10ac63b8e3b0e1238e432e8e3509ce191c8cf401586ae0052020c03b034e01ea00ac06d018900260aa8051000a0d241ab8333001209a400a804101c210c40328e4300860294019858f0a8e0a5c9874041801210c405e804101460d24812835700ca0054004858704d2001419980c701ba3fbc2ee800701be300c32587b881bf209c8758059239a3f3a063c0070dde00d42bb8eb1034e291c07e80eb018640ac0948fef204e059c81640bd86ae012202cc0610b4609349c74041800a0d241ab8065006a00542bb83fb0f7a1f9c02082310f8220ac3e188330e6e002413483330dde00cc2a3854101464c0c81b81171d66163c14b80df117e016431f90352072089c60b40a3884a0022042c049092d0106294834906ae01940028035002a15dc1fd87c31066002419980850dde292c0d5869b0d5e01041a48009086e410c259904080831bbc01986690aee0fec3e188330b7201043218cbc810b001401a8015001216e41a4835700ca0ccc2bb814f07f61f1c3b5911b0dde4da434d401580120d241ab806502aa01440028355066639342189031002a013c08d80850e1241340e280538de22aaa00ac05106920ccc002835700ca00242dc81551c9a00d42189031084a40ec030826900a641342be83fb0f8e1ef439b83e30b0e02140d0811b01ba3fcc0f880a3002a049405e40a3812a028c06a903f00364d6c2eb4085806a15f41fd87c70ed6446c05e40538afa0fec3de87370de206ac093869b0066053c2a0866719621032004c34906ae055402880050666002402990511c9a131c81880650ae21dec3de87e70f8e1dac3e18833010a02f62599048810b00d408e40538012131c1a4835700ca1bbc0aa80050666014c6a3902f002602f475a82bf010902f681780650dde0fbc05e8ff080a70d241ab806502aa0144002833300a6390c60e80a50026390c03286ef07de38b405ec2a9032d029637780c7010a37c2029c34906ae01940048155000a0ccc02980bb0026192405284b32055029605286ef0cd6291c0508eb10bba0fbc7f740a585520afc7f783ef1d61014e002803506920d5c03286ef0aee0ccc052400980a60022052c07707f615045ce405380a20d5c384834900ca0d54052904d0dde014a052c34906ae0194028870906aa1bc4029c48100a6) (q (ReplayFast.packedGroup 6 0x61c01191cd01f225fa011c023158100ee21290728073401c1cf8143052e0a9c2c781008067068409f804f22d2163c06a9007052e02ac01c401580520014001803500120ccc2be939080230024014866d000a0ccc3778041006600240028029008620e43d1804d0742081c39b801304d2161c00a863f0022000c01a812303e600ec21284370bae47342ca80530c963b1c4b5906d1fba030c20583e506d6039c3654053a2d2192c7ff403b808620e41998005001200a400982690b0e005431f8011000615dc01a80530cda07cc22783e9084a00ea021c333001200a42bb86ef13cd00ee1f283e700763fea008c57705520e7c2ee804d0f4e1e6404780110bae165424440418862004a01dd07120d6059c837401580521bbc2bb8009000a000c01a8333025601ea009c009005219b40028003006a0ccc02080130aee1bbc01d8053002a00cc021807b0d32068441c80a30f461f9c801804d0786192405085d91ffa4574055875909ce445480040438dde15dc33682a9073e177402680b10f4e209c41c87990bfe1a5404785bb0022122200ac0430029014e3778577035601ea021c02900261bbc004866d000a0ccc0194015807600a40098041001200141998015009a1e9c41587990dde15dc00381430342028c80285dd0bfe0bac140401580760104004839d073e0054802403b8052004c3778577008200243368005000600d41ab83330b220314289807b035600ec263901680771bbc2bb869910761cec26384190c92015c8054013808200a40028003006a0024028835700261644062803b073e40642b884b50086049c80a403b802600240148005000600d40918051066601343d4876902a606ac01d4043898e10ac20c90b1038e4272009c02900120014009804317060132021c009005219b4002833300660f1c1024013800a00a4004804100a601343d187a90ed2014484980bb06ae05a40278003006a048c0aa83330086054c04a81a100260352029c00900a20e741cf8015200d010e6c6866d006a048c3b1883902a6054409083bf0d324bec0d08179009a1b9c1ec86bd01461e9c803879904fe0a1431782d480830024014866d000a000c01a812303e601441ab8333008605a40208053034e018c849808d02a6401c3b1873700be41cc1f280610b363584629881308be111c303907a80bf00140d38003006a0ccc004812302a61d943a5802901ae0da40288065028242147ef80ff00be05ca032c005034e00a400180350012048c0f980510666023406b8153200e0da43b38475028241ec7ef83e70132017c39e406380a6069c091872680a719b401a81231a323b3a020c0290dde01441ab804302d20024002833300a60104377866d00663b32029c0290dde01441ab804302d2002433680050666014c03180330a263ab2031c6ef0081014e021805106ae05a401486ef00a60ccc00280410011014e014805106ae010c0b48009000a000c1aa83330dde19b401a812303e601ec037869900ee1d1c0bc8839107a317c3d1882b040e01341d183c300a63b240b38ec507ce176c6018813089e16642ce926280a71f9c33681f307d21f3c98084e7177a3b142ed8c031026113c2ce846c808700a40028003006a00240aa83550666010c2bb86ef00f606ac263842b028a043a021c029000a01441ab8355098e1c2409681c500a600140148003006a014401dc4c7083210ac85e90b1213a15c40e34029800a000c01a8009024601441ab8333005200ec77381a70086018c03284c7096a1c2486090bb02a613ac3b184e70b79019677381a700c9018e021800506ae0144014803b1dce069c031901d054e0b3c05a4063800601441ab8029084a42840308431000a00ec77381a7006a002409181f30692018c14b80fd0d6e425c1f18ee7214e02646164063805201441ab8043000a00ec77381a7000e02d2021c02900a20d5c01d8355038a131c84b80051dce069c021403b80520014004812300a20d5c199803b0856018c21b8065a12e05a43934063805201441ab803b0856425c0018009000a0ccc0d081ab0146430480e839f024612cc85d867706261ea43e2877b086e430a01dc04f06ae01440148de702aa0d2401d81a1014601241d681cd03ae076408c816c8093068409d403b80a20d5c014803b098e425c00280438012048c19983f6807700ec028835700520014004812306920d5419990c103560fdc5819097018a12d480e839f089500ee02883570052379c0028009024605541a483330156021c80e839f008643040d583f7212e10c4044805b0075010e0288357005242e4001810300120d24043901d073e02ac3ce83af007609a42128043133609347f680712425010e00d822715d6372422c403b80a20d5c01490b90006040c6f390c30cba1cfc12c89e30196010a014c155069200a413485870076006c2eb8437239a26bc40b403b86ae0554001803b005209a403184310091018e2c38437239a267403c8386805300ec001815500a200141ab835500c6131c21587090cba01b45a480290c32019485f90b703561bcc099406d80da01e485b406d800e0964324809280cb00d412c864914be285c578822115e9018e031800706ae019461e83ef0582032c00d883480cb00ec001800906920d5c03a80f500ca018c1ab83490012000c01d80750212006c0aa82092646) (ReplayFast.packedGroup 5 0x4401180910022009c7098005042e093c2ce80011ad6342c62c864901e5009e0088023000a16e46894023800a16e410b822304ee0e2408881848023001405d81550222004460d8159015a3492008c21705a6000c00383dd00224a2c57c401182be0b3a004c02f1a1500161ee872d0e3600140088d21001248dc32d80b6801300140088d21002631bc1ee933b1b6a001c00480ef19a20c1c024803c801302ec00280111a42004c63783dd267636d400393571bbe0024371804900d500261ee800901de01ca004c0bb000a004469093571bbe00241ee933b1b6a004c6378007034201ac066835b004d0026002801107ba348499d8db5002631bc04c80070176085c396871b001232740d381a30eba1e1c2838cd126ae377c32d806b05ca1b8c1228072802300440118013817202bc39c4011802200a400982c8805302e405780130449004607a91128013047c068811f01720fbc1124005842e001c1698aff006600a400883dd001200146ef4009801235ac1ee8005858e0012019c02904f6085c112800701720b2453b402984f602bc0148007059229dc10b4029842e0b4c60983dd0052351c1cf8b60805302bc011c0450116038a008c5f904f600440578007059e02ec10b83dd05a62bf4011809d073e3152011c3dd042e0b4c57e8579007e008c1de80ea802317e413d81d303b600441658225000e02e40de80b50047085c1ee82d307762bf2008c5f904f6085c1ee80110012000c64e82d3004602e404e80291a8d00462fc827b042e0044169802301720274017c21705a60f746458d2d00530cdc1cf8b4e802335a410b82d3000e0044048862b15fe08245644011802208241c24023800e0f740e981db059e06f457e83bb0169004e0048d0a8023039431b400984d20f7c0018392800b047c09d4003802610c40148003000a0024011802f078e01343d287db002a0044009858704d201441aa813f006645a400d8425200e473483980591fbd00be00a8011002601440178041007500be0178437002500be00180610052008c37380150022004c002803500120554028803902f210c4842810300863f7c07c856506da168c04087490e6e43ac3d193a9045e01341d0802e8087001400180350012048c19991fd002616ac1348029001200141038369047900e60148005000600d400481230666052c3b187650f461d2c026807f073e0044009800300a203f4081901101ba3b62011c0410046014400a8011017a001c009826900520024002834906aa068409f91690b1e401c033907b00b62742011c051002a004405e80130b0e09a40148005000600240aa83330072037476780fd05c6))) (q (ReplayFast.packedGroup 4 0x2c30980088017006c889801d0be20094973800700130f340234007800a184c39880ed0cb5000e1b2800306c100160048005042e088c2f880070c6900262f88005086200140048209260e085c111843304ed0026002859100aa085c11181e303a6463c3b080030012024408c842d04ed0026002821704461cb438d8e1301b2489c2178276800f10c4002c00b017202bc112800500064c1a002c0050b72085c1118007001218dc7098d1304ed0026003800b017202bc112809d002600142dc872d0e360b1c32d818504120022003c00b017202bc112809d0026001c0258008800f006c0058013000e00142dc8217044618dc13b8d0b021a0b4c6af864d160d002e005800f0122008a007c011002a4d5c0074015804e002e1ef800b0729003e00285b90e5a1c6c32d80e2801700540aa83330052038c1ee8011267609ec00380050176085c07b8017005e19240058c4b012e3192005c0050c920f7499d8217049e001c05d857307c600fc1e08cc10a0e01f4556877f0016003c2ec81ee805f31cc66a86871b71005600285b90176085c1118111260e005401488a8802300440178d0a802300440028217049e0b4c017802318b232d421382a300d2355a017c0110052055c0228e12805300142dc872d0e36029a013c0050b72085c11180f08023) (q (ReplayFast.packedGroup 3 0x2da41af813904dd001606881e90a3e00c494c8006800700140078009001600046f080e3016e17c410486a700320324001800d04f209bc2dc82232211000e002801d00ba041c08585c7026e000a007c00102f50026004800110ce2fb2005c00114810026371800101c602dc2f883cd08ce007c00482eb0bc900261e98a7e800f00840e140018036444c43d86ab0016000400d91130be20024016820906c6007401292e70cba001c2868481008e0f4c01583bd2202034c405819d03ce2eaa005c01b222617c443d86ab001200b41048363006e2d0432e82f90a1a120402383d3033a00ac92d8b5b05d2274a004c01b2226) (ReplayFast.packedGroup 1 0x2002407180b70be2001412483cb08ce08243538003003a006477b838f019e03240ad805d23da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37130 : (runProg 6 (evenMask 217) (s37130,get4 s37130 0) p37130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h32 h38 h87 h88 h94 h96 h100 h102 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u32 (R u30 (R u24 Z1617 24) 30) 32)
  have u16 := (R u32 (R u30 (R u24 Z1620 24) 30) 32)
  have u64 := (R u32 (R u30 (R u24 Z1621 24) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,Z7447,(R u1 Z3 1)⟩,⟨Z886,(R (R Z4899 u112 112) u124 124),Z886,Z886⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5867,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2776 u38 38),Z6730,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4014 u38 38) u102 102),Z7750,(R Z164 u36 36)⟩,⟨Z1045,(R Z5099 u87 87),Z1045,Z1045⟩,⟨Z2030,Z6108,Z2030,Z2030⟩,⟨(R u113 Z2953 113),Z6884,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4312,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),(R Z5319 u87 87),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2343,Z6288,Z2343,Z2343⟩,⟨Z3224,Z7066,Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4752,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1382,(R (R Z5508 u87 87) u124 124),Z1382,Z1382⟩,⟨(R u49 Z2551 49),Z6548,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,Z7220,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3795,(R Z7576 u28 28),(R u65 Z24 65)⟩,⟨Z915,(R Z4951 u76 76),Z915,Z915⟩,⟨(R u100 Z1850 100),(R Z5982 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2805 u102 102),Z6762,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4068 u76 76),Z7796,(R u1 Z212 1)⟩,⟨(R u30 Z1081 30),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2104 u42 42),Z6162,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3001 106),Z6913,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4404,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1273,(R Z5357 u107 107),Z1273,Z1273⟩,⟨(R (R Z2398 u102 102) u112 112),Z6338,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),Z7104,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,Z4783,Z671,Z671⟩,⟨(R u30 Z1453 30),(R Z5574 u107 107),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u49 Z2608 49),Z6590,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3547,Z7255,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,Z7612,(R u1 Z43 1)⟩,⟨Z967,(R (R (R Z5026 u38 38) u76 76) u102 102),Z967,Z967⟩,⟨Z1871,Z6026,Z1871,Z1871⟩,⟨Z2860,(R Z6806 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R Z271 u38 38),Z4144,Z7851,(R Z271 u38 38)⟩,⟨Z1108,Z5205,Z1108,Z1108⟩,⟨(R u106 Z2170 106),Z6202,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6978 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4609 u38 38) u102 102),Z455,Z455⟩,⟨(R u30 Z1305 30),Z5411,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u49 Z2515 49),Z6428,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u94 94),(R Z4812 u87 87),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1507 30),(R (R Z5679 u38 38) u102 102),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2665,Z6630,Z2665,Z2665⟩,⟨Z3635,Z7290,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7658 u28 28),(R u1 Z92 1)⟩,⟨Z1004,Z5072,Z1004,Z1004⟩,⟨Z1978,Z6064,Z1978,Z1978⟩,⟨(R Z2910 u88 88),Z6840,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4208,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R Z5254 u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2210 u44 44),Z6242,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3175,Z7033,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z504 106),(R Z4712 u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1337 u94 94),(R (R (R Z5445 u38 38) u87 87) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6470 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7184,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),(R Z4843 u107 107),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2717 49),Z6704,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3686,Z7363,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3760,Z7452,(R u1 Z7 1)⟩,⟨Z901,(R (R Z4906 u76 76) u87 87),Z901,Z901⟩,⟨(R Z1786 u36 36),Z5915,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,(R Z6736 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u100 Z177 100),Z4032,Z7755,(R u100 Z177 100)⟩,⟨Z1058,(R Z5109 u107 107),Z1058,Z1058⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨Z2961,Z6891,Z2961,Z2961⟩⟩,⟨⟨Z383,(R (R (R Z4336 u38 38) u87 87) u102 102),Z383,Z383⟩,⟨Z1247,(R (R Z5325 u87 87) u124 124),Z1247,Z1247⟩,⟨Z2348,Z6300,Z2348,Z2348⟩,⟨(R Z3228 u94 94),Z7074,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),Z4756,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1390,(R Z5528 u112 112),Z1390,Z1390⟩,⟨(R u113 Z2572 113),Z6560,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,Z7226,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3811,Z7590,(R u65 Z28 65)⟩,⟨Z935,(R (R Z4963 u76 76) u87 87),Z935,Z935⟩,⟨(R u100 Z1854 100),Z5994,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2814 63),Z6775,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4120 u76 76),Z7819,(R u65 Z226 65)⟩,⟨(R u30 Z1085 30),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u106 Z2115 106),Z6170,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3011 106),Z6917,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4452,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1282,(R Z5361 u124 124),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6346,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7117 u28 28),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,Z4791,Z689,Z689⟩,⟨Z1491,Z5585,Z1491,Z1491⟩,⟨(R u113 Z2623 113),Z6598,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3560,Z7264,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7621,(R u65 Z63 65)⟩,⟨Z973,(R Z5050 u76 76),Z973,Z973⟩,⟨Z1891,Z6032,Z1891,Z1891⟩,⟨(R u24 Z2872 24),Z6814,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z276,(R Z4168 u107 107),Z276,Z276⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5213 u38 38) u87 87) u102 102),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6210,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3128 63),Z6995,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z471,(R (R Z4620 u38 38) u102 102),Z471,Z471⟩,⟨Z1316,Z5416,Z1316,Z1316⟩,⟨(R u49 Z2520 49),Z6440,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3351,Z7154,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),Z4818,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R (R Z5790 u38 38) u102 102) u107 107),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u100 Z2679 100),Z6644,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3642,Z7304,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3938 u38 38) u102 102),(R Z7682 u28 28),(R u1 Z104 1)⟩,⟨Z1011,Z5076,Z1011,Z1011⟩,⟨Z1989,Z6078,Z1989,Z1989⟩,⟨(R u49 Z2917 49),Z6846,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4254 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5280 u38 38) u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2300,Z6254,Z2300,Z2300⟩,⟨Z3185,Z7038,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z518 15),(R Z4732 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,(R (R (R Z5473 u38 38) u87 87) u102 102),Z1341,Z1341⟩,⟨(R u113 Z2538 113),(R Z6482 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z7192,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4868 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z6712,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3701,Z7382,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,Z7472,(R u1 Z14 1)⟩,⟨Z905,(R Z4920 u76 76),Z905,Z905⟩,⟨(R u100 Z1798 100),Z5960,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2792,Z6747,Z2792,Z2792⟩⟩,⟨⟨(R u100 Z186 100),Z4039,Z7765,(R u100 Z186 100)⟩,⟨(R Z1072 u87 87),(R (R Z5118 u38 38) u102 102),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u100 Z2063 100),Z6132,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2978,Z6900,Z2978,Z2978⟩⟩,⟨⟨(R Z400 u88 88),(R Z4358 u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1259,(R (R Z5331 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2364,Z6312,Z2364,Z2364⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),Z7080,(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R u79 Z647 79),Z4765,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R (R Z5553 u38 38) u102 102) u107 107),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u113 Z2577 113),Z6566,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3505,(R Z7231 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,Z7595,(R u65 Z34 65)⟩,⟨Z941,(R Z4976 u76 76),Z941,Z941⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6006,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2826 63),Z6783,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4126,Z7828,(R u65 Z237 65)⟩,⟨(R u24 Z1089 24),(R (R Z5179 u107 107) u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2135 u107 107),Z6182,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3025 63),Z6961,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4504,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5385 u38 38) u102 102),Z1287,Z1287⟩,⟨(R (R Z2476 u16 16) u44 44),Z6410,(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,⟨(R u127 Z3292 127),Z7133,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,(R Z4799 u87 87),Z702,Z702⟩,⟨(R Z1496 u94 94),(R (R Z5620 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2634 113),Z6608,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,Z7272,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7630,(R u65 Z68 65)⟩,⟨Z980,Z5057,Z980,Z980⟩,⟨(R Z1896 u38 38),Z6040,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2886,(R Z6819 u28 28),Z2886,Z2886⟩⟩,⟨⟨Z287,Z4180,Z287,Z287⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5221 u87 87),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6222,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3152 127),Z7000,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4646,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1323,(R (R (R Z5422 u38 38) u87 87) u102 102),Z1323,Z1323⟩,⟨(R u113 Z2526 113),Z6448,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),Z4825,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2686,Z6668,Z2686,Z2686⟩,⟨Z3651,Z7331,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,Z7737,(R u65 Z126 65)⟩,⟨(R Z1018 u88 88),(R Z5084 u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2002,Z6092,Z2002,Z2002⟩,⟨(R u49 Z2927 49),Z6866,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4266,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1194 24),(R Z5300 u107 107),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2304,Z6268,Z2304,Z2304⟩,⟨(R u30 Z3196 30),Z7044,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4737 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R (R Z5479 u38 38) u87 87) u102 102) u124 124),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2543 49),(R Z6492 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7196,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5824 u107 107) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6718,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,Z7420,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,Z7486,(R u65 Z20 65)⟩,⟨Z911,(R (R Z4937 u76 76) u87 87),Z911,Z911⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5968,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2801,(R Z6752 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z201 1),Z4048,Z7778,(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),Z5135,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R Z2990 u42 42),Z6907,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z404 u88 88),Z4374,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1265,Z5340,Z1265,Z1265⟩,⟨(R u106 Z2380 106),Z6326,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),Z7099,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4769 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z5557 u38 38) u102 102) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2596 49),Z6578,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,(R Z7237 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,Z7601,(R u1 Z39 1)⟩,⟨Z963,(R (R (R Z5021 u38 38) u76 76) u102 102),Z963,Z963⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6018,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2846 127),Z6789,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4136,Z7832,Z247⟩,⟨(R u30 Z1093 30),(R Z5193 u87 87),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6194,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3062 127),Z6970,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1295 30),(R (R Z5389 u38 38) u102 102),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u49 Z2510 49),Z6418,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,Z7141,Z3319,Z3319⟩⟩,⟨⟨Z712,(R (R Z4807 u87 87) u107 107),Z712,Z712⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R (R Z5674 u38 38) u102 102) u107 107),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3613,Z7277,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z7648 u28 28),Z88⟩,⟨(R u24 Z989 24),(R (R Z5064 u38 38) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1920 u102 102),(R Z6054 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2906,(R Z6825 u28 28),Z2906,Z2906⟩⟩,⟨⟨(R Z297 u102 102),Z4188,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1135 24),Z5244,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2182 106),Z6230,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3163 127),Z7020,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4696 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1330,(R Z5431 u87 87),Z1330,Z1330⟩,⟨(R u113 Z2530 113),(R Z6460 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7171,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),Z4835,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u30 Z1520 30),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2700,Z6692,Z2700,Z2700⟩,⟨Z3666,(R Z7340 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z3998,Z7744,Z141⟩,⟨(R Z1022 u88 88),(R Z5088 u87 87),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2025,Z6100,Z2025,Z2025⟩,⟨(R u113 Z2940 113),Z6879,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z4296,Z354,Z354⟩,⟨(R u24 Z1198 24),(R Z5313 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2326,Z6280,Z2326,Z2326⟩,⟨Z3211,Z7051,Z3211,Z3211⟩⟩,⟨⟨Z567,(R Z4748 u76 76),Z567,Z567⟩,⟨Z1371,(R (R Z5503 u87 87) u112 112),Z1371,Z1371⟩,⟨(R u49 Z2547 49),Z6540,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7201,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4891 u107 107),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5853 u107 107) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,Z6725,Z2753,Z2753⟩,⟨Z3733,(R Z7432 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7449,(R u1 Z4 1)⟩,⟨Z887,(R Z4901 u124 124),Z887,Z887⟩,⟨Z1765,(R Z5870 u112 112),Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z6731,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4016 u38 38) u102 102),Z7751,(R Z165 u36 36)⟩,⟨Z1046,(R Z5101 u87 87),Z1046,Z1046⟩,⟨Z2038,Z6110,Z2038,Z2038⟩,⟨(R u113 Z2955 113),Z6886,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4316 u87 87),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1235,(R (R Z5321 u87 87) u107 107),Z1235,Z1235⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨(R Z3225 u94 94),Z7067,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z618,(R Z4753 u87 87),Z618,Z618⟩,⟨Z1383,Z5520,Z1383,Z1383⟩,⟨(R u113 Z2568 113),Z6554,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,Z7223,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7577 u28 28),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4952 u76 76) u87 87),Z917,Z917⟩,⟨(R u100 Z1851 100),(R Z5984 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2806,Z6763,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4086 u38 38) u76 76) u102 102),Z7802,(R u1 Z213 1)⟩,⟨Z1082,(R (R Z5160 u38 38) u102 102),Z1082,Z1082⟩,⟨(R Z2105 u42 42),Z6164,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3008 106),Z6914,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4408 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,Z5358,Z1274,Z1274⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z7105,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4784 u87 87),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1454 30),Z5578,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u49 Z2610 49),Z6592,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7256,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,Z7614,(R u1 Z44 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1885,Z6027,Z1885,Z1885⟩,⟨Z2862,Z6808,Z2862,Z2862⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4156 u38 38) u102 102),Z7852,(R Z272 u38 38)⟩,⟨Z1109,Z5207,Z1109,Z1109⟩,⟨(R u106 Z2171 106),Z6204,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z6981 u28 28),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4610 u38 38) u102 102),Z459,Z459⟩,⟨(R u30 Z1306 30),(R Z5412 u112 112),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u49 Z2516 49),Z6434,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩,⟨⟨(R Z721 u94 94),Z4813,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1508 30),Z5701,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2668 u36 36),Z6632,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3637,Z7291,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3894,(R Z7665 u28 28),(R u1 Z100 1)⟩,⟨Z1005,(R Z5073 u87 87),Z1005,Z1005⟩,⟨Z1980,Z6068,Z1980,Z1980⟩,⟨(R Z2911 u88 88),Z6841,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4218 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),Z5255,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2212 u44 44),Z6244,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,Z7034,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z505 106),(R Z4720 u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1338,(R (R Z5450 u87 87) u112 112),Z1338,Z1338⟩,⟨(R u113 Z2535 113),(R Z6472 u28 28),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7185,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),Z4846,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5810 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6706,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,Z7368,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,Z7457,(R u1 Z8 1)⟩,⟨Z902,(R (R (R Z4912 u38 38) u76 76) u102 102),Z902,Z902⟩,⟨(R Z1788 u36 36),Z5954,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2783,Z6738,Z2783,Z2783⟩⟩,⟨⟨Z179,(R Z4036 u112 112),Z7756,Z179⟩,⟨Z1059,(R Z5111 u112 112),Z1059,Z1059⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6122 u28 28),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2965,Z6893,Z2965,Z2965⟩⟩,⟨⟨Z390,(R (R Z4348 u87 87) u107 107),Z390,Z390⟩,⟨Z1251,(R Z5326 u87 87),Z1251,Z1251⟩,⟨Z2351,(R Z6302 u28 28),Z2351,Z2351⟩,⟨(R Z3229 u94 94),Z7075,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4759 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1392,Z5529,Z1392,Z1392⟩,⟨(R u113 Z2573 113),Z6562,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R Z7228 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z7591,(R u65 Z29 65)⟩,⟨Z938,(R (R (R Z4964 u76 76) u87 87) u124 124),Z938,Z938⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5996,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u63 Z2815 63),Z6776,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4121,Z7820,(R u65 Z227 65)⟩,⟨Z1086,(R (R Z5164 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u106 Z2116 106),Z6172,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3013 u124 124),Z6930,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4466,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1283,Z5362,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6348,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7128,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4795 u112 112),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1493,(R (R Z5589 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2624 113),Z6600,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3561,Z7265,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7627,(R u65 Z64 65)⟩,⟨Z974,(R (R (R Z5052 u76 76) u112 112) u124 124),Z974,Z974⟩,⟨(R Z1892 u38 38),Z6034,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2875 24),Z6815,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z281,Z4170,Z281,Z281⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5214 u87 87),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6212,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3138 63),Z6997,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z480,(R Z4628 u107 107),Z480,Z480⟩,⟨Z1317,(R Z5417 u124 124),Z1317,Z1317⟩,⟨(R u49 Z2522 49),Z6442,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,Z7155,Z3352,Z3352⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R Z4820 u107 107),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R (R Z5791 u38 38) u102 102),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2680,Z6652,Z2680,Z2680⟩,⟨Z3644,Z7305,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,Z7733,(R u65 Z116 65)⟩,⟨Z1012,(R (R Z5079 u38 38) u102 102),Z1012,Z1012⟩,⟨Z1990,Z6080,Z1990,Z1990⟩,⟨(R u49 Z2920 49),Z6847,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4256 u87 87),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2301,Z6256,Z2301,Z2301⟩,⟨(R u30 Z3186 30),Z7040,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4733 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1355,(R (R (R (R Z5475 u38 38) u87 87) u102 102) u107 107),Z1355,Z1355⟩,⟨(R u113 Z2540 113),(R Z6486 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z7193,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4871 u38 38) u102 102),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6713,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,Z7395,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3765,Z7473,(R u1 Z15 1)⟩,⟨Z906,(R (R Z4922 u76 76) u87 87),Z906,Z906⟩,⟨(R u100 Z1801 100),Z5962,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2794,Z6748,Z2794,Z2794⟩⟩,⟨⟨(R Z188 u76 76),Z4040,Z7766,(R Z188 u76 76)⟩,⟨Z1074,(R Z5123 u112 112),Z1074,Z1074⟩,⟨Z2066,Z6136,Z2066,Z2066⟩,⟨(R Z2986 u42 42),Z6901,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z401,(R Z4360 u87 87),Z401,Z401⟩,⟨Z1260,(R Z5336 u112 112),Z1260,Z1260⟩,⟨(R (R Z2369 u38 38) u42 42),Z6314,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4766 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5554 u38 38) u102 102),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2593,Z6568,Z2593,Z2593⟩,⟨Z3506,(R Z7234 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7596,(R u1 Z36 1)⟩,⟨Z951,(R (R (R Z4982 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6008,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2834 127),Z6785,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4128,Z7829,(R u65 Z238 65)⟩,⟨(R u30 (R u24 Z1090 24) 30),(R Z5187 u112 112),(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6184,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3035 63),Z6962,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4510,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1288,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6412,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7134,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z704,(R Z4800 u87 87),Z704,Z704⟩,⟨(R Z1497 u94 94),(R (R (R Z5621 u38 38) u102 102) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2635 113),Z6616,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,Z7274,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7631,(R u65 Z69 65)⟩,⟨(R u24 Z982 24),(R Z5058 u87 87),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1912,Z6042,Z1912,Z1912⟩,⟨Z2888,(R Z6821 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z290,(R Z4182 u124 124),Z290,Z290⟩,⟨(R u24 Z1130 24),Z5222,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2179 106),Z6224,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3153 127),Z7005,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4676 u107 107),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1324,(R (R Z5427 u87 87) u112 112),Z1324,Z1324⟩,⟨(R u113 Z2527 113),(R Z6454 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z7168,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4829 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R (R Z5795 u38 38) u102 102),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u100 Z2689 100),Z6670,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3661,(R Z7333 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,Z7739,(R u65 Z128 65)⟩,⟨(R Z1019 u88 88),Z5085,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2003,Z6094,Z2003,Z2003⟩,⟨(R u49 Z2929 49),Z6867,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4268,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1195 24),(R Z5307 u112 112),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2313,Z6270,Z2313,Z2313⟩,⟨(R u30 Z3197 30),Z7046,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4738 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5480 u38 38) u87 87) u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2544 49),Z6534,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,Z7198,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4875 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5828 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6719 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,Z7421,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,Z7487,(R u65 Z21 65)⟩,⟨Z912,(R Z4940 u76 76),Z912,Z912⟩,⟨(R u100 Z1847 100),Z5970,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2802 u102 102),Z6757,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4050 u76 76),Z7781,(R u1 Z206 1)⟩,⟨(R u30 (R u24 Z1078 24) 30),(R Z5136 u124 124),(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨Z2095,Z6156,Z2095,Z2095⟩,⟨(R Z2991 u42 42),Z6908,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4388 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1267,(R (R Z5343 u38 38) u102 102),Z1267,Z1267⟩,⟨(R u106 Z2381 106),Z6328,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),Z7100,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4772,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z5558 u38 38) u102 102),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2597 49),Z6580,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z7250,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,Z7603,(R u1 Z40 1)⟩,⟨(R Z964 u87 87),(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u100 Z1863 100),Z6020,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2849 127),Z6790,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z268,Z4138,Z7842,Z268⟩,⟨(R u30 Z1094 30),Z5194,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u106 Z2167 106),Z6196,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6972 u28 28),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4604 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,Z5394,Z1296,Z1296⟩,⟨(R u49 Z2511 49),Z6420,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩,⟨⟨Z715,(R (R Z4809 u87 87) u112 112),Z715,Z715⟩,⟨(R u32 (R u30 Z1503 30) 32),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2652,Z6624,Z2652,Z2652⟩,⟨Z3620,Z7279,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R Z7650 u28 28),(R u1 Z89 1)⟩,⟨Z998,Z5065,Z998,Z998⟩,⟨(R Z1922 u102 102),(R Z6056 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2907 u88 88),(R Z6826 u28 28),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z298 u102 102),Z4190,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1139 24),Z5246,(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨(R u106 Z2187 106),Z6232,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3164 127),Z7021,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4704 u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1334,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1334,Z1334⟩,⟨(R u113 Z2531 113),(R Z6462 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,Z7172,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),(R Z4836 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u30 Z1525 30),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3668,(R Z7341 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z146,Z4000,Z7746,Z146⟩,⟨Z1023,(R Z5089 u87 87),Z1023,Z1023⟩,⟨Z2027,Z6102,Z2027,Z2027⟩,⟨(R u113 Z2943 113),Z6880,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4298 u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5314 u87 87),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2329,Z6282,Z2329,Z2329⟩,⟨Z3214,Z7052,Z3214,Z3214⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4749 u76 76) u124 124),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1375,(R (R Z5505 u87 87) u112 112),Z1375,Z1375⟩,⟨(R u49 Z2548 49),Z6542,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z7215 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4893 u107 107),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5863 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2768,Z6727,Z2768,Z2768⟩,⟨Z3739,Z7444,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,Z7450,(R u1 Z5 1)⟩,⟨Z888,Z4902,Z888,Z888⟩,⟨Z1783,Z5879,Z1783,Z1783⟩,⟨(R Z2778 u38 38),Z6733,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z173,Z4017,Z7752,Z173⟩,⟨Z1048,Z5103,Z1048,Z1048⟩,⟨Z2039,Z6112,Z2039,Z2039⟩,⟨(R u113 Z2956 113),Z6888,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4320 u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1239,(R (R Z5323 u87 87) u112 112),Z1239,Z1239⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨(R Z3226 u94 94),Z7069,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4754,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1388,(R (R Z5523 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u113 Z2569 113),Z6556,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,Z7224,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,Z7588,(R u65 Z26 65)⟩,⟨Z922,(R (R (R (R Z4957 u38 38) u76 76) u87 87) u102 102),Z922,Z922⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5990,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2808 63),Z6764,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7816,(R u65 Z221 65)⟩,⟨Z1083,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1083,Z1083⟩,⟨(R Z2107 u42 42),Z6166,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3009,Z6915,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z415 1),Z4418,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R Z5359 u112 112),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6342,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z678,Z4787,Z678,Z678⟩,⟨(R u30 Z1456 30),(R Z5581 u112 112),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2621 113),Z6594,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3555,Z7261,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7617,(R u1 Z45 1)⟩,⟨Z970,(R (R Z5047 u76 76) u112 112),Z970,Z970⟩,⟨Z1886,Z6028,Z1886,Z1886⟩,⟨(R u24 Z2866 24),Z6811,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z273 u38 38),Z4158,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1112,(R Z5209 u87 87),Z1112,Z1112⟩,⟨(R u106 Z2172 106),Z6206,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3124,Z6993,Z3124,Z3124⟩⟩,⟨⟨Z460,(R (R (R Z4616 u38 38) u102 102) u124 124),Z460,Z460⟩,⟨(R u30 Z1307 30),(R Z5414 u112 112),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u49 Z2517 49),Z6436,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,Z7150,Z3327,Z3327⟩⟩,⟨⟨(R Z722 u94 94),Z4814,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1509 30),(R Z5704 u112 112),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2670 u36 36),Z6638,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3639,Z7292,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3902,(R Z7671 u28 28),(R u1 Z101 1)⟩,⟨Z1006,Z5074,Z1006,Z1006⟩,⟨Z1983,Z6070,Z1983,Z1983⟩,⟨Z2912,Z6844,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z4244,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5257,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R Z2214 u44 44),(R Z6246 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3183,Z7035,Z3183,Z3183⟩⟩,⟨⟨(R Z506 u76 76),(R Z4724 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5451 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2536 113),(R Z6478 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,Z7186,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z755 79),(R Z4847 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z6708,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3690,Z7380,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,Z7465,(R u1 Z9 1)⟩,⟨Z903,(R Z4916 u76 76),Z903,Z903⟩,⟨(R Z1789 u36 36),Z5956,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2788,Z6744,Z2788,Z2788⟩⟩,⟨⟨(R u100 Z180 100),Z4037,Z7758,(R u100 Z180 100)⟩,⟨(R Z1070 u87 87),Z5112,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6124 u28 28),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2966,Z6894,Z2966,Z2966⟩⟩,⟨⟨Z392,(R Z4352 u87 87),Z392,Z392⟩,⟨Z1254,Z5327,Z1254,Z1254⟩,⟨Z2352,(R Z6304 u28 28),Z2352,Z2352⟩,⟨(R u63 Z3237 63),Z7078,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4760,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1393,Z5531,Z1393,Z1393⟩,⟨(R u113 Z2574 113),Z6563,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3500,(R Z7229 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3814,Z7593,(R u65 Z30 65)⟩,⟨Z939,(R (R Z4965 u76 76) u87 87),Z939,Z939⟩,⟨(R u100 Z1856 100),Z5998,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2820 63),Z6780,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4122,Z7822,(R u65 Z232 65)⟩,⟨(R u30 (R u24 Z1087 24) 30),(R Z5166 u107 107),(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,⟨(R u106 Z2119 106),Z6174,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3019 63),Z6936,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4492 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1285,(R (R Z5382 u38 38) u102 102),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6402 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z7129,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u30 Z691 30),Z4796,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1494 u94 94),(R (R Z5617 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2632 113),Z6602,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,Z7268,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7628,(R u65 Z66 65)⟩,⟨(R u24 Z976 24),(R (R Z5053 u76 76) u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1893 u38 38),Z6036,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2878 24),Z6816,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z284,Z4172,Z284,Z284⟩,⟨(R Z1125 u88 88),(R (R Z5218 u87 87) u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6218,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3140 63),Z6998,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4632,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1318,(R Z5418 u87 87),Z1318,Z1318⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z7156,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R Z4822 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u100 Z2683 100),Z6660,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3647,Z7306,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u76 76),Z7734,(R u65 Z117 65)⟩,⟨Z1016,(R Z5082 u107 107),Z1016,Z1016⟩,⟨Z1996,Z6088,Z1996,Z1996⟩,⟨(R u49 Z2921 49),Z6862,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4258,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),(R (R Z5282 u38 38) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2302,Z6260,Z2302,Z2302⟩,⟨Z3194,(R Z7041 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),(R Z4735 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1356,(R (R (R (R Z5477 u38 38) u87 87) u102 102) u112 112),Z1356,Z1356⟩,⟨Z2541,(R Z6488 u28 28),Z2541,Z2541⟩,⟨Z3432,Z7194,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5815 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6714,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,Z7397,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z7477,(R u1 Z18 1)⟩,⟨Z907,(R Z4925 u76 76),Z907,Z907⟩,⟨(R Z1817 u107 107),Z5964,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2797,Z6749,Z2797,Z2797⟩⟩,⟨⟨Z194,(R Z4044 u124 124),Z7767,Z194⟩,⟨(R Z1075 u87 87),(R (R Z5129 u38 38) u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u100 Z2075 100),Z6140,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2987,Z6902,Z2987,Z2987⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4364 u87 87) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1262,Z5337,Z1262,Z1262⟩,⟨(R (R Z2370 u38 38) u42 42),Z6316,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4767,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z5555 u38 38) u102 102) u112 112),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨Z3517,(R Z7235 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,Z7597,(R u1 Z37 1)⟩,⟨Z952,(R (R (R Z4993 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨(R u100 Z1860 100),Z6014,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2837 127),Z6786,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4132 u87 87),Z7830,(R u65 Z239 65)⟩,⟨(R u30 (R u24 Z1091 24) 30),(R Z5189 u112 112),(R u30 (R u24 Z1091 24) 30),(R u30 (R u24 Z1091 24) 30)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6186 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3037 63),Z6968,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1293 30),(R (R Z5387 u38 38) u102 102),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6414,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3317,Z7135,Z3317,Z3317⟩⟩,⟨⟨Z706,(R Z4801 u87 87),Z706,Z706⟩,⟨Z1499,(R (R Z5622 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2636 113),Z6618,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3598,Z7275,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7632,(R u65 Z71 65)⟩,⟨(R u24 Z983 24),Z5059,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1918 u102 102),Z6050,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2896,(R Z6822 u28 28),Z2896,Z2896⟩⟩,⟨⟨(R Z295 u102 102),(R Z4184 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1132 24),(R (R Z5226 u38 38) u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u106 Z2180 106),Z6226,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3154 127),Z7006,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4684 u107 107),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1328,(R Z5428 u87 87),Z1328,Z1328⟩,⟨(R u113 Z2528 113),(R Z6456 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,Z7169,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),Z4830,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u30 Z1517 30),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u100 Z2692 100),Z6672,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3663,(R Z7334 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u87 87),Z7740,(R u65 Z130 65)⟩,⟨Z1020,(R Z5086 u124 124),Z1020,Z1020⟩,⟨Z2004,Z6096,Z2004,Z2004⟩,⟨(R u49 Z2930 49),Z6868,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4278 u38 38) u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5310 u124 124),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2314,Z6272,Z2314,Z2314⟩,⟨(R Z3198 u64 64),Z7049,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,(R (R Z5496 u87 87) u107 107),Z1369,Z1369⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,Z7199,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4878,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5829,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6721,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,Z7422,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,Z7488,(R u65 Z22 65)⟩,⟨Z913,(R (R (R Z4943 u38 38) u76 76) u102 102),Z913,Z913⟩,⟨(R u100 Z1848 100),Z5978,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2803 u102 102),Z6760,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4052 u76 76),Z7792,(R u1 Z207 1)⟩,⟨(R u24 Z1079 24),Z5137,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2096,Z6158,Z2096,Z2096⟩,⟨(R u106 Z2997 106),Z6909,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z4392,Z406,Z406⟩,⟨Z1268,Z5351,Z1268,Z1268⟩,⟨Z2384,Z6334,Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z7101,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4775 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,(R Z5562 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6586,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,Z7253,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,Z7604,(R u1 Z41 1)⟩,⟨(R Z965 u87 87),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6022,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2855 u87 87),Z6791,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R Z269 u38 38),Z4140,Z7849,(R Z269 u38 38)⟩,⟨Z1095,Z5196,Z1095,Z1095⟩,⟨(R u106 Z2168 106),Z6198,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3073,(R Z6975 u28 28),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1297,Z5396,Z1297,Z1297⟩,⟨(R u49 Z2512 49),Z6424,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3323,Z7144,Z3323,Z3323⟩⟩,⟨⟨(R Z718 u94 94),(R Z4810 u87 87),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z5677 u38 38) u102 102),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2656,Z6626,Z2656,Z2656⟩,⟨Z3632,Z7288,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R Z7653 u28 28),(R u1 Z90 1)⟩,⟨Z999,(R Z5069 u112 112),Z999,Z999⟩,⟨Z1923,Z6062,Z1923,Z1923⟩,⟨(R Z2908 u88 88),(R Z6827 u28 28),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4194 u87 87),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1155 u31 31),(R (R Z5249 u38 38) u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2203,Z6234,Z2203,Z2203⟩,⟨(R u127 Z3165 127),Z7031,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z502,Z4706,Z502,Z502⟩,⟨(R Z1335 u94 94),(R Z5440 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6464 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z7173,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),Z4837,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),Z6700,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3680,Z7355,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z158,Z4002,Z7747,Z158⟩,⟨Z1025,(R Z5090 u87 87),Z1025,Z1025⟩,⟨Z2028,Z6104,Z2028,Z2028⟩,⟨(R u113 Z2947 113),Z6881,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4300 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5315 u87 87),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2338,Z6284,Z2338,Z2338⟩,⟨Z3217,Z7053,Z3217,Z3217⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4750 u76 76),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1376,(R (R Z5506 u87 87) u124 124),Z1376,Z1376⟩,⟨(R u49 Z2549 49),Z6544,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,Z7217,Z3467,Z3467⟩⟩,⟨⟨Z864,Z4895,Z864,Z864⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5864 u112 112) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2774 u38 38),Z6728,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3741,Z7445,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z7451,(R u1 Z6 1)⟩,⟨Z889,(R Z4905 u76 76),Z889,Z889⟩,⟨Z1785,Z5887,Z1785,Z1785⟩,⟨(R Z2779 u38 38),Z6735,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4028 u107 107),Z7753,(R u100 Z174 100)⟩,⟨Z1057,(R (R Z5106 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2040,Z6118,Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R Z6889 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,(R (R (R Z4334 u38 38) u87 87) u102 102),Z380,Z380⟩,⟨Z1242,(R Z5324 u87 87),Z1242,Z1242⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨(R Z3227 u94 94),Z7072,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4755,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1389,(R Z5526 u107 107),Z1389,Z1389⟩,⟨(R u113 Z2571 113),Z6558,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3495,Z7225,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3810,Z7589,(R u65 Z27 65)⟩,⟨Z934,(R (R Z4958 u76 76) u87 87),Z934,Z934⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5992,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2811 63),(R Z6767 u28 28),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4118 u76 76),Z7817,(R u65 Z225 65)⟩,⟨(R u30 Z1084 30),(R (R Z5162 u38 38) u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2108 u42 42),Z6168,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3010 106),Z6916,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4420,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1280,Z5360,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6344,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7111 u28 28),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4790 u38 38) u102 102),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1490,(R Z5583 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2622 113),Z6596,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3557,Z7263,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7620,(R u65 Z62 65)⟩,⟨(R u24 Z971 24),(R (R Z5049 u76 76) u124 124),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1887,Z6030,Z1887,Z1887⟩,⟨Z2871,Z6812,Z2871,Z2871⟩⟩,⟨⟨Z275,Z4160,Z275,Z275⟩,⟨Z1121,(R Z5210 u87 87),Z1121,Z1121⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6208,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3127 63),Z6994,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z470,(R (R Z4617 u38 38) u102 102),Z470,Z470⟩,⟨Z1308,(R Z5415 u124 124),Z1308,Z1308⟩,⟨(R u49 Z2518 49),Z6438,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4817 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1510 30),Z5706,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2671 u36 36),Z6640,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3641,Z7298,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R Z7672 u28 28),(R u1 Z103 1)⟩,⟨Z1010,Z5075,Z1010,Z1010⟩,⟨Z1984,Z6072,Z1984,Z1984⟩,⟨(R u49 Z2914 49),Z6845,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4250,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1188 24),(R (R Z5277 u38 38) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2295,(R Z6248 u28 28),Z2295,Z2295⟩,⟨(R u30 Z3184 30),Z7036,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨Z512,(R Z4730 u124 124),Z512,Z512⟩,⟨(R Z1340 u94 94),(R Z5453 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6480 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7190 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),Z4848,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z6710,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,Z7381,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7471,(R u1 Z12 1)⟩,⟨Z904,(R (R Z4917 u76 76) u112 112),Z904,Z904⟩,⟨(R u100 Z1797 100),Z5958,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2790,Z6746,Z2790,Z2790⟩⟩,⟨⟨(R u100 Z183 100),Z4038,Z7763,(R u100 Z183 100)⟩,⟨(R Z1071 u87 87),Z5114,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u100 Z2062 100),Z6130,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2976,Z6899,Z2976,Z2976⟩⟩,⟨⟨Z394,(R (R Z4356 u87 87) u112 112),Z394,Z394⟩,⟨Z1257,Z5328,Z1257,Z1257⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z7079,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4764 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1422,(R (R Z5551 u38 38) u102 102),Z1422,Z1422⟩,⟨(R u113 Z2576 113),Z6564,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3501,(R Z7230 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,Z7594,(R u65 Z32 65)⟩,⟨Z940,(R (R (R Z4970 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨(R u100 Z1857 100),Z6000,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2821 63),(R Z6781 u28 28),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4124,Z7827,(R u65 Z233 65)⟩,⟨(R u24 Z1088 24),Z5167,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2128,Z6176,Z2128,Z2128⟩,⟨(R u63 Z3024 63),Z6943,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,(R (R (R Z5384 u38 38) u102 102) u107 107),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6404 u28 28),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z7130,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4797 u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1495 u94 94),(R (R (R Z5619 u38 38) u102 102) u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2633 113),Z6604,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,Z7270,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7629,(R u65 Z67 65)⟩,⟨(R u24 Z977 24),(R (R Z5054 u76 76) u124 124),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1894 u38 38),Z6038,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u64 64),Z6817,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z285,(R Z4176 u112 112),Z285,Z285⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5219 u87 87),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6220,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3151 127),Z6999,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4636 u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1322,(R Z5419 u87 87),Z1322,Z1322⟩,⟨(R u113 Z2525 113),Z6446,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,Z7157,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z743 79),Z4823,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z5793 u38 38) u102 102),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u100 Z2685 100),Z6664,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3649,Z7322,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u76 76),Z7735,(R u65 Z118 65)⟩,⟨(R Z1017 u88 88),Z5083,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2001,Z6090,Z2001,Z2001⟩,⟨(R u49 Z2926 49),Z6865,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4260,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z5284 u38 38) u102 102),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2303,Z6264,Z2303,Z2303⟩,⟨(R u30 Z3195 30),Z7043,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4736 u76 76) u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5478 u38 38) u87 87) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u49 Z2542 49),(R Z6490 u28 28),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7195,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4873 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6716,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3706,Z7413,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,Z7483,(R u65 Z19 65)⟩,⟨Z908,(R Z4934 u76 76),Z908,Z908⟩,⟨(R u100 Z1845 100),Z5966,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2800 u102 102),Z6751,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4046,Z7768,(R u1 Z200 1)⟩,⟨Z1076,(R Z5134 u112 112),Z1076,Z1076⟩,⟨(R (R Z2080 u102 102) u112 112),Z6144,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2989 u42 42),(R Z6905 u28 28),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4368 u87 87),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1264,Z5339,Z1264,Z1264⟩,⟨(R (R Z2373 u38 38) u42 42),Z6320,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4768,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1444 u76 76) u124 124),(R (R Z5556 u38 38) u102 102),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u49 Z2595 49),Z6576,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3519,(R Z7236 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7599,(R u1 Z38 1)⟩,⟨Z953,(R Z5001 u76 76),Z953,Z953⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6016,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2840 127),Z6787,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z4134,Z7831,Z244⟩,⟨(R u24 Z1092 24),Z5191,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6188 u28 28),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3057 127),Z6969,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4592 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1294 30),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u49 Z2509 49),Z6416,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7136,Z3318,Z3318⟩⟩,⟨⟨Z708,(R (R (R Z4804 u38 38) u87 87) u102 102),Z708,Z708⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5672 u38 38) u102 102),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2645,Z6620,Z2645,Z2645⟩,⟨Z3603,Z7276,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R Z7645 u28 28),Z87⟩,⟨Z986,Z5061,Z986,Z986⟩,⟨(R Z1919 u102 102),Z6052,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2899,(R Z6823 u28 28),Z2899,Z2899⟩⟩,⟨⟨(R Z296 u102 102),Z4186,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1133 24),(R Z5231 u112 112),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u106 Z2181 106),Z6228,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3162 127),Z7018,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,(R Z4692 u107 107),Z491,Z491⟩,⟨Z1329,(R Z5430 u87 87),Z1329,Z1329⟩,⟨(R u113 Z2529 113),(R Z6458 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3373,Z7170,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z747 79),(R Z4832 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u30 Z1519 30),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2695 u124 124),Z6690,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3665,(R Z7335 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z3996,Z7741,Z139⟩,⟨(R Z1021 u88 88),Z5087,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2024,Z6098,Z2024,Z2024⟩,⟨(R u49 Z2932 49),Z6873,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R (R Z4280 u38 38) u102 102),Z353,Z353⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5311,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2319,Z6278,Z2319,Z2319⟩,⟨Z3208,Z7050,Z3208,Z3208⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4745 u76 76) u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1370,(R Z5502 u87 87),Z1370,Z1370⟩,⟨(R u49 Z2546 49),Z6538,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7200,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4880,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5830 u124 124),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2750,Z6723,Z2750,Z2750⟩,⟨Z3724,(R Z7430 u28 28),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R Z7571 u28 28),(R u65 Z23 65)⟩,⟨Z914,(R Z4949 u76 76),Z914,Z914⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5980,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2804 u102 102),Z6761,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4064 u76 76) u87 87),Z7793,(R u1 Z211 1)⟩,⟨(R u24 Z1080 24),(R (R Z5157 u38 38) u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2099,Z6160,Z2099,Z2099⟩,⟨Z2998,Z6910,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z408 1),(R Z4400 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1271,(R (R Z5354 u38 38) u102 102),Z1271,Z1271⟩,⟨(R u106 Z2393 106),Z6336,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),Z7103,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4781,Z669,Z669⟩,⟨(R u30 Z1452 30),Z5563,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2606 49),Z6588,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3536,Z7254,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z7610,(R u1 Z42 1)⟩,⟨(R Z966 u87 87),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u100 Z1867 100),Z6024,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2859,Z6792,Z2859,Z2859⟩⟩,⟨⟨(R Z270 u38 38),Z4142,Z7850,(R Z270 u38 38)⟩,⟨(R u30 Z1096 30),(R (R Z5199 u38 38) u102 102),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u106 Z2169 106),Z6200,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6976 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1298,(R Z5405 u107 107),Z1298,Z1298⟩,⟨(R u49 Z2514 49),Z6426,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7145,Z3324,Z3324⟩⟩,⟨⟨Z719,(R (R Z4811 u87 87) u124 124),Z719,Z719⟩,⟨(R u30 Z1506 30),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2658,Z6628,Z2658,Z2658⟩,⟨Z3633,Z7289,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z7656 u28 28),(R u1 Z91 1)⟩,⟨Z1000,Z5070,Z1000,Z1000⟩,⟨Z1977,Z6063,Z1977,Z1977⟩,⟨(R Z2909 u88 88),(R Z6828 u28 28),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z300,(R Z4196 u87 87),Z300,Z300⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5252 u107 107),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2204,Z6236,Z2204,Z2204⟩,⟨(R u127 Z3166 127),Z7032,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4708,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1336 u94 94),(R Z5442 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6466 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R Z7176 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4840 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5808 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2712 49),Z6702,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3684,Z7360,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4004,Z7748,(R Z163 u36 36)⟩,⟨Z1044,(R (R (R Z5093 u38 38) u87 87) u102 102),Z1044,Z1044⟩,⟨Z2029,Z6106,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6883,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z4310,Z366,Z366⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R (R Z5318 u38 38) u87 87) u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2342,Z6286,Z2342,Z2342⟩,⟨Z3220,Z7055,Z3220,Z3220⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4751,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1381,(R Z5507 u87 87),Z1381,Z1381⟩,⟨(R u49 Z2550 49),Z6546,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7218,Z3488,Z3488⟩⟩,⟨⟨Z885,(R Z4898 u112 112),Z885,Z885⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5866 u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2775,Z6729,Z2775,Z2775⟩,⟨Z3745,Z7446,Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37130 ok37130)
