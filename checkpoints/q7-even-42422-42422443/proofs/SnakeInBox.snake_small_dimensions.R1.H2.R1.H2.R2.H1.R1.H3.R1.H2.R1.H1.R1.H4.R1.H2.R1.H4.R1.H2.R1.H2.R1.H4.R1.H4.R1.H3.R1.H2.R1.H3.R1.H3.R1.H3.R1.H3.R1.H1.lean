import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s26483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (node (lf 188431) (lf 8265105227498765598796) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 127555295051826) (lf 59928551710733) (lf 59928551710733)) (lf 16980484325)) (node (node (lf 9740205143286557491204) (lf 15033172003) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548459) (lf 8560181037701221892104) (lf 1548459) (lf 1548459)) (node (lf 119311441748167) (lf 7969885260326791331908) (lf 119311441748167) (lf 119311441748167)) (lf 8255332443)) (node (node (lf 12013723795) (lf 8265060162915189489688) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 8707908114877520871436) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 129757136912476) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 119307280490633) (lf 12483166266) (lf 119307280490633) (lf 119307280490633)) (node (lf 98531217785703672605851654) (lf 108862657576996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1990819) (lf 3473723))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 6051162634893771505672) (lf 15100813469) (lf 15100813469)) (node (lf 1062970472097464460) (lf 8707746009480191049784) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986896947)) (node (node (lf 9597722763) (lf 900803493189845008) (lf 9597722763) (lf 9597722763)) (node (lf 1360112928808026126) (lf 6789068428839538032652) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 53332287348809) (lf 118760409858116) (lf 53332287348809) (lf 53332287348809)) (lf 68726792364093)) (node (node (lf 86321931657349) (lf 117658213859356) (lf 86321931657349) (lf 86321931657349)) (node (lf 67623924949035) (lf 103364025614356) (lf 67623924949035) (lf 67623924949035)) (lf 68725987057693) (lf 3440913)) (node (node (lf 6107389979) (lf 119860458373196) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 8707908128071660404772) (lf 57729259987013) (lf 57729259987013)) (lf 7047274535) (lf 3293515))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7305649318299359805448) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 118759604551736) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803)) (node (node (lf 10537246859) (lf 16912449552) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322978) (lf 101164465455116) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709622509769) (lf 118760812511306) (lf 123709622509769) (lf 123709622509769)) (lf 1139548160517701820)) (node (node (lf 10268893319) (lf 8265123215508996046876) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 1212436) (lf 68723570860061) (lf 68723570860061)) (lf 1135030266232520908) (lf 3473695)) (node (node (lf 51131384569869) (lf 123159664394326) (lf 51131384569869) (lf 51131384569869)) (node (lf 128106595131529) (lf 108862791794726) (lf 128106595131529) (lf 128106595131529)) (lf 66528037642313) (lf 3539287))) (node (node (node (lf 9597689991) (lf 13422362659) (lf 9597689991) (lf 9597689991)) (node (lf 1908901) (lf 7231970428395444469768) (lf 1908901) (lf 1908901)) (node (lf 51132995625029) (lf 108864268189756) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955258445145505848)) (node (node (lf 13892706439) (lf 109961363914776) (lf 13892706439) (lf 13892706439)) (node (lf 1387141673934684180) (lf 107761535320076) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 51133398278219) (lf 1769560) (lf 51133398278219) (lf 51133398278219)) (lf 8658067577)) (node (node (lf 48932092846089) (lf 109963377180726) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 97867541135396) (lf 1613893) (lf 1613893)) (lf 140752589652128) (lf 3309867)) (node (node (lf 121508719763613) (lf 8265060189303468556360) (lf 121508719763613) (lf 121508719763613)) (node (lf 129207314784459) (lf 127554758180906) (lf 129207314784459) (lf 129207314784459)) (lf 16040943787) (lf 3162467)))) (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 1319055) (lf 9150593979034708475980) (lf 1319055) (lf 1319055)) (node (lf 59929625468941) (lf 120958225186866) (lf 59929625468941) (lf 59929625468941)) (lf 7584211047)) (node (node (lf 13490004103) (lf 1335408) (lf 13490004103) (lf 13490004103)) (node (lf 15906201741) (lf 118756383326216) (lf 15906201741) (lf 15906201741)) (node (lf 119311441649815) (lf 8117477227315245695044) (lf 119311441649815) (lf 119311441649815)) (lf 16980599019)) (node (node (lf 14161436819) (lf 1116976278525345816) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 7231862348601457147924) (lf 3825655833) (lf 3825655833)) (lf 53332555816989) (lf 3383707)) (node (node (lf 119309428007049) (lf 112163608428616) (lf 119309428007049) (lf 119309428007049)) (node (lf 113812943986823) (lf 111061680865316) (lf 113812943986823) (lf 113812943986823)) (lf 7047258181) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 7969624018563054534664) (lf 303139) (lf 303139)) (node (lf 1504262753983479822) (lf 108863999754296) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16577880243)) (node (node (lf 13624270987) (lf 376848) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 81373255860236) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 8707908145663846449220) (lf 48934106505241) (lf 48934106505241)) (lf 114852675792889672121417788)) (node (node (lf 83572884127876) (lf 136349911810076) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 107762072190996) (lf 103916399648923) (lf 103916399648923)) (lf 68725718491165) (lf 3293461)) (node (node (lf 14698127515) (lf 138552156323916) (lf 14698127515) (lf 14698127515)) (node (lf 57729259986953) (lf 93469628776486) (lf 57729259986953) (lf 57729259986953)) (lf 16577798375) (lf 3440975))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (node (lf 12282290311) (lf 90169080578056) (lf 12282290311) (lf 12282290311)) (node (lf 102158438002440724053245970) (lf 129754720993336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880279)) (node (node (lf 112710479093893) (lf 981896874993221648) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094107699) (lf 7453331359479384997900) (lf 4094107699) (lf 4094107699)) (node (lf 119311441666201) (lf 1654858) (lf 119311441666201) (lf 119311441666201)) (lf 1007735)) (node (node (lf 14429642899) (lf 12482723886) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 8707854076080038838292) (lf 139100906021021) (lf 139100906021021)) (lf 1135030266232406172) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 123159932829786) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8560262138234951729288) (lf 115459861659686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638257865) (lf 3473755))) (node (node (node (lf 13355835527) (lf 13690830883) (lf 13355835527) (lf 13355835527)) (node (lf 1908921) (lf 8560136001704948105224) (lf 1908921) (lf 1908921)) (node (lf 51133264076821) (lf 111063291478076) (lf 51133264076821) (lf 51133264076821)) (lf 141303956185305)) (node (node (lf 1224988445433233416) (lf 119856968712216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 118756651761676) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191309338) (lf 1900648) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8658034785)) (node (node (lf 84628054252200188107210760) (lf 12214730806) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681115943859833552900) (lf 101166076067876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 942115) (lf 3506479)) (node (node (lf 121508719730829) (lf 109958679658568) (lf 121508719730829) (lf 121508719730829)) (node (lf 129206509461643) (lf 127554758180906) (lf 129206509461643) (lf 129206509461643)) (lf 9224444023324234301610) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 87971266216078) (lf 1008926169741606996) (lf 87971266216078) (lf 87971266216078)) (node (lf 130306960629963) (lf 103366441533496) (lf 130306960629963) (lf 130306960629963)) (lf 16040943823)) (node (node (lf 13490135177) (lf 16643981379) (lf 13490135177) (lf 13490135177)) (node (lf 1548429) (lf 115457848393736) (lf 1548429) (lf 1548429)) (node (lf 1108004270019068054) (lf 120959433146436) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16846315707)) (node (node (lf 1946329107) (lf 9150593950447406153752) (lf 1946329107) (lf 1946329107)) (node (lf 12416639129) (lf 91269397528596) (lf 12416639129) (lf 12416639129)) (lf 68725718605901) (lf 3293449)) (node (node (lf 7969822186296669536392) (lf 119860189937736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 127007486173319) (lf 127554355527716) (lf 127007486173319) (lf 127007486173319)) (lf 6778560549) (lf 3342661))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 6051198663690790535176) (lf 1351843) (lf 1351843)) (node (lf 131405532717199) (lf 111063023042616) (lf 131405532717199) (lf 131405532717199)) (lf 1126035163082014898)) (node (node (lf 7453250302387237781643) (lf 13690830864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717937171) (lf 8707601870102859120652) (lf 7717937171) (lf 7717937171)) (node (lf 53332287332377) (lf 115462009143366) (lf 53332287332377) (lf 53332287332377)) (lf 139105067049149)) (node (node (lf 1677910035) (lf 9298059818845317169180) (lf 1677910035) (lf 1677910035)) (node (lf 846779546229620890) (lf 107762072190996) (lf 846779546229620890) (lf 846779546229620890)) (lf 123709890977949) (lf 3490073)) (node (node (lf 14698111115) (lf 138552290541646) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745161) (lf 7305757421183091310630) (lf 57730333745161) (lf 57730333745161)) (lf 16577781959) (lf 3162451))) (node (node (node (lf 13221666949) (lf 1335342) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 6936777487219280986120) (lf 11208532105) (lf 11208532105)) (node (lf 1089990970954113218) (lf 7969876248729490063420) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577650871)) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 4094058517) (lf 8707709956493916209164) (lf 4094058517) (lf 4094058517)) (node (lf 136904298930329) (lf 127556905664586) (lf 136904298930329) (lf 136904298930329)) (lf 2105595)) (node (node (lf 7896026202252887867526) (lf 688174) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 91270471270436) (lf 565315) (lf 565315)) (lf 12987084341976316444704) (lf 3162407)) (node (node (lf 103914386186389) (lf 15033303136) (lf 103914386186389) (lf 103914386186389)) (node (lf 50033081294923) (lf 6936777505910978658346) (lf 50033081294923) (lf 50033081294923)) (lf 1117020816129425608) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 13825761358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 107761266884616) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544182333624451366932) (lf 115461338054716) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1153058410315055288)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (node (lf 11437512781245968597014) (lf 1146892) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003542139083) (lf 127557442535506) (lf 138003542139083) (lf 138003542139083)) (lf 17249018081)) (node (node (lf 119307280507029) (lf 9150503894947532996662) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907840311429) (lf 103365099356196) (lf 125907840311429) (lf 125907840311429)) (lf 1990885) (lf 3424565)) (node (node (lf 8117414157133615939724) (lf 9150548940839411433544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634058123378647646346) (lf 103366038880306) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727060930661) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 9150593984532266614870) (lf 2214797329) (lf 2214797329)) (node (lf 130305886822541) (lf 7453367412465659838520) (lf 130305886822541) (lf 130305886822541)) (lf 70926084186217)) (node (node (lf 2885787659) (lf 16912449603) (lf 2885787659) (lf 2885787659)) (node (lf 15906349221) (lf 120955406614536) (lf 15906349221) (lf 15906349221)) (node (lf 53332287348821) (lf 115461874925636) (lf 53332287348821) (lf 53332287348821)) (lf 9298289549712696230074)) (node (node (lf 5704458261) (lf 109961632350236) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475160) (lf 97866467393556) (lf 136351858475160) (lf 136351858475160)) (lf 68725987057749) (lf 3293453)) (node (node (lf 1946378259) (lf 138551887888456) (lf 1946378259) (lf 1946378259)) (node (lf 8486466154191170060422) (lf 8117540260117842952228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15369543845) (lf 3342663))) (node (node (node (lf 4630618117) (lf 1335363) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 8559955857719852957704) (lf 1351717) (lf 1351717)) (node (lf 130855776895118) (lf 127555697705016) (lf 130855776895118) (lf 130855776895118)) (lf 8121147447)) (node (node (lf 15944059559941) (lf 14630469648) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 91268860657676) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769417) (lf 1622086) (lf 66526963769417) (lf 66526963769417)) (lf 1153060609606910172)) (node (node (lf 3691175955) (lf 981870486714220572) (lf 3691175955) (lf 3691175955)) (node (lf 1126002723126591642) (lf 108861583835156) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 139103322218701) (lf 3473693)) (node (node (lf 51129237069837) (lf 917588) (lf 51129237069837) (lf 51129237069837)) (node (lf 128107668906183) (lf 107763280150566) (lf 128107668906183) (lf 128107668906183)) (lf 1908841) (lf 3359063))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (node (lf 1908903) (lf 7305739390291907379208) (lf 1908903) (lf 1908903)) (node (lf 8929206034056095482002) (lf 107764756545596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872528070710259417176)) (node (node (lf 5301739535) (lf 10200924184) (lf 5301739535) (lf 5301739535)) (node (lf 3825508373) (lf 7969876222341210996748) (lf 3825508373) (lf 3825508373)) (node (lf 1117015867454570648) (lf 1720402) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2056431)) (node (node (lf 48929945346057) (lf 917550) (lf 48929945346057) (lf 48929945346057)) (node (lf 1614019) (lf 6789203550022498926628) (lf 1614019) (lf 1614019)) (lf 123709890961569) (lf 3326247)) (node (node (lf 88521223348365) (lf 16912449648) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233316286277107722) (lf 107763548586026) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040960235) (lf 3473761))) (node (node (node (lf 13745036271621) (lf 14362632278) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772115115) (lf 8707745983091911983112) (lf 15772115115) (lf 15772115115)) (node (lf 48934106488855) (lf 8707854098070271393852) (lf 48934106488855) (lf 48934106488855)) (lf 2056315)) (node (node (lf 10134659219) (lf 8265042148516679974936) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 118756651761676) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 127557845188696) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195139)) (node (node (lf 88520954912905) (lf 12482936890) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026930679425286276) (lf 8117450188125295378468) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1892515) (lf 3522871)) (node (node (lf 270359) (lf 981896874993287244) (lf 270359) (lf 270359)) (node (lf 59928551710789) (lf 107764085456946) (lf 59928551710789) (lf 59928551710789)) (lf 139104127639757) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 1288047087359016974) (lf 9150548943038434689100) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 59929625468997) (lf 1458226) (lf 59929625468997) (lf 59929625468997)) (lf 16980484301)) (node (node (lf 9740205143287027277828) (lf 15033720928) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1400973) (lf 108860778528776) (lf 1400973) (lf 1400973)) (node (lf 135804250415315) (lf 8560181070686570725444) (lf 135804250415315) (lf 135804250415315)) (lf 8255332411)) (node (node (lf 14161207443) (lf 9150512885654113337368) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 127552744914956) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817045) (lf 129757942218856) (lf 53332555817045) (lf 53332555817045)) (lf 3326211)) (node (node (lf 119309428007061) (lf 136351925076026) (lf 119309428007061) (lf 119309428007061)) (node (lf 98531217821732469624815622) (lf 8560181053094384680996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8929278100447367282850) (lf 3506491))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 15100813465) (lf 6789032397843495747592) (lf 15100813465) (lf 15100813465)) (node (lf 8707854107422429315212) (lf 107764488110136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8255332403)) (node (node (lf 10403029131) (lf 83568521052176) (lf 10403029131) (lf 10403029131)) (node (lf 1360147563759878158) (lf 81373255860236) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 66526963769431) (lf 8560280149878373056580) (lf 66526963769431) (lf 66526963769431)) (lf 14020102025499227553884)) (node (node (lf 702645114753925252) (lf 119857237147676) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104750433446281242) (lf 7969840197942238478356) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 68725718556749) (lf 3457297)) (node (node (lf 10537361555) (lf 123158993305676) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 127554355527716) (lf 40136939708425) (lf 40136939708425)) (lf 7986798631) (lf 3342667))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 90169080578056) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 8707854095871248138296) (lf 63227757748243) (lf 63227757748243)) (lf 16712130791)) (node (node (lf 112710479093899) (lf 109956800512016) (lf 112710479093899) (lf 112710479093899)) (node (lf 1089971177395601554) (lf 7969822179145682452492) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136904298930391) (lf 120959835799626) (lf 136904298930391) (lf 136904298930391)) (lf 1153060608667254972)) (node (node (lf 12282175639) (lf 9298140883638609985564) (lf 12282175639) (lf 12282175639)) (node (lf 8389107741) (lf 115458653700116) (lf 8389107741) (lf 8389107741)) (lf 1008927827197264028) (lf 3490079)) (node (node (lf 85835946946058649289785356) (lf 14362214486) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128107668906121) (lf 111061815083046) (lf 128107668906121) (lf 128107668906121)) (lf 13282160193960349040712) (lf 3359067))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 7305757404690416893960) (lf 12416491657) (lf 12416491657)) (node (lf 51132995624981) (lf 111063291478076) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070709319761976)) (node (node (lf 113259295359110) (lf 112160387203096) (lf 113259295359110) (lf 113259295359110)) (node (lf 1499191) (lf 111060070252556) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 129757136912476) (lf 67626206978123) (lf 67626206978123)) (lf 8658067569)) (node (node (lf 84628054144109948558278664) (lf 112162400469046) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 46734412161093) (lf 6936804524210208047140) (lf 46734412161093) (lf 46734412161093)) (lf 140752589619360) (lf 3359023)) (node (node (lf 103914386137229) (lf 9150503904843137646664) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410282221707) (lf 1392682) (lf 120410282221707) (lf 120410282221707)) (lf 16846250187) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 9298167931624653324364) (lf 1269911) (lf 1269911)) (node (lf 121509793849541) (lf 127555295051826) (lf 121509793849541) (lf 121509793849541)) (lf 7584211023)) (node (node (lf 10268778629) (lf 1597552) (lf 10268778629) (lf 10268778629)) (node (lf 1548453) (lf 127552476479496) (lf 1548453) (lf 1548453)) (node (lf 135804116066455) (lf 8560199085085080240196) (lf 135804116066455) (lf 135804116066455)) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 1134990677303263256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 90169885884436) (lf 8120639543) (lf 8120639543)) (lf 51133398294605) (lf 3178761)) (node (node (lf 6789122479188201341064) (lf 113263120072776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 118210990497927) (lf 115459727441956) (lf 118210990497927) (lf 118210990497927)) (lf 7047258149) (lf 3178821))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 8117197971152999383048) (lf 319523) (lf 319523)) (node (lf 1504262753983447054) (lf 111063023042616) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 16846315731)) (node (node (lf 11476885643) (lf 12214255632) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 7231862344203410636812) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 127556503011396) (lf 66526426882073) (lf 66526426882073)) (lf 14020088513050138345532)) (node (node (lf 85771907383428) (lf 138548935098396) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 7969876226739257507860) (lf 138001394393267) (lf 138001394393267)) (lf 105181121517887267174711324) (lf 3326229)) (node (node (lf 12550627475) (lf 13825114190) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745221) (lf 6936777503711955402790) (lf 57730333745221) (lf 57730333745221)) (lf 15638257863) (lf 3457359))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 7231889363602151653384) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020455122562727954) (lf 7305793462074738245692) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247)) (node (node (lf 13758472325) (lf 1117004865827602448) (lf 13758472325) (lf 13758472325)) (node (lf 3825623077) (lf 103363488743436) (lf 3825623077) (lf 3825623077)) (node (lf 136903762043033) (lf 115462277578826) (lf 136903762043033) (lf 136903762043033)) (lf 1007727)) (node (node (lf 12282159239) (lf 13422362670) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 120956211920916) (lf 16980091037) (lf 16980091037)) (lf 1843297) (lf 3227941)) (node (node (lf 85837127663780156267462668) (lf 14630649946) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1044953874296258696) (lf 118758396592166) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16712016101) (lf 3490139))) (node (node (node (lf 11208417415) (lf 13691543628) (lf 11208417415) (lf 11208417415)) (node (lf 1908873) (lf 103363220307976) (lf 1908873) (lf 1908873)) (node (lf 48933972254741) (lf 127555966140476) (lf 48933972254741) (lf 48933972254741)) (lf 141303956054201)) (node (node (lf 1224996691971784716) (lf 123155503644696) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 120955675049996) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 1933420) (lf 121510733439179) (lf 121510733439179)) (lf 8657969249)) (node (node (lf 84628054252200188107194376) (lf 136351656640566) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125907840344261) (lf 103365099356196) (lf 125907840344261) (lf 125907840344261)) (lf 106994141370981130044981282) (lf 3522863)) (node (node (lf 6936696433977169445004) (lf 1117002666804412488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058124478226456770) (lf 6936804531906789441586) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1941613) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 1135026961187029076) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849485) (lf 8707709980683172020280) (lf 121509793849485) (lf 121509793849485)) (lf 16040911055)) (node (node (lf 900803497552822404) (lf 16644595832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1941693) (lf 8560262102494514708488) (lf 1941693) (lf 1941693)) (node (lf 1108004270018969750) (lf 127556503011396) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16846250203)) (node (node (lf 46731190509587) (lf 10469359644) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 8117333085738890510356) (lf 16711622839) (lf 16711622839)) (lf 51133398229021) (lf 3326217)) (node (node (lf 7969822190145161576584) (lf 123158724870216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8486466157489772093634) (lf 129753378816036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15906709733) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 7231790284410349322248) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 115461069619256) (lf 131405532684431) (lf 131405532684431)) (lf 2023543)) (node (node (lf 1155085) (lf 13825064976) (lf 1155085) (lf 1155085)) (node (lf 63225878437907) (lf 90169349013516) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526426865737) (lf 118760544075846) (lf 66526426865737) (lf 66526426865737)) (lf 141304224653533)) (node (node (lf 1677910023) (lf 918820091528314908) (lf 1677910023) (lf 1677910023)) (node (lf 1126003273486450858) (lf 108861583835156) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 139103053766861) (lf 3522841)) (node (node (lf 14698373275) (lf 14362001492) (lf 14698373275) (lf 14698373275)) (node (lf 119310502125765) (lf 103365233573926) (lf 119310502125765) (lf 119310502125765)) (lf 16577781927) (lf 3391829))) (node (node (node (lf 13221798021) (lf 548910) (lf 13221798021) (lf 13221798021)) (node (lf 15637733541) (lf 97865662087176) (lf 15637733541) (lf 15637733541)) (node (lf 981902380672499858) (lf 8117450201319434911804) (lf 981902380672499858) (lf 981902380672499858)) (lf 2039929)) (node (node (lf 1140973579) (lf 7526974227183351070744) (lf 1140973579) (lf 1140973579)) (node (lf 3422855189) (lf 103363488743436) (lf 3422855189) (lf 3422855189)) (node (lf 136903761928345) (lf 118761349382226) (lf 136903761928345) (lf 136903761928345)) (lf 2105591)) (node (node (lf 1253401) (lf 14362001454) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 91270471270436) (lf 581699) (lf 581699)) (lf 1585337444088905760) (lf 3211559)) (node (node (lf 121506572230805) (lf 136354475212896) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 101166478721066) (lf 58829979639883) (lf 58829979639883)) (lf 7315742795) (lf 3375457))) (node (node (node (lf 1122313) (lf 13826023502) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 7969876220142187741192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544200349672429617172) (lf 8117540273311982485564) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1121531562716496056)) (node (node (lf 5570207763) (lf 7527172385566955733016) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 115458116829196) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 129756465823826) (lf 121510733373595) (lf 121510733373595)) (lf 141304157634784)) (node (node (lf 101715094462601) (lf 109963645616186) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026932878649893058) (lf 7305793448880598712356) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1876163) (lf 3359031)) (node (node (lf 8117414155484147122316) (lf 9150593976835685220424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634058124478159274122) (lf 7969840214434912895026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727060930637) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 6509830169) (lf 9298167939321234718810) (lf 6509830169) (lf 6509830169)) (node (lf 1062970472097464516) (lf 107764488110136) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13577380161132323242088)) (node (node (lf 5033271307) (lf 16913031292) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877562298508) (lf 127552476479496) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 48934106603593) (lf 8117540277710028996676) (lf 48934106603593) (lf 48934106603593)) (lf 2072701)) (node (node (lf 5704491029) (lf 112160655638556) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 6936804515414115024916) (lf 1531963) (lf 1531963)) (lf 53332555767837) (lf 3326221)) (node (node (lf 3959660571) (lf 113263388508236) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 118758262374436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 2483200005) (lf 1335312) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069256880132) (lf 81372987424776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130855776862350) (lf 129754720993336) (lf 130855776862350) (lf 130855776862350)) (lf 7986896983)) (node (node (lf 42333143965709) (lf 15033171984) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602945163411) (lf 93467883945996) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287234073) (lf 8560262136579375169606) (lf 53332287234073) (lf 53332287234073)) (lf 1153060609606910140)) (node (node (lf 3691175943) (lf 1008892084881096732) (lf 3691175943) (lf 3691175943)) (node (lf 1548349) (lf 118757188632596) (lf 1548349) (lf 1548349)) (lf 123709890863261) (lf 3522845)) (node (node (lf 33537050976269) (lf 16643981396) (lf 33537050976269) (lf 33537050976269)) (node (lf 119310502125705) (lf 107763280150566) (lf 119310502125705) (lf 119310502125705)) (lf 66528037642343) (lf 3408215))) (node (node (node (lf 2617319431) (lf 963870386754863158) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 101164197019656) (lf 15637733513) (lf 15637733513)) (node (lf 51133264076883) (lf 108864268189756) (lf 51133264076883) (lf 51133264076883)) (lf 13872528070710259417144)) (node (node (lf 3154239495) (lf 1116976278525034520) (lf 3154239495) (lf 3154239495)) (node (lf 4093943829) (lf 8117450174931155845132) (lf 4093943829) (lf 4093943829)) (node (lf 1117012018962432152) (lf 120960775323736) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2023663)) (node (node (lf 31337759285257) (lf 16643981358) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 6936777502612443775012) (lf 1630403) (lf 1630403)) (lf 140752589652184) (lf 3162411)) (node (node (lf 103914654638229) (lf 138555109113976) (lf 103914654638229) (lf 103914654638229)) (node (lf 120410416455883) (lf 107763548586026) (lf 120410416455883) (lf 120410416455883)) (lf 16846266603) (lf 3490145))) (node (node (node (lf 40133315338245) (lf 14362894422) (lf 40133315338245) (lf 40133315338245)) (node (lf 15771984011) (lf 107761266884616) (lf 15771984011) (lf 15771984011)) (node (lf 65426780905495) (lf 120958896275516) (lf 65426780905495) (lf 65426780905495)) (lf 8389615731)) (node (node (lf 10403094675) (lf 9150485864056349065240) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 8560280119092047478796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241050) (lf 129756868477016) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3219847)) (node (node (lf 101715631349909) (lf 117660227125306) (lf 101715631349909) (lf 101715631349909)) (node (lf 1026932878448541828) (lf 8560172045895129923620) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1990891) (lf 3359035)) (node (node (lf 270351) (lf 1008918473160163404) (lf 270351) (lf 270351)) (node (lf 42336231399437) (lf 107764085456946) (lf 42336231399437) (lf 42336231399437)) (lf 16980484331) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 1319067) (lf 8265123241897275113548) (lf 1319067) (lf 1319067)) (node (lf 51132458639373) (lf 115460666966066) (lf 51132458639373) (lf 51132458639373)) (lf 1135037413930598604)) (node (node (lf 10268778631) (lf 15033172035) (lf 10268778631) (lf 10268778631)) (node (lf 1941675) (lf 111059801817096) (lf 1941675) (lf 1941675)) (node (lf 119311441748119) (lf 108864805060676) (lf 119311441748119) (lf 119311441748119)) (lf 8255135803)) (node (node (lf 12013756563) (lf 963853888913047576) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 6567779561946705330196) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332555817037) (lf 3350935)) (node (node (lf 119307817394313) (lf 138550948364346) (lf 119307817394313) (lf 119307817394313)) (node (lf 118211393167559) (lf 108862657576996) (lf 118211393167559) (lf 118211393167559)) (lf 1876069) (lf 3522875))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 123156108116120) (lf 7231754255613330292744) (lf 123156108116120) (lf 123156108116120)) (node (lf 1062970472097415308) (lf 108863999754296) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7718199347)) (node (node (lf 13624254603) (lf 10469212176) (lf 13624254603) (lf 13624254603)) (node (lf 1360147563759845390) (lf 7969660049559096819724) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 53332287348761) (lf 8707854102468317904964) (lf 53332287348761) (lf 53332287348761)) (lf 14020102025499227553852)) (node (node (lf 702645114753925252) (lf 123155772080156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104750433446215706) (lf 103364025614356) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 51132995575837) (lf 3490065)) (node (node (lf 10537361547) (lf 13691125836) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745223) (lf 129753378816036) (lf 57730333745223) (lf 57730333745223)) (lf 6912794663) (lf 3359055))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 7969732104954111623176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026183699) (lf 120958627840056) (lf 63228026183699) (lf 63228026183699)) (lf 16712130775)) (node (node (lf 13758472331) (lf 927853678659469328) (lf 13758472331) (lf 13758472331)) (node (lf 1089973376418857106) (lf 101164465455116) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709622509721) (lf 127556905664586) (lf 123709622509721) (lf 123709622509721)) (lf 1056891)) (node (node (lf 14429659287) (lf 9298167905236374257692) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 8117540251321749930004) (lf 12685107357) (lf 12685107357)) (lf 1135030266232520860) (lf 3522847)) (node (node (lf 85837127537679366701088780) (lf 136353804124246) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 972888033719779464) (lf 129753513033766) (lf 972888033719779464) (lf 972888033719779464)) (lf 13282196222757368004680) (lf 3391835))) (node (node (node (lf 13355786375) (lf 13422362691) (lf 13355786375) (lf 13355786375)) (node (lf 15637880997) (lf 103363220307976) (lf 15637880997) (lf 15637880997)) (node (lf 46734814781461) (lf 7969903270327254335548) (lf 46734814781461) (lf 46734814781461)) (lf 136905775456473)) (node (node (lf 9346855575561) (lf 10201235480) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 8117477196528920117260) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 1802332) (lf 51133398212635) (lf 51133398212635)) (lf 8658067553)) (node (node (lf 84628054252200188107210772) (lf 12214501430) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97926681079912863791333380) (lf 101166076067876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 942183) (lf 3440943)) (node (node (lf 121506572181645) (lf 963880277192114248) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314800843) (lf 118758665027626) (lf 129207314800843) (lf 129207314800843)) (lf 16846250155) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 1008923970718318676) (lf 1269903) (lf 1269903)) (node (lf 130305886871749) (lf 129754318340146) (lf 130305886871749) (lf 130305886871749)) (lf 7584210991)) (node (node (lf 110511187370117) (lf 16643981347) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351821) (lf 129751499767816) (lf 1351821) (lf 1351821)) (node (lf 1108004270019068102) (lf 8707773037675025088580) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16980598971)) (node (node (lf 1220629) (lf 8265105198911463276568) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 7969732111551181389844) (lf 66524279136281) (lf 66524279136281)) (lf 68725718605909) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 13422461000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 127008023109831) (lf 118758262374436) (lf 127008023109831) (lf 127008023109831)) (lf 7315693637) (lf 3195205))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 8707493781512778776584) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 8117477220718175928376) (lf 131405532717255) (lf 131405532717255)) (lf 16846315699)) (node (node (lf 13624369291) (lf 12482723856) (lf 13624369291) (lf 13624369291)) (node (lf 3691405331) (lf 90169349013516) (lf 3691405331) (lf 3691405331)) (node (lf 53332287332425) (lf 129755526299716) (lf 53332287332425) (lf 53332287332425)) (lf 14020102025498287898684)) (node (node (lf 85772108734596) (lf 900805693018800156) (lf 85772108734596) (lf 85772108734596)) (node (lf 102816351084699) (lf 8117450179329202356244) (lf 102816351084699) (lf 102816351084699)) (lf 123709890977997) (lf 3375385)) (node (node (lf 14698111123) (lf 123159127523406) (lf 14698111123) (lf 14698111123)) (node (lf 48933166948361) (lf 97867675353126) (lf 48933166948361) (lf 48933166948361)) (lf 15638257831) (lf 3490127))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 93467615510536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 7453367414664683094076) (lf 133605361377491) (lf 133605361377491)) (lf 16577781975)) (node (node (lf 13758603405) (lf 1135019264605519888) (lf 13758603405) (lf 13758603405)) (node (lf 3825623061) (lf 7969840193544191967244) (lf 3825623061) (lf 3825623061)) (node (lf 136904298930377) (lf 118760812511306) (lf 136904298930377) (lf 136904298930377)) (lf 974959)) (node (node (lf 14429642887) (lf 13690830894) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198940) (lf 127553281785876) (lf 138551150198940) (lf 138551150198940)) (lf 1585337444088905816) (lf 3309861)) (node (node (lf 85837127663781805736230924) (lf 136354072559706) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1044953874296242312) (lf 127554489745446) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15638241481) (lf 3539291))) (node (node (node (lf 13355901063) (lf 13690830915) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279761125512) (lf 7305793433487435923464) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 51132995510293) (lf 129754989428796) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315186392)) (node (node (lf 1224996691971784712) (lf 10201464856) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11437512781245968695334) (lf 127552744914956) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 138003542139091) (lf 118761349382226) (lf 138003542139091) (lf 138003542139091)) (lf 17249050873)) (node (node (lf 84122774184073) (lf 138550679928886) (lf 84122774184073) (lf 84122774184073)) (node (lf 112713432342661) (lf 7969840206738331500580) (lf 112713432342661) (lf 112713432342661)) (lf 1892581) (lf 3162419)) (node (node (lf 8117288054694580748428) (lf 1135017065582329928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8043708269824413548682) (lf 101167015591986) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68727060930667) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 1117015860944044116) (lf 2214830097) (lf 2214830097)) (node (lf 130306960629957) (lf 103366441533496) (lf 130306960629957) (lf 130306960629957)) (lf 131407344877774)) (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (node (lf 1941645) (lf 118756383326216) (lf 1941645) (lf 1941645)) (node (lf 1108003719927611542) (lf 129755526299716) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846250171)) (node (node (lf 1946361877) (lf 100066027552796) (lf 1946361877) (lf 1946361877)) (node (lf 136901614297241) (lf 97866467393556) (lf 136901614297241) (lf 136901614297241)) (lf 68725718605853) (lf 3178765)) (node (node (lf 7969822190145161560200) (lf 13422690376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7896134315035445444742) (lf 1343524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638241477) (lf 3211591))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 7305577260705321746440) (lf 1400995) (lf 1400995)) (node (lf 130855776895174) (lf 118759604551736) (lf 130855776895174) (lf 130855776895174)) (lf 8121147507)) (node (node (lf 15944059559947) (lf 688144) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319406406267060242) (lf 6936723446222775697420) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48933972287513) (lf 127556637229126) (lf 48933972287513) (lf 48933972287513)) (lf 141304224522429)) (node (node (lf 3691192343) (lf 8043699236229295472668) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450842) (lf 8117459186528457113620) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 121510733389981) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 14630469716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595147973) (lf 103365233573926) (lf 128106595147973) (lf 128106595147973)) (lf 15503777959) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 1597486) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515687) (lf 97865662087176) (lf 1515687) (lf 1515687)) (node (lf 1089988771729391762) (lf 8560172059089269456956) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528440295513)) (node (node (lf 1140973575) (lf 702645110390882328) (lf 1140973575) (lf 1140973575)) (node (lf 4094107685) (lf 7453367388276404027404) (lf 4094107685) (lf 4094107685)) (node (lf 1117015867454570696) (lf 127557442535506) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2105583)) (node (node (lf 13745439023113) (lf 14630469678) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 93469494558756) (lf 614467) (lf 614467)) (lf 1585337444088872992) (lf 3227943)) (node (node (lf 121506572230797) (lf 138553498501216) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081278475) (lf 101166478721066) (lf 50033081278475) (lf 50033081278475)) (lf 7315742763) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 1335380) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 8117450172732132589576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 8560262131081817030716) (lf 1761367) (lf 1761367)) (lf 9445854497302006923448)) (node (node (lf 5570256915) (lf 900803493995544600) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 8117540246923703418892) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 8707854113463434182744) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 119307280507017) (lf 112162668904506) (lf 119307280507017) (lf 119307280507017)) (node (lf 918844288368394372) (lf 107763145932836) (lf 918844288368394372) (lf 918844288368394372)) (lf 1925351) (lf 3424567)) (node (node (lf 8117414157133615890572) (lf 9298167929425630068808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1679437) (lf 8560136024794692288562) (lf 1679437) (lf 1679437)) (lf 13429734148749317144652) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 6509830161) (lf 1135043453861691504) (lf 6509830161) (lf 6509830161)) (node (lf 990904631520952460) (lf 8117450199120411656248) (lf 990904631520952460) (lf 990904631520952460)) (lf 1657395039200723052)) (node (node (lf 2885902347) (lf 702645106632753168) (lf 2885902347) (lf 2885902347)) (node (lf 25841409253391) (lf 129751499767816) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526426882133) (lf 8560262135479863541828) (lf 66526426882133) (lf 66526426882133)) (lf 68727732019293)) (node (node (lf 83418980732527781374738436) (lf 113260167282716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 101165002326036) (lf 33539064487979) (lf 33539064487979)) (lf 68725987057741) (lf 3375377)) (node (node (lf 6107144219) (lf 13690896460) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 8707854084876131860516) (lf 1646665) (lf 1646665)) (lf 7449944167) (lf 3195211))) (node (node (node (lf 4630683653) (lf 1597456) (lf 4630683653) (lf 4630683653)) (node (lf 1351813) (lf 6789140484234552836104) (lf 1351813) (lf 1351813)) (node (lf 1071970524325265550) (lf 1507384) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7986896951)) (node (node (lf 9887797105876965343236) (lf 917520) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213598867) (lf 6936777489418304241676) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769369) (lf 118760544075846) (lf 66526963769369) (lf 66526963769369)) (lf 1153060609606779068)) (node (node (lf 5838921751) (lf 1116978477548601372) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 127553281785876) (lf 4094124061) (lf 4094124061)) (lf 139103322218653) (lf 3359007)) (node (node (lf 51129237020685) (lf 16912449620) (lf 51129237020685) (lf 51129237020685)) (node (lf 128107668906181) (lf 108862791794726) (lf 128107668906181) (lf 128107668906181)) (lf 66528037642341) (lf 3424599))) (node (node (node (lf 4764803079) (lf 12483584058) (lf 4764803079) (lf 4764803079)) (node (lf 1515685) (lf 8560117987306438590472) (lf 1515685) (lf 1515685)) (node (lf 48933972369477) (lf 7969885255928744820796) (lf 48933972369477) (lf 48933972369477)) (lf 13872528070710259286072)) (node (node (lf 5301985295) (lf 100065759117336) (lf 5301985295) (lf 5301985295)) (node (lf 1387141674337452068) (lf 8560172032700990390284) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1117015867454455960) (lf 127557845188696) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 140754267586798)) (node (node (lf 48929945329673) (lf 16912449582) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 97867541135396) (lf 1663171) (lf 1663171)) (lf 123709823844512) (lf 3195179)) (node (node (lf 121506840682645) (lf 918844280784126024) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206509478091) (lf 108863060230186) (lf 129206509478091) (lf 129206509478091)) (lf 15906726091) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 14631067738) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 108860778528776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104419557713788950) (lf 127555966140476) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8389615707)) (node (node (lf 12013707411) (lf 918817892505059352) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 8707854071681992327180) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020867820175514) (lf 8707908158857985982556) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227907)) (node (node (lf 119307817394325) (lf 119859250413626) (lf 119307817394325) (lf 119307817394325)) (node (lf 1630279) (lf 8707745998485074772004) (lf 1630279) (lf 1630279)) (lf 1925315) (lf 3391803)) (node (node (lf 221207) (lf 1117004865827668044) (lf 221207) (lf 221207)) (node (lf 59929625469003) (lf 108863597101106) (lf 59929625469003) (lf 59929625469003)) (lf 15906726093) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (node (lf 1319063) (lf 9298140910026889052236) (lf 1319063) (lf 1319063)) (node (lf 59928551661581) (lf 118759201898546) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 110511187370119) (lf 15033983072) (lf 110511187370119) (lf 110511187370119)) (node (lf 11476967565) (lf 115457848393736) (lf 11476967565) (lf 11476967565)) (node (lf 135804250415303) (lf 111063828348996) (lf 135804250415303) (lf 135804250415303)) (lf 16980599027)) (node (node (lf 14161240211) (lf 1008889885857841176) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 6789140490831622602772) (lf 1515577) (lf 1515577)) (lf 68725987057755) (lf 3482023)) (node (node (lf 119309428072601) (lf 918836584202731578) (lf 119309428072601) (lf 119309428072601)) (node (lf 127007486189767) (lf 111061680865316) (lf 127007486189767) (lf 127007486189767)) (lf 7315726437) (lf 3350935))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 76974940848136) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8560181064089500958776) (lf 1695823) (lf 1695823)) (lf 16577880275)) (node (node (lf 11476787339) (lf 85767544340496) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 8117234002149041668108) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 66526426882121) (lf 120959433146436) (lf 66526426882121) (lf 66526426882121)) (lf 14020102025499227422780)) (node (node (lf 85772108734610) (lf 10469900316) (lf 85772108734610) (lf 85772108734610)) (node (lf 103916399648939) (lf 7305793440084505690132) (lf 103916399648939) (lf 103916399648939)) (lf 68725718556701) (lf 3522833)) (node (node (lf 12550643867) (lf 136353133035596) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964745) (lf 93469628776486) (lf 48933166964745) (lf 48933166964745)) (lf 16040927463) (lf 3408207))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 8560027915313891016712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102157552558725185994768402) (lf 127555697705016) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712130743)) (node (node (lf 10537246853) (lf 963882476215304208) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 7231970430594467725324) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043081) (lf 129755928952906) (lf 136903762043081) (lf 136903762043081)) (lf 1056887)) (node (node (lf 12282159251) (lf 12214255662) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 118757188632596) (lf 16980091067) (lf 16980091067)) (lf 1135028616763637916) (lf 3178789)) (node (node (lf 85837127663781805736280084) (lf 138552827412566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1044945627757707400) (lf 1359910) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16712016103) (lf 3440987))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 1515657) (lf 7969840191345168711688) (lf 1515657) (lf 1515657)) (node (lf 51133264076869) (lf 8707773033276978577468) (lf 51133264076869) (lf 51133264076869)) (lf 136905775325369)) (node (node (lf 10035172900632860393480) (lf 117657945423896) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 8707773006888699510796) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191374874) (lf 129757942218856) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8658034801)) (node (node (lf 84628054252196339615170568) (lf 123157516910646) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681115941660810297348) (lf 7969822192339821985828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 942187) (lf 3457327)) (node (node (lf 121508719730837) (lf 1008916274136907848) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410416439435) (lf 120957688315946) (lf 120410416439435) (lf 120410416439435)) (lf 15772246187) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 1237135) (lf 1117010363385823316) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 7231970454783723536440) (lf 112713566560397) (lf 112713566560397)) (lf 7449731119)) (node (node (lf 13490004101) (lf 16644333688) (lf 13490004101) (lf 13490004101)) (node (lf 1941669) (lf 1114120) (lf 1941669) (lf 1941669)) (node (lf 972895731106496662) (lf 118760409858116) (lf 972895731106496662) (lf 972895731106496662)) (lf 16846315739)) (node (node (lf 46730922074131) (lf 9150548914451132366872) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120639513) (lf 90169885884436) (lf 8120639513) (lf 8120639513)) (lf 51133398294557) (lf 3227913)) (node (node (lf 7969822190145161576596) (lf 117661166649416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 118211393151111) (lf 120957285662756) (lf 118211393151111) (lf 118211393151111)) (lf 7315693605) (lf 3293509))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 76974940848136) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 8707773031077955321912) (lf 113813078204559) (lf 113813078204559)) (lf 16309182643)) (node (node (lf 13624500363) (lf 13422362640) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 8117306059743079727116) (lf 7717969971) (lf 7717969971)) (node (lf 66526963769429) (lf 7748542346939895201862) (lf 66526963769429) (lf 66526963769429)) (lf 139105067180253)) (node (node (lf 1237015) (lf 8265042150715703230492) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 8560172037099036901396) (lf 138001260109995) (lf 138001260109995)) (lf 139103322218715) (lf 3424537)) (node (node (lf 12550627467) (lf 136353267253326) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 101166210285606) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3539279))) (node (node (node (lf 11074183301) (lf 376867) (lf 11074183301) (lf 11074183301)) (node (lf 1368229) (lf 93467615510536) (lf 1368229) (lf 1368229)) (node (lf 133605361344659) (lf 107764756545596) (lf 133605361344659) (lf 133605361344659)) (lf 16577781943)) (node (node (lf 918820095354028164) (lf 136347495596048) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094058533) (lf 8117414146134136815628) (lf 4094058533) (lf 4094058533)) (node (lf 123709622395033) (lf 8707854105766852788298) (lf 123709622395033) (lf 123709622395033)) (lf 1720445434587955310)) (node (node (lf 14429905047) (lf 13825065006) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 7305658340891777351716) (lf 1597507) (lf 1597507)) (lf 1585320401323098144) (lf 3326245)) (node (node (lf 86322065875085) (lf 138553095848026) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 129753513033766) (lf 1663051) (lf 1663051)) (lf 16712016073) (lf 3178845))) (node (node (node (lf 13356032135) (lf 13691805772) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 7453367386077380771848) (lf 1400875) (lf 1400875)) (node (lf 12544200349672429731860) (lf 1540156) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1153058410315186360)) (node (node (lf 1224996691971768328) (lf 136349643374616) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11437512781245968695318) (lf 129751768203276) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733439131) (lf 120960372670546) (lf 121510733439131) (lf 121510733439131)) (lf 17249050849)) (node (node (lf 101715094462613) (lf 918834385179476022) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907571875973) (lf 8117414159328276348964) (lf 125907571875973) (lf 125907571875973)) (lf 1925349) (lf 3375413)) (node (node (lf 8117414157133615939732) (lf 8265105225299742343240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634004080183119200394) (lf 101167015591986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722712141) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 6509830173) (lf 1135030259721961556) (lf 6509830173) (lf 6509830173)) (node (lf 121509793800333) (lf 7305793459875714990136) (lf 121509793800333) (lf 121509793800333)) (lf 62129856946281)) (node (node (lf 1812045835) (lf 16912769148) (lf 1812045835) (lf 1812045835)) (node (lf 12684927117) (lf 8707854069482969071624) (lf 12684927117) (lf 12684927117)) (node (lf 1777753) (lf 1605700) (lf 1777753) (lf 1777753)) (lf 16846119099)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 7969795161945964691476) (lf 16711622809) (lf 16711622809)) (lf 53332555767885) (lf 3244301)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 115459727441956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676933) (lf 3293511))) (node (node (node (lf 2483134469) (lf 1597475) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 81372987424776) (lf 1466531) (lf 1466531)) (node (lf 113813011087502) (lf 120958627840056) (lf 113813011087502) (lf 113813011087502)) (lf 8121147479)) (node (node (lf 42332338626571) (lf 14362001424) (lf 42332338626571) (lf 42332338626571)) (node (lf 102816619585683) (lf 91268860657676) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426865689) (lf 129755660517446) (lf 66526426865689) (lf 66526426865689)) (lf 139104127525053)) (node (node (lf 5838675991) (lf 8265060165114212745244) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486385306) (lf 8560181044298291658772) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 139103053766813) (lf 3391773)) (node (node (lf 1286173) (lf 15033172052) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 7453367402570055188518) (lf 110514274869385) (lf 110514274869385)) (lf 9076870068535266164902) (lf 3490133))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 1368201) (lf 7231952413996934955016) (lf 1368201) (lf 1368201)) (node (lf 1089990970752647314) (lf 8707746011679214305340) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 66527500640313)) (node (node (lf 3154255887) (lf 8264843990133075312664) (lf 3154255887) (lf 3154255887)) (node (lf 4094107669) (lf 107761535320076) (lf 4094107669) (lf 4094107669)) (node (lf 1008925627905540248) (lf 129756465823826) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2056439)) (node (node (lf 31337759301641) (lf 15033172014) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 93469494558756) (lf 680003) (lf 680003)) (lf 141302345474265) (lf 3309863)) (node (node (lf 121508719730843) (lf 16643981424) (lf 121508719730843) (lf 121508719730843)) (node (lf 99740291179273090748661770) (lf 103365502009386) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7181262891) (lf 3440993))) (node (node (node (lf 40133315338247) (lf 1597524) (lf 40133315338247) (lf 40133315338247)) (node (lf 12550758539) (lf 8560172030501967134728) (lf 12550758539) (lf 12550758539)) (node (lf 65426915254343) (lf 118759872987196) (lf 65426915254343) (lf 65426915254343)) (lf 1153058409375531192)) (node (node (lf 5570453523) (lf 7896107267041817853976) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 8707836057283482812428) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126020867820241098) (lf 120960775323736) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3187075)) (node (node (lf 119309428007063) (lf 113262180548666) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412634141899923931268) (lf 7969876235535350530084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1990887) (lf 3506487)) (node (node (lf 270363) (lf 963882476215369804) (lf 270363) (lf 270363)) (node (lf 51132458688581) (lf 103366038880306) (lf 51132458688581) (lf 51132458688581)) (lf 13429788191944845590604) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 10805813401) (lf 5460866824533992112136) (lf 10805813401) (lf 10805813401)) (node (lf 1062962225558880396) (lf 8560172056890246201400) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1657395039200723048)) (node (node (lf 5033517067) (lf 10200743952) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 6051198665889813790732) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106603545) (lf 8707836088069808390212) (lf 48934106603545) (lf 48934106603545)) (lf 68727732019261)) (node (node (lf 86321931657363) (lf 10469670940) (lf 86321931657363) (lf 86321931657363)) (node (lf 32439015923739) (lf 101165002326036) (lf 32439015923739) (lf 32439015923739)) (lf 53332555702301) (lf 3408145)) (node (node (lf 3959644179) (lf 117661435084876) (lf 3959644179) (lf 3959644179)) (node (lf 48933166964805) (lf 120957285662756) (lf 48933166964805) (lf 48933166964805)) (lf 7047274567) (lf 3244363))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (node (lf 1876133) (lf 7231862342004387381256) (lf 1876133) (lf 1876133)) (node (lf 1728595) (lf 115461069619256) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 9887797112474035109892) (lf 16643981328) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 837769598262853778) (lf 6936804511016068513804) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426767385) (lf 120959567364166) (lf 66526426767385) (lf 66526426767385)) (lf 9445872513899808129212)) (node (node (lf 10268893331) (lf 1134992876326518812) (lf 10268893331) (lf 10268893331)) (node (lf 8389107771) (lf 129752305074196) (lf 8389107771) (lf 8389107771)) (lf 139103053652125) (lf 3408159)) (node (node (lf 51131384569877) (lf 119861129461846) (lf 51131384569877) (lf 51131384569877)) (node (lf 119310502109321) (lf 8117459196424061763622) (lf 119310502109321) (lf 119310502109321)) (lf 62129454227529) (lf 3490135))) (node (node (node (lf 4765048839) (lf 13087752250) (lf 4765048839) (lf 4765048839)) (node (lf 1351817) (lf 101164197019656) (lf 1351817) (lf 1351817)) (node (lf 48933972369429) (lf 8560181066288524214332) (lf 48933972369429) (lf 48933972369429)) (lf 13872496543862660726840)) (node (node (lf 13892706443) (lf 102264782405656) (lf 13892706443) (lf 13892706443)) (node (lf 1387141674337452052) (lf 8707745985290935238668) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1794139) (lf 129756868477016) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 48932092846101) (lf 963880277192015918) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 7969795170742057713700) (lf 1728707) (lf 1728707)) (lf 1153045214430691488) (lf 3244331)) (node (node (lf 121506840682637) (lf 7896125307828606435400) (lf 121506840682637) (lf 121506840682637)) (node (lf 113813212455051) (lf 111062083518506) (lf 113813212455051) (lf 113813212455051)) (lf 16040943819) (lf 3539297))) (node (node (node (lf 9740205138888510980100) (lf 14631329882) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400997) (lf 7969885227341442498568) (lf 1400997) (lf 1400997)) (node (lf 12618104419557713690646) (lf 108864805060676) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8389615675)) (node (node (lf 14161191059) (lf 7896125281440327368728) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 120955675049996) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126020317460381850) (lf 127558113624156) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293443)) (node (node (lf 101715094446217) (lf 123157785346106) (lf 101715094446217) (lf 101715094446217)) (node (lf 47834058006599) (lf 107763145932836) (lf 47834058006599) (lf 47834058006599)) (lf 1990851) (lf 3440955)) (node (node (lf 221199) (lf 1135019264605585484) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 111062620389426) (lf 51132458688525) (lf 51132458688525)) (lf 139104127590605) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p26483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c29b86bc88ab0d7c22a4ddd8336071a6edc6e9095e146c6e48dd9842e1f7c0e3873b8f121cea6ebc1a10d0a375622084e69ba71a341994dd1895e12744e04379808e0de26e7c4b7095e12744864dcd82860bf26e5c7d71023204c4084dc9842e146c2a84dc79372270c22089ca9b8b2cc4650845f1931370e5a58ca708ca33ba6e0c6d30dae1ae222ac62f08a92f260d280c103d52c465888bc908ca2eea6dfcb2518e2119462c4455821211526dec4cf044636ee377855e9b730814105818a86f7102c1bd4db780a60dea6dacdb1043e082c0f74db381fe115a6d8c21f031536be1af80ff08a936b634683349b570d7c22a4da98b3e01742e280810fdf1fbc388c7d10e21359630f87639aca1d8a310c0d70549168e2d1862105d215ac12387050fd132ee3468336993b069c0f84c818dc21a9a57ec5890b892b96116809904e92b7e56f8c9d0752320256fc3af074632ea56dc4bf13dd2b0e25584a5095227ca550cac302c205745504ac39586056c5524ad595aa2b7c56d83f915f92b7e56a8ae507ee2b7a573c3af0b120d9a572c3fd15ab2b9c572840315a9369e02781229b4b1b5c36886749b471b8c3534da1828a12426a2c3550bae35146ce4ca587fe0fec6524d9b8072366a6cfc205041606326cec22d013e09d26cdc58d06d11e3e3e8878e9b33081410581928e531f443944d978f221cae3c3872a945b100c2028a2c8fcb15d42bb86988ebf046c0e34723843a1bac30680d706361f4c3ec882b100a1cf43b188290e46200c6ca82a501d603b430e861f04de168402d8099005a17542c382750ec21d7c3e8880b0dfe1f943aa800b0ad6091c09c863d04061b3c0cb8679066d365630680d70545364e40f88210ffd3646375855283b3033406081d900ce00a26c7c75b0e8d36366bb86ed0db91db640c876c9b172dfc2c78cac832b33ac2c68c968323064410381949b1319dc3c64d878932129447e4d8580660d9215dc0291a4e0aec1804d83991e101c5744d8190561d8a6bfc553038a35f63ea873790421cda6bdc145032535e630f8d650f4935de34486870b0535c62ef8614992b2bbc64a8d71190d2bbe6bb83fb07f22bba6bbccc7080e2b8a6baca71151a0fe45424d73833a13a26b8c40107f22b5a6b7c0a507e135b629b834b0d8135ae5388a8d080e289a6b4cd69192a10145774d698806102456b4ce395d6338c2038c908fb71f743ed4d618d0a068419141f58c5e042416141f383e608140fa4d498ad635242fb4d5f8b4a017c1c14d598476206e03f870d8e9219de40d870c8ce719dc36986729aa71fdc3a54d4d809207940674d498fe620643f04d3f8ba617d269ec5d50be934ce10f818e8fef202c3fb47018f1e1c04682c74d04752d56328814f06011e6e3cd88190e8d2aee0bc816d04211fae316869705891e86328814f09211e5e10b82030aa21cf441587d28f2702fc3cd88190e291d7639887dd102d04b634584fa824f04b400881268ccb199433486dc8ea30d743a847598ba60ff42fb47518bce02bc1f746fb86b20ef41bc46c38d2a0cca002c0fb01f20842001c003000a1b0c018828d1abe0d64015837b0062165c5c946c38eba0012003c5c50fd61d42002cd3d005a0a3c577400381ae01ec06c80d1006200bc37d828d16160a340028d490062001c00186c307ea103c5c385d307ae1e8438087611ab22d52361c35900561b0c5aa81d91ab21e4c5a846c38056033c00f8a9e86eb0d641ba40058eba0a3400241d9839e0764060821101f21d62002c031172235342ca83590056001469f46c18d821b44361475d851a35223acc233019e00a40e781d91a091c163828758800b001c00280010b4a09141c087570ea71f443cb46fb9a7a035c699802d1aa600b46b087530df61d746ac8aba9a6700b46994d678d9e187c4148d6590561ff26b1c8190f3534de1ac837a8f2734dc6b046f78dee1e4a6b0c0050002168412247eb90321faa6afc41917251d6e40c875a9abb007c0954d5b8f2a1e726a3c5d51a8d356600280030baa09ca6abc145042135562cf83809aa7093c55b4d51882a0dea6a7c5c50fdb1bec3f64d4d84b22d423cac6fb0f292d561418b54957709fc55d4d4b86b20de26a4c03300622dd26a3c7f30bed35161eb8d390ec1350e2fb879b10321fca6a0c81b0ea534fe5c083b506f134f6018802d155934ee07e812a9a731c043d04d378ea6206c3ae4d3590321d42699c26115d934c6405875e9a5f03fc0954d2d81de34ae3ec8d29900a1c8a0a6c149029a00a2693c14b028e00a2692c141027e00a2691c68b1a4306a427d47098ef620ac40e47078c1a1bac06b821d0aa61f4c3ec87090e0e1f0c391880309d203ac200861c9a3f029c13e4d1d81fa0b0a68dcd1b061e0c2c46e4d1b92d60c244774d19896212bc24c890e9a2f081c10581f09a2b087c0a181929a2706940d483f0989b101c6264d1198de30f41648c029a1f082410681f098f3118461f4acf959e2b442028c78959f101c2018ace94ff0e841d783ab14fd08ee114823a9a1708cc2bb82b9049934266848d0b16e20b2c5fb4d0d8da209dc19b4d0b85920b545b04d0997da2d941678c109a0f019c682c06b04212a7e024812a806b00d4682802d00622a7a682c035146200dc50f4035805e00d401d8a2099eb341457b840519e93416203840315e9) (q (ReplayFast.packedGroup 6 0x391a776c67d0a1a368a775c1a704213ba629885609dcf069c19b4ee5899e352a1f0c1a907c213f270cc0df1c313aae09e8eaa9dc73adc6844ee180a204a273bc3491ced39362998e4c9dbf069c6d64edd830606041364edb8442327276cc19d0a1e1d7a76bc2150dc602ec7414e798fc639e2769c0bb1da53b5606c8ed3842a3964768cd2b01d51d063a080ea9d933b240d682be9d9f016c1234ec983ea3b241604ecd842e3962765c67d0d513b2631684fa9d8f1b5c3f583009d8b010c0494147828e0bf2761c4291d831eac3ec4ebf819a0d1464e4ebd85fa192c1624ebb819a07aa75cc2ab1ac13ade07e82be9d6b053c2494eb3828a124a758c5511d5f36143534d9b8dca366a756c35f06ba13e2755c63f05dd0f8e1f181b109f939f6305871d0e4a1e944038e7c9d53024c753c01902453a861ed8ea09ca7394c3d44ea58e7a1eba751cdfd01d93a8636886d509fa083421c4827833619fc41381c89d3f060c0934e9d80b616846a24df38a4237ca74dc19d09cd398621584290b3e39841ec4e49833e0c8a38dc71b0f2138de13a805b0dfe1d82088c1111c6d1e7e1848e488dfb1e7c37e4e998fda1e3274bc69504f20cda74ac0431aaa00a2749cd850aa13a4602383749c3b1a2c70e4e8f8286063a746c1a90a6207c2740c2771d013a2e29c85609d13045c0e24e878f8a1f52742c0d901d53a0e2f98ca49d030adc0144e7f834606940144e7d88560e9430f47419a521d0273dc241060539e63fe861c9cef069c65d4e758aaa37ac0b5470783421a143834e738e361fea738c27d053539be32486dc9cdb0f44735c60f085139a631486dc9ccf183c1514e658b8a398e3f687489cc334e43a14e5f807202fa72ec5e504f9396e345852f0d7d329606b860d194939662908e578dca154a72ac121023e00a2729c7bd08fd39462628d7a9c4f1bbc7134e4f80fa03b2726c68b1c9706a470e4e059c0a1872724c21d00fa12ec723c5551bd605a2722c04d06e91c8639787209c8734ac2aa4e419b021c7271fc20f031538f669383029c7703742154e398d2e13fa71bc199038d383e3058e0e9c6b01240674e338f861cd2413c6a90e771cec4134e3183421a141924e2f839237e66fc80ea9c5b0824107818c9c57050c1814d9b9b36154a714c59706e5389e110853d0ac13896110853b0ac1388e0d484fc9c43182c2144e1f8b6a0e6270ec3db09f9386e6a985f69c330f7c0584e179b020a8a70ac8070c3d384e08b81c69c231f6c3b44e0f81b210a2706c29305221092705cd2901d938260e48d7d0aa5381e11184cf0ac5381670085549bab067433e8dd49c07154c700c7db100d37fe40480ec9bfb1e9438e4dfb8c1e0a926fccd290e7137de33e84e69beb0fec5ba4da9841e064a6cdc6a91b0b202c3ea4d7f9b2235a669580ec9ab3109420f83db0a89355603080630421351637f87429a5b34b46c84ce384061fa2652c0eb0c3a2026393880895cf0e142494835885e0e6a419c0d901d920c6084862f058920be00680190255076602481d88e0f141438345a38456168a415c3a91b51208610b8d7e903f00c46ac48199ad2338a409c401194920162038d9a8fbb00cc57347d1813e35121bdc35d06f51f2e1a88d848f130d4c6aa4275845a09d2139c22d04e50e0e1a98382848f08ac1234245845609121ebc35507ad0ad611782b486cb0d441b2436986a20da2224c35708910e061a98380888f0d5c223473d8f121cf23c2c7890f091de63c487788ed71e243b547338f121cca393c7890e4d080e3ee82028f6f1f743db47ad8fba1eb23c3c7dd0f951c963ee87248e631f74398400b8f0e002a3a7c7870e9d1c6e3c3871a8e271e1c38946ff8fa21bfa38cc7d10e31200e40288028f5720143d54767900a1d9a3dac8130f691dc640987708f7b204c3de480b9042207a3e2c8210f891ece41087b28efb20843be47e390561f8a381c82b0e051f0e41587c28f7320ac3dc47a590561e923bdc82b0ef51dce41587728f3f202c3cf471790161c5a3f0c8190fc11bd640c86f48f6320643d846cf90621b3a416c8350d9d20a641686ce8fd320cc36747e7905e1b3a3f1c8290d9d15ae3f1856a8fc31f842b547458fd215aa3a1c7e70ad5080e3a182028e831d04101473d8e8a080a381c73d0405002e381800a8dff1bfc00546fd8dfa002a37cc6f900151bd637a800a9be7085c2a987d51042207c33f86a69be3014469b43d986aa0f62225c357089535461ac8d5086f30d641bc4db786b236da6d9c35f1b65364610e8d909b3b175c6ce4d6f86ba35ba3f5c2370fd5357e1a98d5e8df7165437d4d238a6e348a1bbc35906ed0dce1ac837287e70d741f943ed86ba0fb21f5c35d07d5347611b8d1c88a30d7c228424d8466093268fc2351a3d0afe11b82be858708dc161445986be1162229c35f08a50e661ad8398858f08dc16342c1846e0b02162c237058909f611a827c87370d6c1cd439786b60e5a1c9c35b07250e561ad839487df0d741f743f186ba0fc222bc35f08ad344e1ae8d129bcb0d6c6f24de3862a378a0fac23703e937be0f381269bdb05946f5c7d70e5f204c397473f8e7e080a6f4c1d104211efe3ee87be8eeb204c3ba4de7834e07aa2d9c5b30b5a19ba6a8c5971aa1379603785b507350d9e1a883669bc7191c6f0c143060134360d78d0c9bbf) (ReplayFast.packedGroup 6 0x15c47af4db78b3236da49fc93f12753f9e2b880111a953f762cc80531fb933360188ccc9fcb3d943f84fe38122064a7f0c03100b61c3638680809fbf34d438547018e020d9a3ccc7130f31138623083f709c13f761d98d4a9a5b08746964f61845a161c7b04e998a42284257ece9915f93f6e00f81229fb303f40914fcb875e1f2a3c6c3af0f193d962c58f649d4b3f2c05f471b8e360d92222c6f5088a1f82214cea508513f5e06c821d1fab390c0764fd39c0218727e8c03704753f3e07e82c4883301342cb84189f9b372c3304fcb836e049a7e4c137043612943728fc79bda15423c9c79307b13f1620a8fc38b2e37c27e0c01108a53efe19c834c9f7b02bc2f383f29f77141c4744369807e0da27dcc0fd0251399e06e8e669f6f085c7dacfb10aa5365e6cb811c9f671bac6c88fb19c02187a7d7c70d01053eb607e8da69f5703fc2294fa98bba0faa7d3c06507293e9637286ac9f471bbc29e8efe927f24fc28389389f431a5c0d983369c3f01bc70f4f9f9b9619727cec31106053e6e74c85c29f330bcc68582c29f2f16ac1cb4d058e3234127aac68b09ed138627089f8999b162c11d4c7d8bba0fba223c5e707e10e060238a8e86df0134023805300a2165c1b8836f0b2a111c5478af1172a33ac0158b4108be31f411480f30b0a15b41ab823b0e8e1d343a486f70e221fb41c08f550b3e0ea402e85671eda0e0c37a865302a611d404d84db19993d56015823b0e8e358c0068cc9149e32e42138396870300ac2c2823b0e8e1bdc22f84630ade15b4007800d07e20fbc213838119ca338465c84f3073210bc244821105b230f40c38ce519c232e461e84f309e20e64217842d0912121c10886dd0ab219ac26e4c7d81e615c42c2835717462c0c63e8a9a98c3061c0bb821097ff15040d4854897bb15042a48bc3835213fa535c4dd0c8a135a223cce9088e2d02527c09b0ba62f721c0c59f075201741c043d78ba60f5a3c4c5a11d9d111e2238af08acf167c1d485c4888f111c67545659a821be2223c447151d112616982db14aa29ac162831b064e363c52744478ae215bc2c2856d172a03cc0158011001e0034114823b05b21d1c3a68d630f621c4416982db0aca002402d805d0f120e5c1cc842708ea1124223856709be0fc45e18bdd88020f5a3c4cc2917fa1e245e04bc398622ffc5e1878985e60b0a2b2c7b11a6a1bdc0158011001e00341ab86f50132026c3c482c3058a0b8c7aa83a917ba0e6423a8449088e159426f824707e22f0c1798c3097bb2f741938c609eab277405b807e8f13003c0068bff07e20fbc26f8427088e11d41cc8bfd07521e224f4c5f313d131f6114802b00220b4c16d82d91f2e302c63e8c4705e60b145e6832700b62fa47aa823a9b1f175411d8d8f15c93e5e16982c318153e5620383649df3194477c4d438136174c2008d4307ad3e4e01b803114493e4613b81af06613e3e6a08748889703dc2254f8d8b2200fc11d444b8c4a112a7c5c15d01011c1638287909f130d044bc43698e020da27c3c5770ae217427a8c0411ea1354e008801f019d17d66a985f49f0b0ea47b64f839eca1fea7c0c6570b893dfe04d83d69efb167c2e14e73817e39cc3ac431d863a3dee3b087191e6d3de62bd827c8f1b00cc3c8878d0e261fb4040830d15f93dde2ba86049eeb04dc7798f738eba05927b8cf1d0ec618827b7c4eb08a13db602e80809eab02647aa4f2f82a63cba7b5c00d003204a22f7c5ef0fc13da616082bf0aee006412640bd813202f27b3c70106c93d963a7823a9ec7179c057827c9ec317543f04f5b8bae0f5a4b8cf5b12e13d7e0088d369ebb15d41f74f5b861a269a7acc25907951c36386823a9eaf03741014f558dfe1d327a9c5b500de09327a8c0931e9f005c0674f4d82c202027a5c5951be13d2604d874d0e3202fa7a3c06507313d1604f85d707b1106620c8d369e870ef47a0c59506e53cfe2ee86049e7b011c1bb46fb80a21bea79dc76b10593ce60ad882a9e6f026405f431d863a3cd62ea8ae49e671c5c3a54f3183ca2a7a797c65306313cb61d4859f1e5701741c14f29890236ba793c48107723c962d583989e4703fc0944f21877e0de21e0c3c10b2a0de278fcd2b1df93c76306861c9def12ac77b4f1b8cfe1f8a75dc209041a3aea78cc33f12e522ce10e88b29cd318b473446a98cfe1aa278bc0bb042a072278ac637094e1962789c60d0c3d39ae06e8e6a9e2305140c64e598a0e19f437282171cb20d0c7574ec3843a036476185549e1f06cc34b84fa9d631b947584f0d8de219c2785c21b00fa39d2784c6f11dfd3c1e1118e8b8dde3a2a782c19b0cfe0c8a35fc5390dde180c1a386be9e07193c1824f018dca141c2a94eff8442157a742c21d1d093bf610e85549df718fc09e82f09def04dc31b847c9deb1dd43bf48278a52209a777c74f0e892b6e6c286ac904f0d04413473990061ce2561c5150a1e285a486cd030cae312247ccac3122223e4253890c95872b0c56d8a18954b3bbc48484ad11f5070677a8ef6837f06fc0e08aa49deb12ec77a4ef9829e12526cdc67d1b353bde77b89f1097a23da77bc4a3094a23ea77ac4b90942243a779c6370cb9333e0d181ea99132b544098c89080e333a081c1070206084267accf519353bc625d84b113d53bbe25c84af11e9391e374821b097a))) (q (q (ReplayFast.packedGroup 6 0x32ca86bca89191e0ebc66e50d58b5e0e4a868c56d21a12fbe1688beea1a7276449383411301431e468834311e123e64958509139d07060e088f88577052c15d4cd39d560aac4bf44e19982323c66984e119b5431686290c7094e12744c6495f8972128c4af50ab8b2642aa868c56f0c29433e2c690288147028c0508210a19b003400780e2a197041419482be95bf01a41cb447f8c6e0dfc56f847ea1930aac7554e019c0241a2863c997093626ea862c9c5131e12cc4d94fa5842e3e92861c89b10f6213442f86e10c6e42ba46bc11b11ad39b67368a15096a27ca860c4bd096e26da85cc30d217142fe11a823710fa362442e50b7a16e1cb25f0c4b10a362f8239dc67d0a2a067439d50bd840e0c02852d0230cbd331e09b8637096e0c3c85243d187a2331a85dc52d1e1d42e63708213096e045c7b94fc78dca3f1a7f6c51b022e12c410c807d0a9e37ac3ea81fd1fd942de0ce8702a16b15dc2bd86148e77071c39d8c809ee704d431c8f72a0a71b9408a852120a5422629390888ebf066c19e875e9f8f086c25881190a323f1a859c233046e0bfa858cdcb0cbd414e10985510fae1f54397873720a60592857cf1b0cfe0d0440e86a6a15b230c33e87c5105142ae2d385d0903700c440d8ccc9ffb184c7fe4deb8a36045c2a78c679bd6058a568cc6715a2315a854c0bb1551429e7598fef1c95429608c8f72a147012409250a186be0d6c2464b838b9e19d2363c6850342139a331cb8307462dea0b5c11902d5197e33186c70cbd427e25989b6a13b06a422b509b835207b284cc0e30421425e10b88a4a12b14cc27e5093823611ba3ccc7990a9d42461a486baa11f102456c508d99ba323c1d08cb29fdb1cdc7f64e5381ba04f4729508b8cfa0674844c6a70e76071a843c5230d59394e1bf863f1ca5421609b8162a10714dc7114f739ee61972840c1151f4941fe3748554a0fb1f5c83dc7b508dd37b600f801901c535f66be854e97c337b42a74bd997c20ebc5ec5051829e0c127d2c34320a13a4e7498fa495b71ba456d5079827a11f256dc5211d9a0d0c56d4dd99bb2154a804d009174541de5fe8b948f3335f40e4407f80ba3cb43cc807e83ef07dc5244a27944e2bb41d78ad6a0eb04540b24e539ca610aa839c44108f941c62608eb4a017402c64b46f9826a405a33bc6770df141be6d98da0a0db1bac2aa506b8a162722834c6eb0a992ce659c8b84a0cf37941e350658eea0bc256fc201085529ce56f8a7296e70ebc1d48b72a0c7290c5ba83af17213ebe0188faea0c30414108505f836606ac22b475d82d21d7432e505d829e0c0a82dc4c30ce9416600c80928c47188c3f04f67807e3d9a65bc3a3196d415e69580e6a0ab081c24950419836296c1d18c249a0b0e9c65a479b820a410205ec0371a0a02f20fbca3b05a629520e6c79b07b1072e0e581f7039905ae33188170e62059e0b581f902cd376e0cd811b1bb5414e0fe81c6a0a314847668d7d039937ce3728df2a09f0c2c455504d91da0c3c4eb4905894e12cc482504b882e0dd27e6c6e91f99412629986b8a08f2e345ba83ad1485411647789d3096226ea6c4c1b30671020e6c480829527100c5554a7f823212dc5a34a73952629fc539504380da12241cc504186520b124e5c9b9139614344ec4aa59cda2a9281fc21b207d1e7e09a879ea07f12f431c8f9f8dd23e7c2aa503d823222d281dc6e10cb940e6374821b097a155281bc5010d711d863888760a06b1d5c3a98d5e9ff7003c7fd4eb3898a3aca819c02f147d40c66f68554a05f0dfc23f502d823205927e6c4b91f9a1552815c7170ea940a6019807f204f36243e550259b961552811c81110012b2656483f9158d2b461fd8ad09ff7005c0494fdf9fbe01fa7f7c065072d3e6e7cd83649eeb203432e41d98466076273ac4ab1ee915fe10d8e74857715fc15d4f9d8a063fba6cdc5071b353c2e25d8f0a9ee318347b84df3867e37ca6e7c105200524466e789109de308747fd4ac38a122b0a736c4bd1de1375606e8e6c9187143c6ea414b8296230a7c9c1431f393c1601f8f929dd30d0478246bf8d1a1afa746c2211dd10f8629a83e09ca308847464e1d8a663872725c2231ca1201629a8e4a86a30d4440247dd86a21f72810c59f0b422ef27e5c5891f9509ce04c85d504e5407e0f3812aa03b0014095501b87be037c21b4eb58ca23ad280cc5a70b521b7280bc63905dd40562a98ec10855404e37585f315b63b32808c2210ab9403e16c8a48889b1a3c226500d80da0e52803c20b040e07b2226c1a9089a14d427d4b5f80d20842461c2490605228645084ad0976228a450c8a10962230a58bcb5f162e0b3c5864b5f85b60b445af5005a01a401480383a9192540168028a70a01b40348028a6ca01b401c63f500b99720e846744bfd96820b4c6014b3997fa0b4c59c500998160b4c5a65007875e0e8c65a500595160e8453e50039cd20b127f5c4a31fd5346668c811b022a239268cc8d10232247a488cd191222346424f8a18a0030aac16f4fff8bce02bc29f853707e13ff630885829d4314b41ed8ea10ac2081410484fd0db210e27fdc0d71da236427fcc0d90c1610aa7fbc0ad09e60fc27fac6d50db21ae27f9c6ed0cd93fc63058fb29fdf12646eb8e870a9d3fb610b81c68393085c0e44feb8dd23bca7f4c4531ebf) (ReplayFast.packedGroup 6 0x10c0c08092a36301048d851b5803236aa8d9c6f71e5946c605280ce813b1d6c04e8275033e1bd28b7c53f22dd0f662e983d88f1b168402d878b0f1a34d4767517b81ba45ea8d7cf63087146b632386dca3571f8c34f861c888f02bc2234a4780de291a5b9c2230ab92906683824c8cc729045b98662948f16d41cb4a41948e28fc1d08a40967340241d28b38a353193424951a79cd20b02313c62b0c4e1b72384c709190146966b786950bce0cda8d1c67d0a1a1a8a757c6e50a3219fc757854c9bf703746fd51a18b2617428cfc6430c82160a885c6bb0bf6442a8cec60b0c39466e32383151e19466618a8e2a95cf0e14573820f08750bbe15682eea32f1bac77e51958dce3bf43eb87d91022200c32c86cd0c3d464e01083f0a3231914249444f889e13fa8c7c6f1099a156a8c6c5951a95462e2ee83f2a1ab0e4c86a91898b621b728c3cf19133146166cf81eca307108420e91818b2e352a8bfc5991a95459e267855c99e3118467850e984aa459a852c5c1214a23ea799c6e313b511fe110853b08fe15724e5c60d11f526fe1888d1492f70cfc4bc447f8a7645bc066853b044206dc1fa8ebf08fe0cec4bd447f83e6060c68782210ac21b5436984cf098a11fc688843b1d6e387c7c9497b95e231bc140829305162f8c6758b95006e27cc7998f3692ef170430691711e2911fe26784c509a2125c1108e5103e2068c229897713b626644e589b108fe271a4bbc977223a26ec8bf89cc92ef46044e5897712f626fa4bbc5c10dc211fc4bb894f0c1a43a24bdc9b312f6143419f8c7aa3033c644c6899122ff143463d517d8c1a0a943b188fb8dce23ea8bdc60f1cd6457c1524f3b8c1e3cec152447f8c161b9c2e0861f1002201c3de847ea2f31b4c7124dc78286062a4e5cdc7139633ba8bbc26b04d2062a23fc7ad08fd45d62d585d0969b2d3465551738a7640428b8d0230c3d45be1a5916d8c061b028b5c05106e945a62f183eaa25f1b9c897516784ae062a8b2c2550609458e1888de0a2c3399c735915f8f5a1da28aec22322b713448acc6f10ac53ede3758fb6a2af165c20a8604a22b0d6c8ab491d923a25dc1a089b0a1db1bac37289d8a107408c32c4ba18b222e825dec5eb1779417637490ec9dbf086488a46f9861a1be271dc60f1c7527ce2c78fd093e31a2c84149eb8ca241721f0c69307c10d261a48ede889300dc224444586ae11124f2c9e513d627cc24c89f0a26b44d483651578b5e160a8aacc3b1582101c60d4c678436319a4f7c405158127ae4f284af13dd27964f389eb094627928a9ccb518fe0e946494cb5873e0eac65a45a78b4e18528a8c3851d69450e6e2846b08ba2d0a571c3f715c5144e289851f14212d366788465169941a68a18b0e9fa7335465883a9150d380e3758fd320d12f863758e030c39299e10b811717c1242653389089eb7027c7ad4a9188c22a427efc05b1fbd453e02f8d44a29b11745cb514b8b16340a5d0c58d0b122e828a4c58b0b1e1644654514797260fe45c351459846119461f4a3b947629ec2328a90a28711945cb49ef893a27ba8a0c4dd09aa051424a4fb58dd63ed261ccc1b14b60ebc61c49e393ba278c25789e097b32f645264b6794ca31ac1d78c4e961b2c340ad8b66a27f10b46b8513d9a4a064a89dc45d1521020e3e58033010544e66568cfb08ba33ca882c62f220944de01d8a32977b16346c5490580ba016c5de48f7920a23da89ac6eb1f611e6610b8798a26713246bd50c18a1227e2822c30d1ee539b682290c11cd944c60818452a25f41b42e08fb091f7170430f48f791ee23ec4f5849f13e144b62c88f669cdb23ac25788e4954b39b455288ea9c0b1bac7024911922226ec86088e49d13084c744512b87f630aa812cbc30a813fae37484a3204a3faa890d12111813826105820f01623492646c5e104fa436c05382108ef318e418582ab105a1de43c28c89a02e07f41914ad5843a3822409cad51912204c2048405191944a619f89749b0b36146404e098176147c704512786862302892c8311df1448e02f82469c27149c7095121914a0d044565053861e12f482946a98be61aa22afc2070abd447e1c2849492570cf419f892a9c4714c4711511d867e260a395c72b0fe1446e02080ce8e770d0c39d5119898a063a88bc2db1681445610988a4a22717643025111861625b25f5c50712452d8e4ae833f12912c6e58d8beb05a62d8a887c1a7068a0cd2886c33f1301442e3008582a213202c3515057a0ae154a883c30f11c144160848456a20714bc35c5101917e0c3c44f50ff992e43f665c83a3151d413e82788bea0ab41542b150fb8082024a87cc2050ac143de1108562a1eb25342f9895c9cdb054c5528e6d097e12dc4f350f38026008406750f1871201c27a7c00d1e9d43be1038302854f0374153479983361e62876c6e113a943ae19e898292e70cf44b9506182024182874c6371e36203478a50db8156436a873c92512fe0d044ea50e598060b3c5ca50e381fe0492632cacd18ca0fec62850e18b5e0e6a86fc509139932ce5448cb30752337286ec5f3134d299e53383ab07622982533cc55075a29a2487c34313b5242663a8c51075e299a47dc4b70956279247bc8f511ee127447d4905920a12a425f84b5141d241648289090936243a86dc5e104f943665448c8f0746)) (q (ReplayFast.packedGroup 6 0x66c3e2873d165a0c6c0db869b0a2a430a59ac7d1110e32bc1098845166a21ec0a29266966b11ec44986e10c0e49841af835d10be38e459a887e995f219c1af835d10be38e443f819d08f6224c37092610c0e20b43e888870f8a1cf4596887b166b42b443b4b2d825e0d6c1af8ef924ce216409a884490cf0d741af867f24951f46303847b11261b84930835d06be085c29087d10aa21f4c3ed87e91e36492a303c85506b60d74303860f086a21ca3e8d25b094612f4433887b24aa21123e2c85501ae20f223dc47b110e085c372835d06be21dc3e28e3910be1f260cd83410cfe49623e2c87708f6221c2908217036e1a6c0138359002a0d6c1af887f0a8a1f1443d8ef90c8a41fc42c90a1108a049409a8497098e045c59a8b2d10ce0e8c6f547c58a42085c372849911863a1c2a8447ba4de222c927887b10ee1f1443f847b10791f16378852d1d5911ee28a867d033a085442a80d70c1a1b8c93783f506b60d741af88c3088242b43e487c524ca1cfc3b387ab068211ec6ca8ff90fa232ba937c86f1116215476b883ca4db14bc7aa4a6b89ae29ac24a526b86b20d74211881310dd49a610e8be0a4cf0d6c1af84c5091d3d561ae835f1ea949963e1881d1b45498e0a2848ea4c30d6c1af86390c6e216477c887aa4bf491c43f525d8cf213fa92dc4ad10ed496608d9088a4af14c4923512f897244ba92ac35b06be494e0a284c9091d49462669212a49f191426190a0a49b140c43b4d2d817634b2925c85f0cfa38e443f52498416081c0f750f984461582756d0f91d59491e0d48eaca48b3a147208e66a4870c4c64452418c5611427b9c4b71ee548fe722916b03d93a3e18a8e8ea47b17cc5f0523b843e3baa84dc21f213548e661e8b9505aa31ba91bc4b9095a26ea84fd09f13a548d65bf8c2305b22cc2919c011001e075c0da5231a40a2c3c1688b608d671acc35786dca45f0d146f3522d860616c43288f46a457085c2848dd8a4532d042328cd89273141428f85171271489e37684d70ce917662ec85db0db942660519098a0a70d0c82947018b221c022b3c4b10acd489616a8c768acf14642b352238da218c2910cc4f080a2b2a90fc6470dda19d290ec1e5202130ae1fc8c2aa2931bc487b4ba192d20c2447643e981be0fa25bdd14917422df42c38b7a8e0300fc380521b91e20cfc46f521998ee2c942358c58930b0d0c4c24ce78afa2be2576cce715d9485e3228490a42b268c257899c9f37088c2b145898b1216847cd52138dde14e42ad517f81823f6a79fc0fb22fd0fa61f484388823104479f521190622d521b7c37506de0dca83fc1450c8a132c2484e9b8d023a6a6c9c2170a12154a351c21d20fd186e3518d930c354146328905095fb0ebc57e8fcaa41f13ac8824f7b9ef63cd277ac33f05563ae477a8eaa9f0316847c04f4d80b63d32221c05d06ae1bdc37a84431e5948362f184f107e1482e3138456a41313cc0e98542a40f36dc83b5205a40a0b4c16d8bf6a40b2c941678b18a407134c1bb4fe38446050c1888fe2a333191c8cc5201893a1982892c215017632926b2c60d1aca36527c1d12516a91fee7c186f88e9f17dc3a787faa3ff24ac48b51fd882e37c26f4c57b08ad122e2b8860483f7122c1cd40ef800a04a409581711bd103a607481fb01dd47ee09a873c8f67154423987b30fa93a8e06c8ea31ff113a62a98e8709d11aa637186a8823b0cfc08e4e1783f6385c3fe51f98c8e19d28fbc4bb0aa947d63068fb18dd63ec48cb44ed89da11428f9d145163d47b68f68af0a3e3441477c51ef877e3a426fac86f10d600a25c3cdf5170d43468689112a3db325c2038cea99cf324c2038ce6a3d717741f851e991c60c244b151e78b8e172c2c1517f8dae0cd28a7cac12256306a7b3c41d23161092749c58d0b12340a731c58917452e4e2038b928afb117457945738afa15cc3024e538aea15bc2e84c898c8e0c023bfc6d90669159673f81ea86ef02440c8405380a616641bb42458aca09123bccf350eb61d1c4f945f58b1e17d44f9472b800a010c80e812903a62aea394c60f1ca51be62ea85f68d4b08b404c86f48b87014c8bf459d8456453a2b3c6e51d2511a62cb8f3e85db16441d68f6685bb162c6668e630acd047618582ab0c7219fc3708c890ede203440e900105ba40ec32d86a70d4a11a42c382ed0efe3ba4191819f0ef2185c2ce803b04761d343a487290fda047425f85c285db19fc37082ab0616322440e86a50d4e140431c880d0cb6161c3b79001207611a424b82dd00761dd417686f9202e168409c87790c2e1cac4db8b7311d91cae23485210972047439585c299131dcc3bd8c88a3cb06a4110853103dd42de03e81629d37143c74d4e338a1e3b647198dd68f771f143dd4165a16e05928f1c0cd084947862d58392a3bf1bbc297855aa39b14bc09641b1836247328eec14523b7087c0c651d981220f328ebcb55220a1e828eac2670799474e1418fa0a3a30d3471c8f0f07b615228e7c1b30d2e0cd2573c6d50da62b9a4f4c9ed13d227728e6c1ad0051472e106842f09fd464e8c98582a39310d421b86db041e12528e3c20d09fd38e60d98e38a38b1a3c3498582a38701446a551c1802600940924fdb801e3f6a8dfc6f10ab546f6377855aa37719143364adf885e2b7a3a7c74f13e546e603283bb236f) (ReplayFast.packedGroup 6 0x296642e819b1091072642881c901ae20ea0e4c2430392180c424888910d61bac56a883a8393090c1188235053602cc0e485010d8107260e48849046e08cc82882170e0604bc17e831110f204dc42041c98e6a072442442e790a2035c11b8233156a2af4173874094a3220c4288231046a20ec424888901ae08543758d950ed2360439287fd01d637ac78e47638c1a1bac6ca87630c39090e44b8c7510a208dc1188235107622243068a590486065c198885d03360684424887d14a20a6c72885eb1b8a220a121cc7514b2222437188510c1a20ec06b8e9b046e08cc121885720a23a1c1888879111e210431b813719c5090e63a8a5911121b8c41d8e9b04d2099c121884906863ab692c887484871b8c74d883910a208c411a8c7f14a2217414d833f0bd6090c3c088031e39296641d8a59043221244208c7f06220c5c42e8857023a223a74dc6790cfa19fc85f4c75846e08c46844bf585d6080a5e8c2210a7609c2528c6e310a202cc0668e8310d50c961918c75064909c637885608487214411b8231044e08cc11a82ab17a22d6c5d58bf5064629441388243199a00c404e87469d0f08dc119831308f537de01c8f369bd717ac059829a98eb09c42d14bd797ae21025f8c5b904d92f5e2588874864308c41198c74863f08dc119823517e22f5c5d982e9863e0c8417382e919c537765ae8b65059a2c2a6e2cbe10a3221d26cbd05109b535ce29d8d0e9a870efc1364d238f76375a657c237046a0d1c6e94c7f846e08d41a2841a98eb0c5c2e7826c98d348145b84a5d83662972356c21b09621552355c6ad0d8a1aaa1bfc37f0f4a1ee421586cd205d317615b8338987f07940528e34984f16842c585c4966b1b6c36a866c86cf00f40798d9706cd11166e28445004d2cb614881ee94fb436459a8b2d073e29f260bc0cf1c6a01047884b8385020ce22d2ccd90c4a300a2cec5a50b392cd65388b2d874e0eb463f4ad988ce116c64c4a698a1e149c28d8a1a94c3085c10a88ba94bb08dc11a86970671296610a883a92ef085c28f80bb20ad226e27f84f90d161522449c5930c09222e4458a6107523152445c3a3074229a2443c3a9182d21fe52c83a114b921561d183af184d13de76384f68c7f18fc42a487b8a361d7a437c60d10dd21de06c8fd490e71bc42668b8290df090415248678c8e0c0a2a8c6e50aa10d3e019834e82cb045c0b2485f8c720c2c81d447d888211f40fe8df690b31b5c35e46778cee020242ac44120f1213610d9030908b1b9c4bb483d843a35a241bc3411bb920a688487d48fa3308c22e8c3e8f8b087c0f5820b031d1e3618b92028e0f088c383471f87f631a2383c6ef0ac5181e05d8ef08baf191c33844df99ce2b6223dc64705fd108e69a813c8837069c19843d198ba0e8463a43698b220da21afc2db168d0d76148842286b31e347e5434fa04e02020e2c6d70da219c209ec5a52245009e5a3846519d9008e337801d8dae1aea00ac13d11360d641ae81c5002a180c20d4015803a221c1a7813d1136008c00a8e27019d007609e889b038a3d5443f834f0166222c42a883d004e007401180151de214142848df5019a21320e2c34f0166222c41e88550a0207147788886869f20f409e889b069e221c1af83d10a7214f42eb43d186be04f444d834f110e20f41e8886f0176389c42643d1a4d604f4301889a86bf04f444d834f110e0714935860306be0d3c443813d113649b443f886f0a1621da1afc34f110e2bac0e2c13d113649b443f8855107a035c280853d109a21dc10a819d01d61c7c39b811b03890d3e445883d10aa0f442808ef1107a04f444d835f069e21fc69185330bad0d3e41e888b043a2154306850117c211ec6c8813d1f66161c6a187d31b0218842d08d950baa1f0c44d8837069e137c1fa853f1a9221343408d7289bf137c42a888b107a14046c887d31b023654137854b027a226c43785430e0e39dc42f45d790de02ec42643d1911604f444d8f5524d621fc2f5924d07a111ee41e821d11161bac42a860d01ae04f444d8837004e0074011834f002a14045f08d911f6640543e987d90b0e167c6c087a50f8634a46ca8e2101da02642eb8401005a35246fa85f70a7e14cc3f9884d10fe21dc2218e9a888b125c8a1435b843a03aa09ec44506b6221c09e884d0a02141c92f444588f617ac1ad88870dca215422286068efb02cc075444586b6221c3728867107a08742a987d510161a9c3ec88031a521f4c6c0885501ae11ec09e884d106e009c00e802306b200541af888b0c1a17cc2f885ed1de2365430f91ab01da18846fa80990b424984016805b0a6a2bf479b887f1932111438a4607a4d602cc303883c88f711ec445460781ae15ce10e8ed10aa511ee1ad888708f614041e8447b86b6221c09e884d248e21fc28383d190aa1834934883c86b704f4426835906ba0d6c29d80cd08390d6e1ad869b10de15cc44586e310aa0d641ae8c9501663a0c41e435b827a213423d887710de495c43f869b06b60d741af888b0ae617cc1e88873239221ec2208cd688f711fc4228219107904f609e8215107904f659a847b11261b84433926f0c0e49843e8888710521df477482a9105a066c3e2835d06be1cf4596887b026e04f44228859195e21fc29684f70dae458a657c47b1126498437088670c0e1f44443882d166a)))) (q (q (ReplayFast.packedGroup 6 0x1d1c3a687491a6a1c443f6878905c63cba1e9c237046208cc11a865517d2340c54d8c0b17460f4c5e643d58dce214406b8237046208d42e0917d17d2340c54d8c0b1746196c1e9c58f0baa016c2d142eb9112125c428860d0dce0bac8b8865e85d71b9c329887505d60f4c26784c9110621e410e8fea87a7194c11b8233063221048288219198e21e21c1d05106310bae44788630b8222220dcc3db0841027e375861e80bf035c6bf400190a222247b6805f1076000410e80d70dd618343d787a50ed61c9c3e987fd1b2a0a9407680eb232e154c78e861f00b600b420485d50b0e0ec42fb87f30ff21d6c69a87110e323cd43c480811e6e066c8fd40019112017c41d88711eda087442886eb0c1a383c7fc809f1baa00045f08e0509c6139423c400190a214ac1e983d506aa035c11380011b2235fc7788ff10fa600b402e85870b3e1f0c2fb8d490fe61a0404e844309cd0006428852b043a142427184e500023a140dc8d290fb241b2000c355043a214406b86eb0c1a072419d800123ea41b443b85870fa600b402e8d810ef61f8c7bd8325054900061be86eb10a2183411b8233092e000430f8d67100e1ff431984771eae360409782eb054900062c3859f074a1d643f987f90fea1bdc38c87ed1e6e171400084a3070514ae1ea821d01ae1bac3068d95248a1da46c087db0e4a1ff42a98d9301da3c7430f802d0b0e39ca23cc49706fa2144306823704663dc430e8e79100e18cc23b8f57025e0bae17583050926216a0dcc21d10a2035c375860d1d0a1d0438e8e7d08f236043f182a505d63e2a04fc83b1112017c4388e0f1eda2144375860d03721da44038d951e3a187c2c3809f07fa100477843d98a3e181a0dcc85110e2087406b872501d603b437587db0aa6465c7078ff901360ffc1d3863b08f2126410181b90a561f3c6b183d91e8a1d8a31dc0d70c1a18ec3fe8d811b2a0a947a28d5b1abd18ee3068f1d0c3e0f646ad8f2c813f3d146b18d4680bf20ec7b68889043a1bac428805f194a035c306861d100e1c94076802d0ffa36043d681c90676366c7028dff0f2a21c202fc87110a2035c02f85211afe183476687d31b020a9402d877b043a1bac3ed85f103920cec80a83531d361fa4657819b0649017e428860d043a37fc06b86eb10e21e4c70a885101ae183410e8dff0f261da41528d950bda17c4375805f0f5e1c9c07680eb00b620e4780405f90a2035c306821d1bfe1e4c3b482a51b2a17b42f886eb044e383c7fc8355013e017c3ce83a91e023a14778871d0a0e1a743f18e610c7a18ec7c5479d90a21da46ca8e0f013e0d547fc80d70c1a0a942d085ed0be208746ff86eb044e21dc6bf83a50a0e1a747a28e610fd21e7431a8d4e9e031e0c0e4833b10a2089c0168f7b1e6e19fc38a87e9013a0c923c9c5ed043a1f6c39287ad1e0203b4075802d1c1e026c3c94f6d91063db442490811112072419d8025003600840099057112e1b8c4388df50be646743ff880b210e21d2840cf6d2102212283cc4ab0c6e0c3c81d4f2f8b8a3cbc0404f6d836e41e2657c85d14ba32bc43e8e59112d1e567358e3b1cce37ec1d38f450f461e7438987951eda12946af50818696072283cc2e7046e08c483b5057846e0094118801308fe04a483b503f9a4a06325afc06d16bd40d673f81eca063087c6dc81eaa05f0b14684502d81c200a26bfc21d1afd12362468eb50c920b0a813c20900c235ea153c60f054d3b2e37185f31d95404e36d86d50cdd37fe28e923c91f7086403e8dff11f53ff61a581f29fc701447914f8ba06a04f2017c02f1f153f562d791889a47348c31f4015802a479a7d1c01522153d5600a91929e2b00548e241b1802a06c22b2c0150ac939fe00a8e7e9dd300548cf4e3d802a38f2768c0152279382600a8e089d0300547404e95802a3ff272ac0151ca93a0e00a8e9483b300540ec4d8d802a36326bbc0151aed349e00a8d269a4b0054692414d802a0532014c0150051160e00a85829cc7088c8b34e5b8b823c52709c4b1205937ae08d8874853b08dc119829d10ad37661a28122825b04b41a646a78a321a9a121c243083d05ae25b816a9b8b1b8c741487b842e21ea671c33b2461160610d91f685df04e417742bb8b020aea394c4a10e5131760d58c5c83f716c40fd44ed8c5613b263ac4cf1fc52f5e3459094975716447314469881a11a2227c4d1233506b60d6844e87d318441f444498b16112255ec2171bb12ad628a908a82d70c3c0b54a518426384a15dc64b057521ae109908080ff0ea403f477d8a3a404a289c5250a250c8607090f0863f0c3c81f4243884a14d41f941c99112090c41d81c9063e3e8c441877d10d621d425784ad111e218c048832090d72f5c441431f9076125c3be831f11051df610e88510c1a035c1188235232e38143ec85eb1a521df414d431f8392389c12141c983922122173c025002604aa0e4c1c910750a7e3778e5a83930a7c12181c9046e08d46e98a5911120b9c14a90f30a721b02173c215048621441188235053617ac301886b224a02ec37382e7111e3a1c42b41c99092072414fc237046a090c6e9833d10b90a766e688408393072442b8237046a090c6e9885d046e08cc14e82ab17550a76528885111060a7c14e8ab511121bac18f4ab5842e21220e4c883046e08d41218dd30392) (q (ReplayFast.packedGroup 6 0x24ac4c2414d829a12426a2c5191351350625688e49a6702ac13e4cfb8c6e480234ec4ad09721a724efc6e51052154a47fc51d0a2e26f2479c8f3094212ec47f48f393be23ca326c64d0db9334683082be995f0cac1604ca5815a0fb25fac1a917e90f4e37490b107a51efe3df863e97eb1b740d38bf4959731b45658407189d28167ea8bac936301448c14333836213e2058c20b0162349a0d5c3370356215c19940dd81ba3cea49cc52112591ca64cc89b112da271c394895c926f0f5450289fb0a1e24da1eac93907a90ad607b82b4970f2e1c55649ef93de30da626c0492039250e2818942982701b40a2839a977b2e045c683a71485277e25289de9763017402d8bb08b3b0d4c2ce4ac9977a2b22451cb5f114608425dec40118992afe6098abf080e303a51ad1a9049925c64718a3512e121d643a8b409447193c6f0415f82be288a514c0512301198637386608d2316445de8ba486730ce43488a2898ff24a4185891498cf06744be4c5f8db61b543384c558d221a5400a4c4b8d220ce22f4c6d70bd130365f48f5b19a12fae2908bea8bd317a43274c0b8202215a602c6971b112fd62ec869897db0f7c21c4bcfa4221e825d6cb5f07312e0e00f80e296c3013c697889a96af1b5c1958300969713248ee4b47873229ca010c1f500412cde4da899d0a0a26da236c46d0ecd14ae29588ea8c9b39bc326858292ef07fc4bb487990f2274a597c63906163e7a41cc8391735159e10d8566964f14344e44af3932601f447549cf8a0614644e74aa18436227a514c6950b05287e4868cfa82bf2a8450f815f145128e62328af28207040c6d54a239542288a51ac30d12c508960f08559044928ce7ea8396874728cc5978a3907462cda519ca33075e0e8451a4a3394660ea4593464f8c9e192c2c145e38bc61b725a1c4b720752c6663385808cab19544c94b158cce19ac36e4b0d92c20c2c4cb4b07814e038a57cc21f03d5298e5318c55074a312a531c39f0756317a4c7c17102fa0842445c88b131e312a52ec75119292966323866e9137226c2a14a458422349c5204a0f8dda1aea506c20d041207ba505c6d70da219ba503c1df03aa08424c7cc5f075e298a49acc5b14ca0e8c62749339dd23632453cd252475228e2448394913b1a4419a418582ea061410848979cfe0842447c0fd00512226444811902362272444c8a3022a229a441cd770d7121f66928d3290f30c2c4b3487785b22e6a43ac2d9172921c643383030b521742350c6a119d5218e2e985f4839b174c0e6485d815a02a455d485b86520cb414d48579cd20b0a428c229045608b45a8827f174d21261678c049083178c1f9483b9e2a13f241ccb4705a6301a3fcc7f505b20b2c58a47f5963a0b4c5f641af835e1f3e0d5802882f301240b6817901461f3c06781cf1aa91fce05683f08823164c20847eda2a642323f4c2091c7d1a4e0a1821087cb0f9434991c708791f3e00080a300923954067479d8a4e32023cac5270d551e4e111814522311e0e6e689eb08a91e0600f8128829312446d0814902511d9e5a58b4308c22cc23b1c0ab042105763b1876702c205745834767947a057c5184763961a29123acc21f200e063a3a4cb5f072d1d0637884c323751a762508a0e8d031d243f68f7c8cb706749154655931e1294470463d8b92160a31dc1e71d3d188e203912c8c0f11741d687008bf303f480f45f7801a3a9a2d1c04301223f622b5c5ab0735108e21187468a570c244b344e78086048a272cb83069900be02d802e80b3016433b44a7894e2832246c9a7061e238a23cc479091a2812271cd8711fe12c44fb448d941614344fd447988f214642818a0688fb04dc426447993fe141c4fc43d587aa146c86043d5926a140c49943d3895e3722191c4570d0e1af2173c6ef0d1a3f52157c2c506090a761ba8373001a15b41cb42278a763c220dcc0cd03e50686412878710461ef423e40258bf217fc7744021891a0524247401b83ea38e2000c889053a072411b82af00021b8c42b889705560d2c42482e71bd62c62000c2af0392214414882930c1a089c14e883b000208dc012801b0042004c42b82ab034237d40dc834b112e17cc60641b98636214406b81c906760d3452c88490dda085405d83231c5e19e481b41a185560c6c0e481a106961bb452c884905d6085443e868506450686155831b03920d3444b867f07a60c8c0d081b910f90c8e42880d703920cec19187830f021e143b3862117ea20b21e9c21d0432220c23f8840837314d40dc42af83920abc1a3885c85d71a2c82442af912e0abc42e42b18dc617cc78e42af94ba31fc157887d033a2122157cc7f0dc620ec0e4833b1d36212410a8eac844f089c44742ad8e2a3cda14ec2271d0e223a118c6450ce1089e113830706160c3c14e422790a220ec06b81c9187a099c134829305220bac444860d0dce20e4547822719f2187c81182ae844f1b9c428860d046e089c11982350b7a17042dd82310caa2f9457c8cfb180e2f2c02d82ac855f1b9c428860d01ae0f541e9865b0b7a16ec54782318462016c157423190a208dc1188227046608d45d48bad16a62f3c15285d5199a1d9c3a386230d9d0abe11b8231044e08d423b8b6115662e945ab82ad805a02642ea82b10f120ab41578d4485631d5c6a086ff056215aa23bcccd0062) (ReplayFast.packedGroup 6 0xc14861848b07ea2e9c6a2c937183b313c3808b6a974f314c671823b225a1d1c3a68d350e323394570897b15223cdc5a8c789174d1fae171839d03e6136482880fd181204a43f58ef9001e00ac1c28f6723160ffc4ce8b5118a63394671823b12f630745484ad99a8a145c28189a08a5327b44968ad90a52329a884cd270609441e14990f3851e3f62868c48120bd42fe147829320d73a7c7ec4cf1981231a2676c68b2481338e5d5858b1955329e8608b7098a72e7c85f8b7e96df189c6d74ad996de1c046294a9199e232aa3f9c7f3194d25ee5488a7a8fd71fac690493792f626f23f9cad919da3282233c29320d60a3c3f9846719c62dfa289c3d50a2624da835cc7708ce316267bc14509221936369864c99df1e8448843239bbe0c8a653ccf7194e11746774d45a0d6268a4a0c9370a1614944a04bf5a1a22fd2593c5171a8913e60d484f8928b2c9c4ea450d928a14344a050f18d1a469a873c1f1034a3952604cc092209430e0f98c9d1f9d302e68e8c0b0319129e25389e498133e844184849981231ea230c2cf109211845fd50c1a25a313a85fc461172d42ce16090b5234d42b624590ad0a8d30265cf82cf1811301e63b87f3980e0b3c5cd464d8dae1b6c32645dd8bba1fca858d0610585129e34e84a6a15b3e84162509987ea47ac2a183fe9fb331bc88b8b9494f338446fd4a2d92b60c3c46c41df83be075484c4a238ada15d42bb8fcf144528965168a790812289278acfd9206113fe78a84fea143079c6e04aa9a222276a51cca39155142564b2830b137528e651c8ae0a12708345024fa99f520ffa1f0c3e1089a160a5fbcb25059a2fda846c0a7131d422e1118dc6a10f35dc35d474996be08443a480df005142065af8211014e00a282dcd2500e140963278e2a9fb3031c0608d699a4a36c23b1c0a70ec5335e06480c31a49221e07e900290ff191482d432986520bf242ac88710aa21fa232ccd708ca2cfa6a4ca5f075a308a636c01901c64182631c6431fb12586470830912c1315e1c3838d09ad310e03e821d1ad21602414c6e5105215422f2c32f0bc930be8e7854087f3313c63183f918d929d62038a74983f449c4524a57a20e265a443cc1f110e295a610c0a907e102c610780b0959f02a41084ac791d60c3c4e94a159dce3e848b44483959e2b1c62b840918a50ff6241902487ef0fdc1fe840314290fde6108c4307ee30ba32ac80d0cb1128632a8d490976128447350699aa6428a60ecf8f0f11306606380c117e50ff660e83fd1831310605180ce8fa31f44620505f8c4e114282bca5505962922784cf0921ce12bc7b8504b84f2160a824ce411bf530ae6158c1aa06f0b1463445e58bca1a62811c05120393de67bc8c4094db0ec45364da9841236a280fc5ab17593f96327830283f70bfc0fd82fc9fb319141cc4f8b89e21f927c4c05123193df63068e049ef348945cd4901a0c20b12479c90111e527be4f78c1a9eef3a5421a494394d214644a14f73a25226a27b8c92913060d044ed4f6d93320d0c48c4901873a24027abc34d1e8a1512740cf0f1d013c2648f8f891379264678483988a0f26644c9850713213d166028281239d2bae4bf833f13a92b8e8348b7e87ff2bac57183fe9e77176444945138a2624ea797cf2f1e76127425588e49e7723bc24f89ba9e5f271447384b71365348e4b389c91382348c4bf48d38236046446943eb8bbe3d541c383ea99c70b3c5fd4c6999c631a278ec9a90686246a784c7e51fa92b8e2028ae29e030e1c1ee8582894b082c25241e183c2075c1084edf9e2a13ea2f4c6db0bd13b2e8f884d89d5f0b1485a90029b8741840144767800a04a2236cdc308da1d9a756c6f123f139962c58e6504750fae2ef83ea9d4f30b477c4e9b8bbe0fc2740cd2106992e4e76f8e80955b2dd45c98aac9d0f3a1c5c645e38dda19ba2efc5df0bc5059e08a8166990f04f465c4b5196a244b45dc4ad799920fec57843ff95ae0ffc6434c27992e44b45ca49e19fca309a479c8f313c13a1e8968c8e9d0b10dc21a8209041e3232740c11515692d162b68f7695eb1bb435e41bb95ea06ec5a24d478a6e07ca163c32d1ef20b1a480c8f31a8e2402498c51b0a3224c273ec6d70da219b2739c447239e3d8a737c43b0db61b643188e9499db11846764e5b9d2a10ea245c57b0915129610381ea88fb129423e4e3f8a4e424a157c143055d068628681a086cf11941b346a78dca1a9a709c21b1c2515a637085688acb07242b24e3d8b1e1be2719c5111d9538be3738e5a995f18b46574c3f809a412a1f2c61107c9104e2098c3e83f701b40fd41ad8d1e06b270ac0010051059610981648c371b8c30d4245845609122b4c30d1ee5110e2b48442813b08b404e4df5867a38ca6f5c33f1d5d375610f91849b9308dc7404d9b85b62c7a52ec3f514b9364e6c18cde985730ac61d4d89a42a269a43ac8751879356e6ad89d49b0f27544d18523136d330e18090b31a4d32460e48e5515f12bae6618aeb07f632426afc8e1022a2462487c90f125111b6231846d1931356e1a189249a9f26f41a1891e985b18bc82f883097e742cc71e4b6d861e26ea58bc9a70616258a50ac3f9185927ee25189fa894f129c50a42d3962e2c8c5b682d317e52ce659c88389a9323ac25489c09a8f12a45004985a46e265c257898c9257))) (q (q (ReplayFast.packedGroup 6 0xff42ec42f99b7600ac20a915709161bcc23485db1f8a10541428293052a35442a48bff0a82004457c8bc3063236ac2ec82f91069377e17b85d8940312bc24e8a009b770a4c6dd90f29a47348c4db4dbb8c06365e7e1802a9aef10e421b86130731322e50680ce88c72d0466c846319c920ee7d581a9107529c607e8129025605ec1888ebf057d0e2e0288fe301fe05fc0bd81831a9604ac1e581f1191606a41c58faa8c9f193c5384a638c9205221e8ca6307a231420edc1db03a235526b8c04302fe024a671c01120b12eae6718bab16fd1d7642c843a89ff18e409a875c836306c427f414d9fb6438c0a64bed805221645f64d458412158a5eccbd903e534ce5948b3d075e28da00dc01b05812b5e15c8ad699e33d8c7424ce780d2038a665c6e71ac90e0e7658382998b416c0144be18d962f825dfc05d177d324e67c8bcb0f122a52645c1c921ce375232ec6e90cb92e0e417901d170604aa63ec4cf07913076110853b1d7d14f629e8c5897eb08840f88c9d1a650fee63283fb18b12f6609480fb03e12ede019803d146127f619185f693f727f44fd89f6974f0304063802892830304063894085e70bcc7b44941843e395481f45139c3e1e847a943d587aa2504289483b9b5e3eac2bb883a970f120422a4b4d83063ee2598c2d116810e0e1c184d895af3e448844ad3a0563cda382c7050f1107ae106820903d52a160548c7c94e31e040948d2701fa0c12513d0d7144e0eac1d88a70944f324c1d68a8a943b182c48e492b925647fa50ccc6b14ca2dac16e8c5a93bb417437286eb1439216606f902c867b246c19e89748fd733a464b83af151d181e7ec8fcf085913be36988588937365c18c44618966126c50c402b84ce0a4c142828f0056118413484ef21ad1186015826705260a14147825504d21184277c4ef0c0d1c7e7b68ca68c0f325c5478b950c0e3362277cc09085913b62769093140a13bc89846b38a922ffc31546af96de106a015c293051e0a14015842d1fb22dbc74f445d864606321fdcce708ba0fec665462b83062be20d6c1ad057d18560b782108a7b1c7c569442da1ca31ba015c02b085a099c149828504d214f412a8313062220d447b90d68a7b00ac2168267050a0a3c149825506260c4441a88f708c333e45e58a9519422e6c2d0805b175611da191c1dd03a60842015c313085a00ac18884da8057194419186af0aae17642628559029e10b413482e304ce0a141478293052a09548288c09092a18541c7838d0a7a00ac02a80350d6615945b390631a9e338c11d8f8f0fd500ae2ac81c91d3e1e0407e853b0a62074c8f587490c0a122c01585851f9e0c6c2d4906317b208ec3a3875b1a6a36742308a6f19161e245db453d85261abc14783230a7a41aa30ac5570bb215643158615006a1acc5b3906319c608ec3a38d350fd6353c29d81eb09162fd23f5ca3b169a1e2458846b38fd62632357c42d06260c4426e46158d5e1acc7ea8614885b10b41f54835a0a2119e60487a0885b0c4c1ce832304ce0a3c149829504aa09a418883c713ba13042ac8557150a289c216853b199e48bc713848b206d10b61ce832305260a14147829518d20bdc2168d4f08ce0fd46534467a15a2d14653801920c220d4233442d8bb20a3c14982950c061abc3598fd50c2a10b44ce8b8708ce1c0416d8b30950b099c142828f05262a1467887ea950b0c8c1478295144f3a7c29d85310f0247ac2d44781801e1e024eec3c709b241440a783850c563f623f5cb11169a28ec57185a100b6338c23b462b9d3e077407e81d30252433410845a9992e2e5456b912c8a5316a43594467970e1c046274461998a0ebc542432384ce0a141498269064614a423384611cfa3b9c57a83cd131a24dc48444618a520c8c808846108ce0a5414985291a1e345c0f9832304d2099c147862b043e047c188923b03e20afc4ee89370fd5277630185fb1a260ffc51389dc8c571184233832304d2099c3154529864609a4133829308c2119c2948e7d15ea353c484898c8a53119c230832304d2099c142828f052614a430085fb1fb2049c0bd8dbb039226345d390d7181233dc25345299a9e24242944ba7931a289e872890888cf0c8c14982850fe63024149828f08ce21223f5c909183918ae55290d71319118619183eb84d24752191c26904aa099c142828f05260a5485f81f303060fac31583130cd6199c5b7832304421582191c293050a106c14a8d17051e135c230884906461254513893724421faa513c293052a180c6ef8d71133a315c7d4432383e603fc1918481126e4014513446189ae106c4248ba71aee314c2308b66974f21240f980ff064612048029187144f4884653462b83e6060c68781b70632137426d82e3044239448288c9d000a441486181290056389c24583f50c5624dc3f5cb67194d18ae6298ce304761d3438c8ba717b23cdc51343eb85260a5485f81f304d209541338285051e0e743f583130cd6199c263862b16de106c1e38d771a8a0a4c14a86010c061af46ef899d0d0e0fac1ff4d7798a633942309221218135c60e486011aee1af25b7ceb71a3a20163168ee68c5707cc0e480ff06463eac6d781a90aee15c4245862b107620146b88b6e8fd70e740f981831a1e345c0db831905c61fac26082211ca244c464e8005025200ac71385610da6) (ReplayFast.packedGroup 6 0x19c1e58b4d04d93f461a586c122de3e3c6f8856d22d6074c6db8fa905363ffc35d8f6908723f347e8816d131e304c1e54fd19f1e0d2c7e680f91dc13f3619186c09f1f0d2c8b78f8e9f5345bc6db834b0d8207947d1c34b1fb1171e0e486ed0b8e172c8434f8f9b6e3f627b4c34b04c209a491c4f4984c20a6a77fc58d0e353b26075835b17d50076369801c9cbf22c44a689a7134a23ec4714e13890e2812705d03d113d35c64dd811911dd354635c8d511ae137ee8b283189ae3282c35c4d518d121a1c00a457d806e3d247e844df8afa137a6a2c2230f261cac725465796d2195c5d14cf59b561fca639c1f51e1e3b223f3cc730fcd240648082c5003e2b32150c26f04820a8264fc7d90402382a573c1350612384a47dc0d70c1a23ea3f3c4c1070a2b9c6a2843a8f7b18dc33e84411dee1ef43f34c73870a1b5436d84c120a930066a883cc97f3101c38d42758baa09d238dc0390e36397a201c40319e92bde7928dfa8807100c8478c9e93cb34ac0744403880a100c57b469d8a623bfa253c6dd05ee469a230c4a713ca1a74230470d80621c32014c121023e08d40148e7f21192c8e0f3901080db12240364acd80c2038a540c0651ae10e7e1d6839f150115f62be8ae094a71b4c91141bf8c1a42920deca5318020ebc5fc41bb837a06fc0dd41bd96462b340de8c729ecf0d8c64b4f218d9a3f32784c6ed0d7643c450745af8b5e44fa0a8ca8f19d20ea465c406d80da05422cec09b0ba61672242c6451fe5040e24281028bcb39a42f286dc848f16841234ee39caa063a30ac1d10c291ace43c9095095e1aca617c349185d1aee36a86d90d75116e22d8cd89bbb37745cd4ea7a25a29ea742c20d21b646ba3a7c58f0e9d39f63468e5b8dde1aea6eed14d16fd372e7ea839896eb451c5ba4d058b1e341235ac6b50de519866e586608a87150c84c8818950b4554542914e9b3b1a345074bfb85922fea32fc5c10cbd362e8f88b5494df0e7453746918d22362a5d9c23300de00a21accc4f18d629945d9835918212bee57d82c299fb27ac8cc84d499533a9c5aa4ca58a362af2326c64d0929328e7498cab0b0e32b24b9c9731231295652482cf14a92c065138f2514f929be1368e1f2009292e5258d9d14dd2bee85a88568ff31fe46ee4ad189e63292564cac915a12b766518add1602100c57d4ca3994632a42028cfc994710242038ca2825b3c3c0964a83950632ca6fdce1f04d934165d18c4b8b16161c5d24a839506341454d4a83874a0ec4541445983ea3d1462584589bbf084483080aa9b9f09dc6924d87a1be24a25f5cbeb043222ea5f5ca1111d52c9e372855491f32fac47c40219d6a0082550cc071a3a06aa47fcd8711fe26745938d869423087455048c59bf618844624511942e1444508412383a2048a6ddc293136125de4bb8ad498f3021c81f4c37986e31e460d496d861225b26cdc9c90a22268a3e7c3311f221f3a6cbc11f03b135ce8bf8d4c9aa315ac1e24a91952233fa499c5fb1265286e6228c7b05aa2e7a1c3c3871cb514762e786728a0b141428e8a128a17145c285852314352cde16a8c228c0f181c6704a159dc629c2163c751142902ae05582c69633152c4ee487f8de221fa447c237111d0c96364832495b312ec58c4a45846629124a1c1c91f450f4e25783d2927f2b6459b450d927e250c2864d2d8c9236ca63bc26d1ea60f2a1c4c38917d920ee41d85711b5d0996132826307992ffe5388fb91a111d765388d1d1a110e261c4875c959f097c56745b7849616da5fbce7f03e1032e0658054959f09841e345dd8bba2b3c8f54bc38622371a5b8cfcf1a3a050c91d4b2584ae09648334b0f96d244b46114a7194e217645b882d7161d29c660a8d9b16d126c6038883492f702340438028906b0a3c91c46b389322712327cce10c0e30f2318c51f1a59181e32b8ce88bfb087484b45d985b20b54592459792f62a62234cbf71829119e05882fc882b09644f5440d8dde381a1c5c04f20390d7e2338b54862b1724125826c83730f1c7a9826c835731dc1af8b9a80e300040158597052a0a4c0d5838b04420c5420684151ae645cc0dc8d1703e2014479091831cfe0ecc12a807087170a4c1478fd9005611a420a840d07160a544d84469871638a4015438b83560a3c149802b062a105473181271fb10c56015828f0526165c6f88fd885f3082484941ab8056165c149828f0356352c0288fd883570a4c1478fd9035600ac147829300a22d3421641ab852643cc01582f906da06ac1428293071603f40958129062a2dba1c5c02b0b2e06ac00082f90bfa3ba420a8285051e0a4c14a8469083609a41c58e7d0c62181a234c1ab062e049a17cc1ab005636ec2cb848b1be234dc00882f906260b0a0d5c1ab220d0ff61c3861308690be6149828f18d106ae01581ab06da17f4000859708d2060c0158597000206ac2fe836d08d205fc17c8293052a0ff436d86d904d20e2c1e5911514e218c21fec02b0b2e00040d585fd06da11a40b7817b05f236ec379828f05260a541fe8d0f247607c46e7842c88d30c6412a864e87fb0a14149812b01fa03ec1988ce11e1231ba0d5cdbb0de60a1414782930056165c88986050916365c0d58c691bbe0b020d5c5db0d86377c0d542f99b761bcc015846905260a5420a91570bb60be42a486b309b2)) (q (ReplayFast.packedGroup 6 0x44ec54a4945939e25122bcc579144528d60e49086940f14e48b649ff8fa636043ef873d054a04bc73d49f9896237aa4fbc68b220515460ff8ad48437086c2588550930f1b8431c86ce92f7327c72348f38392087c5fb481f862e19ca404c3f5069d18f60288d2e8c27173431e45899a16160c12582c289c308d47878f6306651246248848f0b620e5a1fec09123b50e460768809013d0e3610e8e431d910de61fe856d06f2158c1c68613086a0e442d583fd005619cc8db8874871b158c3098435072216ac1fe8267071a138487d438d8c2610d42d5856304ce0e34270c875030219ca1c6c3fd0ada184c21a82670b123cf464a85ab0ac60e342d88ce3103e23cc1fe8613086a0e342d585b1244e10e42bb8c571b5636948e58bdd09c1207e378866e8fdf269437189a88ba33c7c1ad45898ada0de420f45638ac6184c21c820f086a0e342d585b507fa109c13385890b6a0a4c2ba856d0af23f942bb875c8b1315d42b685791fca15dc2c482910eb916261bc84d508c233746608b8d191e2ba466f80390ba2293a2b1c56d07fa184c21a83910872037c1078209041a16d42bc85770aea16245408ec51d063f940c08e5501fa1d742b187070f471b44272458984ce21d228ac05b006616347e583af0b421e2c2c49029069e2bf469a8619043241143c441cd8802026c4f981cd0ba610042be85150e9d17467b287a287530ea416542dd87623e043f78f4c814b02940008041236225ec6928a0685970174018870d0476207c16e868104321d1c3738e75236506b61658c02803715242a2840b03ea006c71c81ac8b27130c8c845298b2642ac2e88529168925ee87d8f5100c2018c503496f841a344c6bb49419a9a01240f285e922fd1b0e3618c0503ce151a415c20d041207b2341cf53146910f60f286c087130e241984007800e1e22159c683056639221c4c205041a069c1c5432f8496409217cc21f22b50b1e0008940857b27fc4fc898712de3bd44fb41e18b0e20aa0b9c21f00020234043817303c240d2121c21f00022be4667897b1b3d08de10f823704860c5c0c78289843e00041a2922f1792031c6924237862e048408f8243034e087c11b825b05122aec05083451a1d0a2614482431a2a0d143574289843e069c121811f024209dc12dc0011d063b4211bc121023e090c0d3821f0002079c12d82890d5e071419a81f50586298c3398c5f057a21641c48eeb203e050411b843c857b079c3578121043e00040538dcf1dd5029e6d480a71599096e090811f0486069c10f8001233234543498d0710b22c1c12d8da51dcd0a260f38121023e090c10f8001057a21647758d251f22079c1618b6f18be15dc2b88629015e0a2215ec00103ce0b1c15e82c316de317c2bb85710c520a266c68288857b4524617428983ea0b0c19786291e1a2f72121c1a70002134426582430512047c090898f10b20af40f38c2f058e115471c85410dda39dc014806723322bea15ec0010512047c0d3898f0242216410f8345193a07648cc82f9057a1b6485a8d1d06690be63688283066d0af61a288570506106a144c243099613440d3821f068a48bc0f78c2f08aa0af41638e390a821a3473b8289141d0af6000821f068a2f2491780c71a4a48ec26581a703de090c2688c2f08aa134c42c82bd1a8e0be48e9854085f3069c37685370d1a469417c4d478daa1b64309843112862f72121c21f0002090c6a38eeb19ae48ba6a3c243068a3aea121c4d3034e087c000818102e2060c08f8121131e21646a381e51b8600a43b1806704f20a1412185c31f1209b26e1c001068a060c7738c551415351e10f8ebe85f30be421a412381f6048a11bc237015e370a65dc03713c1314607e8dd91d6d31060d78cba8d53148c3544bef8da60bdc42b4bb39cbe26225bbc01514152d1e104820f031d17a60be8171188102c605885e906052cae2d084778b16016c23b46818b1633341d48680963f162c1d4805d0e191c5e04c8d310e2e1fdc79a80bf06821be2481c5d50ba62f7a46dc83120a120d68968b648807009c61e435f97de2c7a1a4c49723ae2442143c7811791009e41a8f690696009c68d86ed0045077e60c8d170605009e41a8d1f0696389c013834909ba13645aa814f0ca227ac0a5835f0a7e14dc2468ecb070a077c52e828686bf0d2c41a86c086933da4153c6ed14b10a1e127829a804f3da490f834b1c4e2b1c5b68027154a244425784b122a20d7c4f58eb51206236c137824106fa0a9c8af8e3a804f0a1c3d0840316562db468f8f69004e04a47dc81470496095c7b583488807347c7b4834b001a031c11e84030086023c12b84a514ae48b43f6440384da092c1a4c3cd168e295a143c8351a3e0d2c143800f018e08f414d8b770692441429b8403084a12321a4c34916aa09f42bd8dae96ef08f40638d1f069601546a384a504ae441417e4287906a0d2c791828705a620c40848c0908aa09dc4f58bb31d690a1e1438d6d08a2114c00f82ba850f0d2c1af8b55050e351c8824b2b9656347c1a58c51047a2dda7c7ce111b292cae68f883506962caa5b6cb6d11c92dde16a8b769657314459587811f7200746614b2b85ae2caa41acd1f00560d2c41a4d1f9b760d2c360916f1f1e37c42b7805122d6074c0ee8db71f520a6c7b481c91fa2083c0538d1f069203f444790811d06) (ReplayFast.packedGroup 6 0x20ec2bd83ee814b003400b8c7880af029404882f9032209a40528c7508fe0be4048821f00ae0d147168cd1240e0f321c3c26907950be617c805684872a645cf8b1f197d015e0528057012208f418e82431c0d0c7610f8001179240fa121c6d500ae08f411f80a5012231d423f821f0002047c1468df11ca209746cc8da9032635ec12d81410c92343415f8c010872294c1f483871ea903de016831c80af015c90e800100ae031c0608d2507fa029202bc0a5043e015c5e4824280af11fc0528dbb0536087c0908b7303a6024402b8d371e9615b41e880f710821d8a07bc0a508fe087c0908b7303a6024402b8f4b000218ac768405780ae029423f8dbb053639442238ac9073a329a02bc0a508fe389c6dd829b16e6074c0488e51088e015c07b8277192a3dca07bc121014a087c0008ed11caa09a45af8c7c80af087c052847f1b760a6c5b981d3024234dc2b683d1023e39442b884570b0a3d2c2238121023e02946dd839d043e00040a98c7504da34740b78763046a395402b8c0307f60b3c5248b9717122acc5c28b53005a189407b859c87f72e943868a9c87a331d452042f983ce2dca15ecdb70799029622e82670fea14c4441845d1c4e11fc10f80010bfe0294106820f00c2037c0c78b07024207940f38e551f56217417c82bd07a21f4422283fb1ee60d8c2338eb717f5119e000825706e230bc23343fb9dce0fec3574445a30e2c3477383fb8dae0dc21e8ce2721ee343449b42bd9f4e0af463283fb1592313c5a291a1196a263215ec98904d60f42052c45d0fea241c47d821f0bfe02947d385312262220c22e82bd087709ac3f642bd910611144c640a5843e11743fa890711f6063c0a185310bfe44c44418e2708fe452487b8d770daa029421d8f47168a1114144909522aa0af2483c001001a005c0a0832310f923ee000812102da225a06fc21f0002083c03080df1dc523d6000808b010a225a441c45d08fe3a42420c16f04d9209e10f8001058e03040638b5f039e40fa1cfc39f14e5117622e87f5843e15721cfc7f507560e7a3fac7f5074e0e9453b47f594da320a3c9cb0d1869117622e8ce08e932d7c1ca46499f5638b4898445d8a62117432481450926498c69691dc8c93192418b90c48e5726f44d989b512f23bd44b2445d8a62389c10f872b218a1bc411b899100ca0504034845c8e5719242988267028a000410f91db08ba047c09081d300d221643a484910aee36ca324c5ff22ba43122ffc5310002087c0a28d7b0f26047c090872b204e21642488db30aee1924853416980fa08643eb87d90e5e34a40b482011a8d16de26983170a39157e5af8f968937241c08a893a88c71b8c41343978b1e386c11d438f9e5a2cca085c5390dde042c2ad84c1071e33b430186b8871f389c1c78f07024e14e4231410b871e042c6a580111c4e3c1c29c86ef072e180c1758ff524150e5e0938462871f3c1c30185390dde1b0435c8397195e126c1c7925116da0c6414587f516d1136e2c78b688937389c0934397872e14e4377810b0002220c2d68dc10ac2081c1348302872f14e4377810b0002220c7fa8dc1071e156c1d985b6871f389c1c78127125a23d408a8b40871f042c00085390dde0e741c78d4b0022180c35c8ff511061a348018e8b040e092c781438f8a721bbc30186b9140e32bc1458e27060b049c83b410b8a721bbc2b885ff0b321ae43468ac3071e17fc29c86ef0d72042c561868d1b820dac1cb831304aa0c44182883108c622d447289bb137223ec4a84305860a126c2af43979586166443a437184ae2ada085cac30bfe14e437786b90d1a1b047fa8dc105d616641b8836b0b2a15c42b680010522156c87c8561084208141038209071e0e5c085883108c626321cbc4db0626282a1c7c2c120ed042e1cb843b21a20e3c0858bec872f210400b801f072e482c24a4ac39c4e3c1c0934ab79f26024a534c11516410de67d38f470aea0de47fb842f0309284e55b8407178914362868ac314d23a645094d5d80ba0d3a313d0b50c4d31b6757801f18d91fee2c787fa9a8f08647274d2f801e357266fc0431a751d9e7b580e30ecd330e0c18a26998313442a04c91a25e170479048fd842a22c244bc21f112d234e0db8127168206dc08a88d311f9323e35282ac98af004415b8cc2923b036448e446b88d62d02620c21f0ac930be36986d70db60cdc4434c179ea61e846f24b059c8203aa164c2d505920b5c5824bf7810a062a39cc05100921092194c20b06511be61a38e7c8caf195c5cd40078b42001a04dc09b0ba63a7232ec031076227822c8d1c30ae23ca21a8c6390cb909ce2c8803904761d343c78351080e1d2c3fb87190e8e1d6c05e8df7042a101c69e82731e6a37dc37c85270dc620dc39c8f1297df338c770462b843e18ac6488b5f0795002e05a8075001513d66648ceb08022bc20d1c1a309ea37a46894beb881639ca5eec1fd0faa1cdc7444b93a0ca1d9257ecda71f5a03e464442a58c1a0a9257dc313195e2c521f7c0a910b20fba574c25f03212b5e0a280a3182d2b367ed80ce8bc3072462041cd8b1e073228bc5e10b4d0a761d9829c8a0b145c28249f78dde27da10dc51904352a0636d8bee804f0c1c013410594222faa055c1050155298e1a18b929447072456b414da3820532232c40708c908d611a9080939f))))) (q (q (q (ReplayFast.packedGroup 6 0x27ec0f189fd885a2d3491c44ed93f6013427649fb85223f6236ac3b306de0dcc2b68375001a0e642408cd888731b5421c466598aa19921c8c21d072127a606b80ed1bfa39aa4f3caa31652101c59f49e591f631024d9d15515822f4c61d8c1b01323bfa4c8c58f0af90cbe000856d0aea0cba4b7ce9f18d100ce01c8033007e288249dc93b125a297a49dca3d201e28c249cc13720e51d76000875c8427084c1879074926f31546d24931843a324224cc9fb1402280c24c8a08925f11544f581f4830b01540c281268bef17dc76240639b760a6a030c18100c2018c4fe409f9c02027a42ec9e50d45191636b86451b95024e007801710ba024a067c049019e41a2018c031226d24b616c8b4080d7019c035469384461a4a483c40706d11cfe39b873e9107326c8968b98830b263c0c28054872f00c41cb4841892e33ba3faca271b263a1a3f6cd2b232d1f96699906305b62d9a1c6c0d707191f4600680170032096c7b541cf9b6a49240e74103843e07b4803820d02051d763768d508e571a348484721a142007234cc3bf22d51a560318ec48c93048444b462b8286225a21ec1e30879189631289f5125e149c4f34625926224e44f645ffa30e106c7b645db8626215a2d4c66f0c8e0b0a2cec2230442438a2c8c4cb024d163625a84668ac720bc02b8f6a8a5314c40d4822103d9033e067816f02f6028a276c5e91599122e1d9859088ff00e42c68f9488db00dc6c7446780fa351c390816288bb2e4c31043f78c1a035c2f685f11de235fc6c8802d0fa636043bd8d95054a3dec79b805b1e361c5404e8324872736ec13c829a85f3284c5dc406b80d609246ef4295857e3d7c16041eb9fd211420eac4d30a39073e50688f4820723d46dc405782060a3402b8295039e062443a410380ae0a5423f91ef0206133c17c81d508fe015c14a817523de073c47a81eb06cf0a4c8f642f984d60a5602b84cf052a13140e7821f08fe3d0417c82691b720fda17cc2f900ae133c268829508fe389c72988931e8247b217cc295039e087c17c820b22ed0be623f82f900ae133c26882951ca635bc71381cf043e134426784c51786394c4498f4104d20fdc6158b0d1ece425217cc1cf05f10a560e7829505f314c48f2829121350a5608181cf00ae133c262847f02a60e4c14a836708aa0be41f7c291051a31a217cc057098a11fc267810305f2054c1c983d1052b073c0158293052a40c21b3c3ef02a6087c23f8e2700ae131426781cf02060e4c17c80011946117406380c11a4a0d9c4f48a3b15c63f848748b1086cf073c23f8057098a133c08182f902a60e4c0db836688bb0a341f7436799462d04679836719590fbe0a9847f00ae1314267810307260be41e8d1ed13110e4e029837506de00442298b95150e335458f8cb085f3401414b8fc106e90a5e802836f1fa5075680589888207015c267847f043e13140ea8bad0ada0dcc80f83930056328c0c481030aae387c27681cf02a60a5c51d8b1104ba2b8c3f58fe0852f389c02b84cf039e040c262821f03aa2eb423f856d06e60e4c5a0802b0a62155c14b82f9085e267464a81e904ba2dd416d83f88727015c26284cf02060be4107847f039e36c41bcc25f06f10be602b84cf043e13140ea81030aae389c2988b5f1322073c157c289247507560e7820b043e015c26781030aae13147138531034e2644032818b08fe00341ba82971d0a07540eb802b053b097414d42978e920e4c86a81a70fc9040e02b84cf098a11fc10f8103055e0a7491f837506e608340d281a9001a15bc1f88d768207073c02b84cf098a134423f821f020605d40328f471f4e15d44b7821103da07bc21782970ac50abe0e78057098a11fc10f8177055e07b484d83fb041a44c4236899c855f015c183821f0ac21b5436984c5099e387c0e78e2708fe0be400c8b5f00d2069c0d4913107a210e4689857b055d0f4602b82f900d2131410f8b5f035244c40d38019060e158436984cf1c3e073c71383930aee0abe157846d0e550be602b84cf098a11fc1ca83990aea25bc10f81cf1659040e10f85610da2073c02b84cf098a11fc0c587e91b7205048219007201a15d42bb8d77020613ec6b741cf80ae133c713847f043e05c48b582f903a6073c0d381d103520fec7b98c6e85f311fc02b84cf22d6048408f8183030213142688e27043e00044c7885905f214c40f381e50e920fbc22e8e55005202a477383d1192a119c294900488cf461c29e445d8e92005c68383ed08ba325487f898888bb14a4222c28f04d90fbe02b818305f2079408f81210002263c42c847f099e45ac71384d1098a06040f3821f0dae14c48b483ef088a117414286af1c5614a4802824f0b51117664a83f6888b1a642458f87192a40144c443ef8aea176c34a8bad192a0f467b9893513110be610f8057098a133c1e88575175a000423f811f0242263c17c84d122d6060c0c081710ac2394c368900509f626241f783fb903217741ff43ef851a365c13643d1800211fc02b84c5023e04844c784cf22d6060c0c0821f07de0f442b086d307ee0ffc0f1828d1b2e30643ae43f793120fa63f5901f21fd0f4623f8057099e047c090898f043e13142bb8bad00020fbc2b8847f00ae133c8b5818303021344713821f0ac218147c386d3200a262464a83f71b2e306458642f99b5e) (q (ReplayFast.packedGroup 6 0x7f456c42038dd60a8407a8d471a81055e11e8043060e01240968121030a089c04b86eb05420cec508802702ae03b407a816111ca20fc421921b0a32077e3918d9081eb47d48cb85b901ea1f4a0abc8b5113e22bc0ef8e110d5903d66c0886f04d9025e0968185012e2f4445d4097847a01240288043025a04840c28227004e06dc1fa8307021a0d9c1ce8dbb17a2173c5bd810512ae26dc47589d51102221413680d70dc6090415082a51d9203b43b2876902c2055c03a87b50406025c38d86f501ea11c21b3c185025a0d9c5e8895686cf04b4090818506ce2f44475436781ae08f40248043025a04840c28227004e0c1c086821906ce0a8437189d5133228344e381370b1a26f21b3c21901ae03b45e88af28543183438e87251b02201c152861f04822fc2113c027060e04345d0864711da256445e89b913b2086406b82a113a2089c4398a0d092e265456089c2854322f406b89f9043626043e987d9068a360469481df1a8e26520efc5cf00c60a841364185824241340908a2d0c1a440406b812d060e010c0288049047a06142dc826d04820a943b48d810fb61ff40ef853b084a38942f586df0c39077e7369197158d06160908d1b220228b45b6812d060e01440248185044214ec75f83671c1a39440ef436793d62d5412c88311521077e29d8fab152209648bc81de830b39b48fa8ac6825b0c1c024823d06ce29cc2dc8259025a048401391011a36123451689eb209a06141a281a71d2e224c14d826f1aca332c79941858c1a2db40c2830f13b6260c2f985230cfe186a1dcc21911d9061646f88f111de239c33f86e10be618dc73c412d825a29cc12c8307024e061471583939b9a192c7e7418586ce043484a904f0c0a061419d80d718fe2c5c10a8525017637e40e54185847a04b400883070092003c6dd8e710af640ba096ca7304b20d9c183804300a2012411e800f06360e4c1498281068e049c3488185212a15ac58685b3093224bc865812d0a92133c6ee84df227211b45f1412d82a604b43f98c530b2e0ee4267870d1fc20f545df44998af612622d9ca7306ce0e4c11e804900a2010c12c829305020d1c0938185001e15ac5869095002634743098f450d8636cc509456b873a394c7c38d1d09333d142a383f110262c5a0c2c307001a27ac1948dcd057206141ce866887a30e745804185860e1e0c0a189eb0022003c0068185032616cc111856b0a9247441ea85430932220a0c2c00f001a0614071887118ea0f42438c3070f0615248e883d519c916ce18381930446152467a83c513190e4e0288049047a0e4c09385b300c60a1456545b3872629cc12c8367060e0144024823d002616cc715832f0da61b5c32589431a9e018c13c86131eda0d8c16a8b7e8b67413c30285b304de018a2d9c5b3042a31fa302c9470616256a2d9c0d718fe02ec2c88b051b2916464b4830b13ad0e4e539825906ce0c1c024823d0026049c2c88989072617348128b168b230d9c5398259024e0c1c0218051001a0e742c88b1713d63c9449a4591873a09642c886d31f262c5a2c8cf871e3a1a3480c89428a2f004c008800d0b06162444e4367860e010c11e800d0a2e0d9c136824d0c0a164437885b28c0b0034021823d04da138c12645e58ca628622c8c00d0a2e0c1c021823d06ce09b412685910aee347447f4591801a010c11e826d049a15dc2ba856d0092003c27186050a8215240f38d1d1e8a39c2271c6430bc50d9e0288049047a0d9c27185170bca173c0218051001a16444c486699e4a43fa2f2c12123d1145e2718307009208f4007800d0c8e29cc12c85cb0b9e19a443889eb233211ec103820f09ae15846f78127004e3a3479d8e9b053635dc28b85e495870a045fa4ac1826e119a55bc94911b225744fc895694e7010c0288049047a29cc1b387eb131129ce0288049047a0e741b38c2691ff23fc53945fb8bf618047744a598b9e0f32271c307047a14743398259156e0c1c0218051001a2b04090914923d2268c4f584e314b12b0609389891602411c83f892f15392ade0288049047a0d9a555d15d024d0d9e1838367247129665808e86910f1bc452c43018dae2d5c4438300954743345c14a9d835a30f251fc16f02f60842019c0331e0a28fc0168aaa804b1bb401286dc8d2b05b434a4a9984ce09ac80947dd801e005c3c085648f8b29cc62246278c8e2fca1eec62708ad026e1aa809a814f029c023825f0122099c5ff40df87ba3dda053c2670b8629c402385c3014e3aa40bf812b01fa3422053c04706ea03340238d4b0ae246042e18bef02fe060404287c501be029c14d47c582fe2dc468442d996422c6c16c82cd16b5037e06f89e482f305e40618e54808b011402781908e2b06440e487c5008221f237ac02d0cee1bd40a987151d49026e016858701351c1638287dc835f021c04681ae9407060c50149b18d6e26c253bc28f0d6e48e2530c1271a322c722fec5fd14c22492539c1ad173d29b6391919694a71b4c36b86db1dce400a51ec2d7168128c631a867b0dc21f8c7ba44db8e1a136c6244a21986e284e0d68c52941b130c1134a098b9e3ab201ec03f176d00ee01e803b2065280e07e8ee0940319ac3794107820e4272165ca8f19722e541658ce889db36dc2764805857e2014161432b8dba0cac80149fb8142322a276c04d09da) (ReplayFast.packedGroup 6 0x300a0e4c21f041e05e40d3806904da1114146806f078e0f52037c153226627ac2e18b0d185231245628ca31846297c02e8407069d01a60d38179041e043410f8069028a44cc6bd8487050a125c181826d088a2c342e1828d1892297c6238baf18462b14203851480d301a412d8121043e050c2da800100de39fc520406980d20f540d381790292083c090805704da111414686f3064205c40e4827f000234941058e19057907260a1814102e20a34090821f0002304c8708fd508c609fc1458e0903923e2c68b4321823e048410f81b703260ecc190820d046a26ca190d15501de0c8c77584251ee60d62034c3d502f20f8c0b88331065e096c1908dcd1c560e6c325806916e1096e08f8121000201bc12d8de486633d4c1ea83e3076605c40bc820f04da11141468331084a206458b4331823e048410f81d303ce08d419843e382f2083c090821f000226fc0c983e31ea609b41468db704fe0a2c704840b1a2d0f8e0bc83d5041e0f321eac1a702f2015c26a8461137e1e4a0d3c179041e015c1ce81a7050a09b42e183d509aa289a1eac39d034e05e4107828504da27ac13f828b06632dbc68842859c3e051414241a7873a05e41078057034e135454141a7873a0f548e1856f0ada45ac090918102f2083c198826d043e365c1f18a4103a206940d38e7087c7051408f80010492362c72a8ec70a6a0f8a1eac179041e4012198c39d041e170c8024285823e0484000806f148e096e42c864882f306040488057036e083c0a48085000205e472a88fb0d2a087c3b1811f0242216412d8e7f04ae0dc41428dcd068a30ba12dc0a90d2a043412d8683092210fc1988b0d158a311c5d78c31186a097c5b485430b1632ec486857d14520f52198c331186a0e864c2909e8663413c84a8879095a277477e87d70f6a2aa428c846e84b711847d38c35161a413c84a887913ba08743948519197a33e41d087b28293047c0908057043e000412d80730302024404286951caa23ec3b180a901a2216473b89f1050a0cc40a48461186a413c84a8879043a03b469487d90d46153c28189cc829305242498db30aee3fba198c6950da61b5c36d8a332416123c2308c350e422c34514843a850b021412b809106e23734325890084b7096c142820f088a1c84715428584b63454127843684b7083c08f825b066213bc142826c89df015c26a8f530abe074c0e884ef0b1245022afcf5302e2087c000898f1a0e290472a856d0aea15dc054864d13e236ca198c25b041e015c10f8d990fa235ec2308c35161a0cc457b8cb28663170c513425b841e096c198826d086f365c0b88dbb0696018c01480671f990cc608f8285869609fc402834b1a21096e1078d1f0799083e7b4820f043e024413482851b52366408f812104b609844df80570b9e16e42af84371d6e42c41a28277066110de68481e7086d157e61a904f10f218148fa8590886f1f1461e909510f212bc28c89da87cf0f7c20f4321823e048400088590642225a142c20f1b76098437d839d050a079c0f18819184d083e2af820f051a0f9c0c1923887cf047c10780c10b1a087c0908436841f1634090811f043e083c1f3843784d2096a1f3c55f050b060c1f3420f850a157c10f8121041e46343b18f4900560f9e1309238850b157c7b4858d0242463408f8057043e263c1088a3f1aae2aec2cb825b0fa2407c06088f304c20f9c142841187ea309a142c0011312104464a82851c11104620887511e910f9e80d843707ce15022afc29303c6079c2c68121231a047c10f8001084a206413589890b2e21642af90fe8b2f263c6ab901f14f91636106820b11ea069c0e88057043e09a412c8261032633f450a458983a230b4688456b97a22aaa271c5ad09c5150e20089908a47127c49c45178b1e34f224cc14117ed089e36b822686bf28f41af4031807e00c200fc01f18ad0cbe188832e86633b9c0d3862d066111c6119858888db0fd42a144639cd2302a1fbc1b714c50f561fa8a8486cf06b461142278da6384a0e4c1c90f9d080e300893283fb192c51141af809217a20c2c17b0c29058e42b82fb065505860d78d9881eb146c5338bdd0a9d014e6db887500a6054c0288ee11f7203e464491e91879014e02980f50ce6134c47140f59e9621d206dc191078219ca029c05322d621d204bc6450cd9009e2f98462802b099c11c82912471004e090802701b6257411e8049008604b40098121030a089c04b8a1101b6254401388d90962043437586ad0fae1ed43ea880b01ea058428c833b0a960c1c55b81a71d2e0c244a388290bd6058c12c8015057211ea0b1c1a70676010c028826d0496166c28b41618d961a7c70240f592ba146477686a708de255433c81fc81b708f40248043025a04840c28227012e1bac5088027036e0fd4183810d0c1a058c06d820301ae03d415080ed02c22394421851907ee49a2101ca11113e22d4356851909621f5c75887b50cf219f423788b903fb10fc29a8d2082c70c1c4de88f1118212c40abc0d701e9036e11e8049008604b40908185044e183404b86eb14220fd408681570402035c06d88b5113e1ab428c84b10fae3ed470187b30e5e058c1d790ce82af08f40248043025a04840c28227012e04340ab839d0c1a1bac5088307040622d444f88a10d5a1464184913511561ecc32389ff075e))) (q (q (ReplayFast.packedGroup 6 0x1e320a4c0570676040c4e4823712fe00ac4e881490ef620741a580cd13aa38cc4d14103835208dc014821f00ae040c19d8aeb0a6e07ba081c1a90052087c08181ef0a6a1e3402b89a3136e00ac4c98e4506c6313a081c291005700a402b802b067605e43e68785020608dc4bf81491392063484d41499ac23ae41548de312cd040e0a480290206015c4e981790f862074015833b0a0206144ea8c810cfe05ba0c2c057034600aa0bcc057005606144ea8179034714fc35b89a31a3e47b20c2c057136e05e42808185046e25fc0d189c9031b015c29a89a3046e05244db802b0052087c5a0818d125a0b346018831034a3a3c8cc8dc704a247bc57141a590620a54571829923d9068e6eb86c7138210fc83f418d80522d0402b823712fe05244db818d12ce0aac60181f5052a47ca0c6c2370052087c0a18e8f1b8e32248f78831228906160bc8057136e05240158029043e274c5a081850a6a268c1a2897f023a259c0a18dc7031e47bc0c69145158a308c275912a831b052410f80290286063c6e38b4100ae26dc49682cd180602444188cfd04a22b8a0c2c05713a600ac0bc81d70a0226dc19d89c90cfa32044118811030a37444e086370341061602b89d3029200a410f8145031e36c424b84c91aaa217c4b3865101160dc20bcc1490052040a0a4c02b00ae05244ea831112ce0c5c4e9811d02df0d144bf4149869600ae0148af9043e379c02b89b7029207cc29f89a31a3e05bc6678a3d166200ac8f98c0306220afa015c1a3185a3254015835e82df07cc29f853d034636fa0a4c057136e00a457c81a903e6140410f8ccf1bce2bac0a48d9f014e48620a4c057136e2bac4e4897f0052052426589c108a611046384149936e275434289d3023a32044b38825103a1e1c3bd8dd70d8e35844e0843f05523be46df8fdd18d103b651280ec824344744ed411f8b9e3e22083c0290092078c14680f79f7210b2077c9cf14f503b65158a75152d029600080a481bb00ac14d40958052087c0c6831d018e1292037cebd1c5500a6000811f024200a40b78095064621640e98f3100de05fc1888183062e083c02b821f00e20a7411a80dd0a7e14d4798829d1f7a097437983dd091e107c1e591c308c215c455040dd812a074c090821f023e00a40b7806f1e62015c1078317030605fc191800110b201c414e823504ba0f2c8b5839f14ba278c3fa4095805201c404a806f005205fc0c18307041e043410f80dd051a209c1e58e4516f60e7c16540dd993a07c414e81a9088e069413e856f0af637c408388130fe6267204ac06f0052087c6dd8ebf019a10847b1829c80df00a410f800103ce078c0e8818501ba2d7c72a80a900de36ec210406f841e00a40c1817f03ce078c000818503a2087c06e8b5f1caa02a40768095036e3f0c03740ed883a0ffc51383cd131103760148dbb012a05fc0c18307041e043454182cb19d6161c674409584ba00a2037cceb19922e542a18af080d70e4c1814069848633fa014c20f00d2207c107806900d608dc0c084d3005228a4222828505260a3c0379187041e060403484d3088a0a142f2406f812a222a014c02900d2132c26981d1043e000408f812101de21643a48181041e05440008121043e03bc03484d303a2078c0f384cb02e20604107828b04da341c72a80a9107613e48c1837507f62622014c06f00d2134c0c0820f046e00a414685c301ba2b2c127835881bb06043f58f1880df01a426584d30302083c0358237023e048410f80dd01da00a42e1806f0fd6461a037c18116ce2662014c181041e3424136802900dd03b600081d101de21643a4815113310376107806900d601a42698181041e11141428a29200a266204ac66305aa2152037c181041e09b46cb829a80d700042f185fb0e4101a66dd806919d500a610f806b005101a6037809500d2069c0bc85eb02a630a452f805d049e136c5b4409580de052402b8d9701ba2754578814900de03dc0bc8d15092e000408f8121049218ac06e805713ba26f472a80a9012a050c0d3820f021a087c0db8999118244cc10e81c90f6614044a2883b09ed037603780f702f234546cb8069034e052402b8af101ba2774076420b843a22fa0e4c5eb039103b6000811f024209243158859092e083c08680ed0002092472a81210c5602a46cb84970bd613d400082491caa0254120820f021a06dc105825b12a222d453c8efc84b7146423987b50fae1532105c5eb1d261c6a076c8b3131603b44d541c99d262fe206ec057117605240bc81a700de090407b8d151b2e092401480011caa025408f81210c5621640548af101a2087c4c9913313a64174442888112ae26b44e0863701ba17c44e840dd9206125c307862101ba45ec3b287690cfa19ec20088110f5a398432c40f780d2069c0bc8149041e043402b821f161a413c84a8879226608744ee86b3155203b628c87b306c20f1a037c069034e05e40a4820f00ae087c0a9826d088a0a34037827f051607245b780f70c0a1acc82788790b22035c8fa860d043a27748cb8f7d0fa61f646c08d291b2a188407680eb0132016c01680810e161d6c69a82750f120ba460140f782f2083c136827f051603dc0e4c11f1b9a294c71540f782f2083c136828d158a083c0bc826d088a06dc0e48db704fe0a2c1fa8b6f18922f5452f8c1501ee) (ReplayFast.packedGroup 6 0xe6a092c12519d20ed465c4125824a029e0538a8e824b0df403983cb00a209840d4842c817b325c01080bc8247093c5e340bd80a205e44fe809384ba3442032c021192e014403285c313f901960328c6f00a2170c049831701ed024e028837519c201c40498123017a1b02091c1231f722a9447b91731ee2049479f814c824700a448740bd80a2352c2b8813d06e9024e05e8f890b8601441ba8d4b0b0a33840388123082e102c049413d803a042c2998aa520de1182049c07107ea024c4c68ce90b820742049c4b3096e2f1c5ca8fe10125048e3608ce50d42048c4f684b9097e285c5b9890a824712bc259845b13ea16742ae411f8d42339205ec25500cb170c91c4021804209540f44037992e0084670825504ae00dc03280bd092e24445918126817b125c02880bd23863d641c2811f21c6305a08fd1c3092e08cc7ac85b51be245cc1f083491ea502f62cc8051025203f4061406580a200a469d8122806f125c08f86728043325c01b8bc7017a0a2c24b8021172a073432780c300ca04f467241cd87aa024e1338a8e80cb0a2c5ca80bd00ca1974547406585260a2c5ca81cd1992094466c835719d602f42d0805105220a045788be313e632ec3a3839d074a3d8465c80930b4a019444741cd99d60734117c29115e104f602885f8817b00846744037992e2f1c670822f00420a2c16291c322d628a42c28c3d19d22e541fa8ceb06760144086828105222f8c57885d5017a00dc4f9874f0bea1d1c3a686190eb634d43d887191e6a3cdc33f81b7042a066c55a8d3b2112300c172844b027a33642458cb8858b3384010828b1a8608be1458ce100420a04501825100e2099c5478bc719d62f8c2ea822f19d233645ca85a51a0a168466683571ddd096e028825a83d3325c028817902470a2c061402184d2008401482510df6014408f83c1231a34ec09581e91b52494c6e68005070e30f2010c269058a37bc02886fb04c2048c08f81e912220084061412382460cc42ad9011237a31443d142c58df633820d3c1a720960b121eac5a1076211da1d3ce0f1d8236421d0c55b0aba1b4c85e43939b06287a1c8cfbb11e1086e28c907d04350e1e11186b319c10dc645780bb123108d611a8c9686bf2344184891486b323441878928818b03141f343338dd6183430f8e1722690cc62ad855d0da643ba190c60d01ae0e4218ec11911ad0c361d38c24859b182c16642e981b2182c6bc8e20807700ec58442d3920a0202166c6e70c3d0b2e093817d00090b1e11184c515ad0af65658d6f07f107c609381f0855f147c2b942ab8b9e1d0214cc4d718690a1629f8029019a3ff213ec21d0b02327c56c4271805236c2131c6c50d96187a12dc0291a7509467f180290c79090e1338386845f08a41178b5c846b11ac670420f80ca372a0fcc49f167507c61a18a6883d316541da917483c7078c038800103d207bc1a58af483df1a243438b7683d329dc0f1408b8052087c24c9031011615920f1c1e904ba078a0f4cfa303d209a43ae81e7004507a67d187210bc61bb439583131d6e0d2c21640238dda171c01141e38dda0d2c7b48022811b00a46ea4087810e02344f241db80522d2a0ebc223098a3c420e9cf471b322eb20d8c62f036107466758af1172a218c66441cf80521d620e4c4c51d661b4c7cd406180c246da0dfc05711c506f630586eb1d8506c624091b51e4d06a669d80291f71069e2bd82b904f90696296855a8347338c76281db09cd06362c7914a830b244461a417981fa3b84014812a829308841384109898a1c1a081c2690829039e18684fe819308842619158818f14b48df404b8686012a061ca9d1729009e10a80bb004d030671489f6814b36646d48692810b188471b82a280971b942a88ed2808300a478a402b809600a4015834b04be099c538402b8096015c04889930206274c01489d5010a00ac0c4831104c6259c08e897f068a0e84169402b814a015c02580010056010401480c1010a275408189d310fa030c4b38879023a2c744bf82d1068a11a2061c09116aa1352052cc03010b015c4ea804b000200ac02080c11a4a23d404880cd010a2e9c08189d300520aa408480a506220cbc15b887d12fe2bac06180c715be3e0c26a40c7866606c40f4823f14e1030e33f89c91b361c246b040a58096015c000802b0082030469288f501a222ec048899300e6040c4e980b312ce21e431c80a5074240ea052c817101a1c943b980e703f2405a025c02b0506012c10680a51cee015c0158029043e03341a281ef1f421502052c0570052012c3f48e2d092e0c1c10f8bc312ce040c4e9802b12fe04744ea80cd018e0d2c4fd895713a2140429b8d23099206fc4c9404b80520abc02b8103043e00a45e180c3014a264c4b389d3005625fc668811d0556275402580c10191012e02b821f00522f0c4b3897f0556334405289930056013402581bd04d21fe2064c029043e000481f84ed1ed206f2061c0cd0055029602b821f00522f0c4b38103005600045a589c110f2029406180c919ae40fc4538211136e125c66981a90eee1efc4e440a58052087c0158149014a0b1a0a4c0291696087c02b8bc30056000424b80c70182229c6b48c61035224fc6914103829200a418b81cf0a02040c11b802b043e015c5e480cd0e2a330424b84cb1ed20a9c691416f8052)) (q (ReplayFast.packedGroup 6 0x4461b1849e81d307bc0f185fd092e36ec011833b0396071c27a84f90336465c375848b0fa61f543ec89771fae0354069877b0e6e34a421e80e9136a02e4284868509d238c408883551eb608b437e41cb83de078c2fe84971b76146c2a787d50e6e1d7c0e544f983de078c2fe849709ea26e428d8d7d0ebd13d60f78023067613d427bcfed022a02f437589b889eb125c6dd802309ea465c3ea873709ee0d1c46f44f783de078c2fe8dbb062e1d7428081ca838f07bc0f185fd092e36ec03e81c71372146c2a787d50e6e1d7c27ac1d11301071e24b8dbb00460cec37691970fa61dec0e386b90eba1a343458313062e23a446e8eb911bd071e24b91970faa1cdc0f781e30bfa36ec28081c7039707440e541c78a02125c8cb87d50e6e07bc0f185fd00460cec0cd84f5038e0c5c68c41cb80460cec376897902363b640e5897d01760bac4ba44f58a02125c8cb87d50e6e1f4c3bd86eb03de078c2fe8dbb00460cec0cd875f0f323c5c0728797025e10f44da8d611d720aa46448964887b1bb4175899c83df078c2fe8dbb00461bb41a381ef1232229448b89270dd60ffc3ae8501087a01f446884cb070e247c4908f9d12460bac7b3891a887b249c452805f122507be0f189248047008c12e831300e23c2463481ef087a008c12e8071062e1e04507868d0d1239c20f7c02300e20c4c00e85c71fe63c2412e830080471bb401181ef13621af21b9c10b06e513be47688eb113e236441f884311be1bac10444eb84562982104c7230aa501be0a1806e82e7082455140f5896203d2043c173010d139e57988ba85a30d04168421b8232086a23cc31314110a76038829c8803100423c41f38da207ca1fec02907f9136e0838a9e80030d2c00040df8ade037a067c107019d10f66dd843c851300a414441af805206ba25ccdbb1ad90e362a5838c88cf36ec6ac42178432119a005c079001503d610b80f487130a0c561430192de342214bc33b0bfd0a161ce829683ef2474890417382fe05ca0f9c6d9060107b682b8a5e829b013c1c441238dc21ef206fc57b01bd027e134825d013e0e7410f8029029a07b41338d9f23ba2a0c0918bac83db099c513414d843e00a4066922f029a07b4014900883db087c01480cd245e053404f802910720ec413381f6829b099c04f821f005238b41888cd0813f027c134818900520a1412e814d06961f92090caed192e0ebc6b5409f83120484134814d019a00a410f809f03da07cc18890cb04ba41da0a6c6d502a1048613481890fd5027e18b8189092e0e7418883070242027c61f82690fd50486280833b005643b42a687d70faa2044405812113ae276c3558da3029a19f429a89cc8243197c1a88968813f0c5c10f802900560c1c63790ed0676379c0f991870242140425c84db0a9a44343eb85c1013e2044366903a89b7276449888c089af00a40c8449f8176126e5788e45192d1266260917286b71fb41ad449388aa2b8a248c26b14f9123e02b8cdf031d06160c2900a891720f48cb4487904207fc2b943fb913e0c2445540cb86da032a19ed229192d0b6e16d829118dd0af6014888f1c2a03ec7df4233992a3dbc40c403d8a720a447138f511c8a354c54f852f0dde1be435d8e5b24161a246b782331cb61a2437c8e27007a36fc7b3833c807b267415e8d7512e6239403e88b48077046c5904031807a00c401d423392e608ca179cf9905e5000600083fa834f00040d3448180023b7a0b0c00102c107be00081ee88ef000466240258002009206fc00101bd11ae000893688d30004332446380022e9a020c0010081117e0008e6e88b7000430940b1800202c2225c0010c99080e0008202888b000467b443b80023c0219cc001067110e60009024886f000473f442d80023b4220ec0011d29105e0008d26882b00042c1429989420a62209c1791a11101687a89588803142c282851087ff0c4c18b89150f3e2342027c04f03510fee020840287f325ec81c43e78552443a1f1cd851cad08ce093823287c31d8c72e8c8d162908ae472830912c9026e115809a87bb3f7c3c442d98b32470a0bcc05102f10b4633f879c85931e043b3424b81760d62107c577049634720c2c3bb0dba121c107417b89b206120b7c2d905922c7416d82d116b1036e06d817b02fa05bc7c4867282df036c0be817b0a39036e18b80db0f1a036c0b78051203a036c26980911b51036e2e180c304b60c5c06d84d30749036e18b80da870f0c5c1ee85cf070d0f761c384d30ce50e962e18874870f170c1b0806510e90d261b08064863b04c409986fe85cb117c5a042dd94f611ac54a42c786c2402c61342c5992e455441a427d97c2277a119cd5f1641086e258821a83d3236408a891283a30d1c6ce41cd824e2c7418e849a829b43744ed413d973a2abc2038b78825712c44ce412591c6045448d41238ada0dca08fcab1080a2df207bc6471e1902f603e827c814f325c0108c6f00a2029c68f8d3b1a21029e12e80511a3e04ac07e90e4814302840108dbb023e31ba050cc9701423f1467540a1992e008403280bd0d3604942dc80a700e60f2c050858719c203dc578802d04ba30f416e812281ef0494053839d00a203dc0a980290b0e2e547f08bc71a76095406140f780a203da050c41723fa07942b6854903ca104c6a68d731e9e02847cd82c70872) (ReplayFast.packedGroup 6 0x74c2d585b10ce9021602980798132389c48d8079133e02144d380c9095604dc07387c10e66084a073c085134e01e44cf80c900a6026431b8ef7087e039c8e689a10a462672073c99d040a01e44cf80c9010a269c02980990dde18dc29189a10a5e1582064c8e300f2267c0298099081a262404289a7129a21144d240999162014c04c891b037e08640428079134e26a4370899f198e267204dc6e10c6e148c09181a123461ee430b86548133269404c8989010a269c03c899f108a253204cc085134e01e44cf899d1352149c0db86e100a6234c2678c750122258c58b81cd02d102160298085131213348a4815913390216029915d129a22c403c899f11c612a409b80d7042e04644ce407980a622c404280791312026422780250626238c3f7894d134a27ac43f80d704d6094c1508d46813301e44c480850ca222c44d380991f2609044a680d722fa269204ccbb300f30214029807918ea238a03cc099134e267403c815300a613040938a7e8133014c0e58079810a053c02980790de2130c90b869d220a490a03cc8b100a6152c01588e30432389c4d481b7010a0b8c4d386e1134a2ecc3f3907113360df406c860b1d4610ac03c87af0f4a1dac39387fd01d6187c2dd894d118a399c5698ece810b014c2a58963129a02140158e27037e02644c487e7133626943f780c912e204d430788b1134e18e422e82191352035c4ce8569096e2d0c073810f1462205c40688150e4a1eb43f1880301d639ac131809b2339032602980990556262204cc053010a03244588053010a06fc03e82191c4e26a44b189a70dc212fc0734085934a014c042899d013226846dd89f68133246c04288b1129a035c4b180530272269c09d84c5013104ee4718971026a12dc0b240859236021409cc1cb00a502164a6860d13521fbc4b18053134e18e404289a1133a149c85c90af11c625d409c89890b82272c259908282731f9c0e4408592c618e43f789a9129a1834029867d1ace261c41685c11a5204e40428988827322c406c886910da23f40ce883301d61cf48fd802d016a04ec09c412b896a42da04cc70700a502163f3899a80a725344d1805311c622c44368869134a04ac03ac60d01ae0874836848b1efa47d41ad87d30fbe01d403c8d811b2a18842ea80990332027404282ac833347ec3818789063a1d5a042c0d703360664042405383de014a09cc1390ced014e4d181cf134a253430688b101ae054c10e886910da41b42458f7d23ea0d6c3e985871b021dec6ca86210b42016c0fc912f075e269c64b831700a507e62ea8099005a020433b870b0e1e1d6c3f08717056609d20e7c497039e26246c4878d01b629620e7c1cf134507be4d289a3116201cc0488989129a0c8406b82670b82122c4d383ab00a6325a0e7c4ad1339073624e89a912363bcc40b880d101e3c743db877310161e5408d8a9508e6145477d41c983660244111805703ae05cc6ab4169934e133c0e4899b0fce267c24e8168839307344d288b1059a200440388110f5a33ec7fc899f06fa07220e6c9a50dce1bac4d3915d1345072e8ae81271a322d020acd15d1236046c266812711c605640fc899e82b3049c48d811b099a072c0ac8b3a839713348ac41598fce2694458899b01b2238c6dd81cb042a13341038593242e0df47fc8ea30f4e1ebc0ac87370e7a11e43af819d03ea25d47a289a08397143c29389a113ee26a20b4cc3504d233720afcfb120da1b34330411189ca0cd2074c3630935021e01481cf1056021c0464025873a04440af80e9004a12140e6402584d200920afc11101d200940af839d03c6049c0b4810b0b863d041ba8ff3001a00446318a81167105a60f181270046484c471829115e208d405d88d482230c5c01240e9804a0c5c0af81e30046072c116812711c60a4468c90a911a100960af839d004a044426880e8822300940af81e3004607bc0888f4311c6325c1b188d5017608ba088c02502be07bc471816909860e740f180230dda0a9c337864104061adc2978451022230cc1b7829122a904461ce822b02220d7a101c6ed0cde190c80982031b8107be011822d02d3072c012c16903de1bb433981c518be08c41ce8025073a078c093815f1e8208d447241ef80e61bb411881e3070e07ba0b4c6ed02d20e1c339823103c609ac0f7c191105e0f420b4c6ed0ce6071462f823102be0e740f18169004b00940e6c4a119c105a6093839d04d63d0416e88e482bf0e740f1802300fa0d540f7816905220734339826b02a6049c7a0815f05ba02ec4ce41cd8d36008c03e81ef1b760a44578828b0502099c05c80bb148629343fd8a8c82d30d540b4807d02a6078c90981cd04ce2a2425a89b6839b1bb40e28c5f235a14ac0e641ef86aa05a40f181ef242624920f7c1e3123605a4492839d00460a446dd807d03de1d041358f411ad50d561aa81ca870304dc10b41cb873a072a1aac023098607bc116c539021638320f7c02305220a4c03e839d03c61bb44fb81ef07020dd20f7c153024e01f464b91ed1236267408b9229146e2a6482f40258dda14e401286b882d3008c19d84f70a960e740e581e30dda249c25d8153232e1bac0b483ff0bae0d7a0e5c0e903de04540a981e3038f049c5a040e983de03a447589b7099627040f185fd1b76008c376834712fe37d44e482eb1346)))) (q (q (ReplayFast.packedGroup 6 0x110c05b881a81830494042808d073a0d8c64b837306ea3d0436a857100220a14060845681471bbc87c852f1c0e02b40848153024a02340518db706de1b540f58b8b19622a1c58f80cf19d1028e3778e071c4e36ec0428125021243e4056852f0146325c6a98453245105d64dc839d024e05d446788890b82279c7a08b3c82eb26e4578839d0176235449e807d0b8235ac7a08a8a824b04940428e2715e222d405d891e824b389c1488d53051a36ec37786f90d76400c1804117824e03ac012888913cd03ae0938d5f13cd028e40c8c950ab2023c11991310af63082047ca3908ca325a046c6ef1c4e09ac0468223021243e43838e071d220de40ba900b0146023c4c440a38146446a047c6ef011a381c748870704be06240568dbb155a24b48aa408d811a00547138127011e0edc1218088811f023400a8e27024e0fac044408d84d6389c7a8808d04ce19cc5788c3d02721232046ce270dde36ec046852f0bee023c0928b40811f47bc7fd85f71ea209ac64a89e707da0fc49068d5f0c220612046c2670dde338c71385f704be36ec3608dc11fea0cac3fc4027804e274c10588bf13ae023c2998117125239344f889af079e03640de8e0f092e1ebc39380eb106602cc039808d1cd9045e4eb802713a61bac08b8197036643ac4dd81a58236329208bc08f13ae009c4e988bf17ae38741e789af074e146c4dd408f804e274c45f89d700a612e449483d912b5009e047898313ae22fc05789a7022e24a401389db0a5e02ec87589bb0a4a046c0d281271b7a02b20d2caa705222c8208bc8bf00ae23bc10c89d7015e389c4ed89a7011e260c4dd895b056237143ff80b31016394419d86a8815f023c4c1852d034a02bc0cb819b09f624a4066852904a236ec21240af839622fc0e188ef0432023c4c180af13b619fc4eb86e31d4226bc30580d9022e383c21487a70f5604dc39b86cf138a18cc4dd81cd089a12640e741cd839a276a08bc1a5117e070c47780af13b6023c4c189d7079e388c4948f711376086433f86e3022e42220e5c1a5117e070c4778219011e02bc4ed89d71d4226bc30580d912d604d44dd81cb08521c0c1e787351c4607364948f7114a1072e4eb88bf011e260c2968ea1135e070c0d2896b032e066c27e8929079e383c3d48771019a3944294833b021a346c80041a5917e3a844d780d9015e276c0e188ef011e260c36881a512d604d40e541a58d1e1b4436b81c311de02bc4ed8ea1135e023c4c181cd138a073c26081a4839f053c4778997039e35c45a08fcf1bf5073e0a788bf01b20c0c120895b2092351a0e6c6d1117e036409b81cb917e086471289bb1252149c08b819b0e7e20da0e1c08f130602bc4ed89d70dc622fc02b8929042a1f244dd40af93ae3a844d788bf0a5a023c4c18e271252066c301829f067602bc1e78e0f0f4e1cdc0e1811b1375070e45f8e271252085408581c301661092057c603053e042c296835c811f072c35f81cb03661a5c29684fd079e0c6c4ed8c1d011e24a460280af05c631ca0e5c9d70396276c4d381b30d2e22fc4ad860d01ae3b5c15889290ffa3604151826f068a0cda0e5c6970dde14bc1a386bc815f22fc10a89d70dc6256c06b8ed7010a3a844d78e0f05d227a48bd91610f5e1e943c487270ffa1d54075919d1a623cd2047c8bf13ae09bc4ad8d950ed236043d687fd1c1e0ac44d78ea10109022612f887480c72e3401cc92d1879005600a83f5077e325c1dd83c3159e0b1a00ac089011e024400a83bf1b76099c0e4803904be36ec1ce82c500c63424057888f1ec617646e48aad23d1072664a80848073099c6dd8091002a0eec1df83c3073a097c64b8af100720b1412b81c90ca60b1c5768aad13c20be20e4c48d10322ab46f7892c802b0a3400a8b94837f223c684404786c213b420783f50832332467585d3037e0a3402380a1172a0e5c54741bf96820a3416d8b94824b14e409241b58c721a8c3eb8775043a0c2c0af82f105de16ec12241a1837a182c1e7925d0fc5063e10f8029031d067676687d9100634a429086e30c16036476a8ff1202a20cc8ce80b903c10666114859f0b0e333434085ef0e8d065620b82fc83270b3c601417f8a1a31ea0b6c92d1749048e46688cb1192048c46341698336319a0b2ca5514c9056646d87a0828323640158912827709346858de08273092c880410f87920e7c4ca40a98bfa135c08240618152339a023c3bf008e018434c81810bee03348c140cf9e860cf2056c0ad22d6033c042807123d9039e09681a8815b039c725822300ae45740568193014a36ec383814122d60f445868f6d131245541488c10815b039c725916b035e158c0568dbb1032262487f8f250fd502b608785570ac606bc8b580e71c96054c032813b015a13c46e590fd1b7606548f68a8f1aba32e2056c1af15e2015c0568371131102b611181710bba06bc57880650ac645ac0738e4b015a04846b584071e4a32da056c0570a8e158c0738e4b027205641cc82e701f602b40da413b835e0194213856322d6039c72582231aee083409d415981ce392c8b582230272407c3f5413b95e200e46dd819515de33ac6648a4f1ac61e2c1f48364821f158c0d780e71c9636ec1ca8065021e2bbc09cc06501ce43f44c4410f80ae2b440b9898e81cf097c111818102fe05b424780c28193) (q (ReplayFast.packedGroup 6 0x48e1e3899281cf40145328c6b16d601fe5958bb480674014038813f01ce40140388497006625644ec910d193a08844e890ed0a3234045cf88bd07720e3431187b2806701c48028033060e125c03f812311b225745b182190dc632741108957109a14643d982010ae609f43118b9e8247401414d826f092e063c1e391871db6264a03fc89f1152345c038829b04de0c1c24b860d00fe22ec1108e51071232742f383e1230e107c64a84c1024501fe876884d0afe11f41998135026601fc1ee881b169d04fe8028111878e2632073c483194d038e00e812680cf0ea48968c84803b039c0888067005200744178d2f099e36ec0b88183159e0124061806b10b6263c0718467068e48e2073c067003a06041e3801d073a019c13081af0306030c07381b282770d1c29992328223060400e806704b20f1a033c18302f2019c1278d0901bf0d84010406782f2060c00e83bd030209b41458d10803b06040c1801d05b2470c37d817901b604fc2b68d0904da08340b881830052019c5aa81f309ca00f426a401d831609640e1818b030600a4417824f003a13446dd859b01be044427182a704990446024862502210126148804903523422088cdbb1a5e0d34088829b142a03f410781a681bf060c0c5824f003a13446dd81c30b36282c2658029105e34bc0e88625022203f40d48a9f10b6037c4c741119a123d5c3e240df80220834866811108aa11c423383e508da262200ec18b049e070c0c1801d05220a4c06f803d068e13547c18b0d0589037e0c5801d0526166c1408291175600a44178d2f038605c40c182c5069a2c3406f81f309aa1bcc62e82bd16aa32a40b18d0b131e107486640df815a0fd40e18281005220bc697818b030205c40c18153069a2c3419781f3057a037c17d81ed030a06b41a7805d1709037e0c1813b1bc210543cd898f01be433200ec1c30052007401e81cf0159007601481831a1203f454f8d2f0386062c6dd859b0536074c00e9141041e069c0fa41d38052060c3128a1b0a92073e1fa871e838706040c582592009062e0c5818121fd062e0c581c3039e3e1c68e826103a6104405641d3830633f20e7c1c304c2060c0b8806b01fa00a4268919908d236ec54f8d1d03a2216c85a898f0862119c64a89888387013c76e406b80d63ada0c5c1810306062c13681831b9a060413f828b0386296c5328b0d00460a5a0e1c02903160a2c13f828f02a6070c26880230c4a0a5c63d8bb1194631644048548838700a40c1818b051609fc147828d1b9a054c58681cf1ba625cc0e141cf8306062c6e68b0d051609fc147828d02a60a5c0e1cca318b22ec455f834e831709840c180c282934104587413f805205f481140b789a2130c05b84cd0de2158c7928c630cdd02de0a484cd0316199c03886f1027e1564093856b1ca245ac05b80848317041c09341498c7604fe0a48126819f033c1118057038e0e74130813f015a0a34147900b083e10bc1c5413f84ba392c130822300ae00f40e38bc31b72062c09f8b671256097413f84591a9e28f48f940cf8446071c1ce81c304c209740678ae90fd236e445183a310aa0b5c44540cf8386098402b803d038e2d9c067892a8387071c0e181cf04d2330a0e7ce4b14de0e748f090fe8387015c01e81c7039e2d9c48781c30b82249c1a189d8838f0e740e385c31fb1073e13481cd84c229c20e5ca65076231aa0e3c361073a01920e1d117174506f60108874836736ec16241a5856e38520ccc50709760e420b4c02306761bb41758347136a05a40d24155924e039448940f193b22574072c0d70915031e077898c815f031c05740cd8a6200f46dd80cd1c4a109472885290da20944740405981ca1c0c0aa80f100b1063e7c7919682eb170c0ba418998d60ebc2e18c0e830b0d9c5bf417584be2d9a0b6c5c316cd05860b68c4880cf019c1264061885e01820a7c7a10ca2053c77c84dd0646447c673414d8236071a0a2c30b06a1044e2f985ed02261bac3a287430e2634e40a28ed50ae6034c1eb41459b221f6469487d30f4a087405c8f7f1fe23fe47c2883282130c1c020826d22020fec1468108822716ec3048fb681d3121c06980d50006044c33b839d01d1049605d82ae810f0a440434117828a063a085c09109ad0426433847b04da013c25240eb803a3e4a067c27f02990306119808e816f32543ee8e9a814705846d6408d827a1024549403d807a042c29c8e0d140e00f60518ce10146023438380b716da00f46db8e27024e477c79780c10f420c6461e40b7814600f4713870723be033c6db91050609023601e80a3011a02dc339408d811a389c051870723be1bbc1348485166a417c067cce1024e0b9466c408d807a028c3838e270dde023409391bd00461ac405b8b351b6e36ec37c84a720ed02de2e78f40811b19c432384ea807b389c6dd808d014646f438380b7019e00f471386ef1b7602340518707016e033c1e683c50b560a442e68a34819f049c11a80cf16da05d48aa83eb01d5033e52c8116816f028c7138707024e08d44ce40a39c4e028c0938125016e325c91480b71c4e028c09380851b7627dc88283ef23d902de71380a3024e36ec6db89f7016e03068829076816f011c5788e270146049c0468db7006a3d0c36a80c1010a36ec5ca8ce919723364547835300ba33ac66681990e8e) (ReplayFast.packedGroup 6 0x253a001c957001e25244ae80230016256c001895112b222a425791970fae1f544088737028a21ec4a389130622022a001c00f12ae2574011895b001625644548853129202cc4a884af232e0d6c42e87d501a2080406980d500061cdc0da887b128e244c1888112801f255c454895912ba008c005895b12a212bc8cb87d7102205144a38311001e0a3405b400f92ae008c005895b12a212bc4548959232e1f5c4088145128e0c440078dbb017646542e0894b012203ac124824f014605bc06581a48177255c4a880230016256c25788a912b2465c3eb8811028a251c188808b1226054c429884f0176021200bc95d115225644a885191b221f5440589490cfe2d8c353400f801e005c13b85e081470e74051800b0052256c0028951105e12bc05b8c0701fa0bca051c00b0146256c002815304d225442578cf917362f2c54a89590b7a3f82051c00b12b600146cc80a304da3a5c05b845b0b9a128c317844512a502ee28d86eb07ea02ec31880e90249002e51688a9043a256c3748959109e214c46c84bd20720c7c3eb89470e5e045448981e90426059c7858201026225441e9851b01ea16f409287b300161e443e54115880609541a588d9007a36ec4a88119198e254c82884b90d822d048828781029d042e025895c820f0454187809f986a001458e404b9152256c4ac804b043a214c42788d9097a40e43eb87d310221e94516907919220fe40af8f9f1296254c2de85bb0d9a18d470285ed0e861d4c7958ff9129e0e1465c404b809608740148959013e041c089810b165e251a089c029043e050c47a8dc6813f0874183809f1fd6252c4a9809103b5042e24b810b022e257a083c0d1168e1fa424b8073091503e608c89508097244c4ac804b010a256c4298521109e08741a1905315b60f8c07c85f10cf6044c1d3894f07b6332207cce5912a903b608d8950816f3de4056c00514e1029e91a892d080e2aca049c36d081602c2024c049051609a403cc36100f1012604985cf04d2024c1de83c104c229c468480fd009236a4770404984d209846848a7101260ef46dd80491e9209bc12c83b507820d842dc80ad04f609dc22d8cf10b4e39a436f80b709ae029c01e80a118de434c0fb8a1d0c3e1ff46c082a312b9029e1e08093076a012412c8dbb1e9209a41308a711a1202b413d845b04ee33c42d38e6906c2029c37940b78f0229c2056c0fd00a211dc09440ab891a04e45784049851a09a40248a70812709a47c483a480f306f491c406d84d209ac248806d073a172c130826b238624b45de405d8b9e09a462f81c504c209ac2dc810301ee46b436f805c80db0c3452d405d80ba04140368079097630d443b9135017a183445440798942139c54a406d93a212ec61a8877017a22f202ec8ed11d6227c02e88d880d7173c13485b912c2040c07b8995115e252c4c9805d894247d2019c98d01de37743868fe100ba2f0200ed05d1632274a002c06d012600142b1801d237201e4019828b1bde131457b403380f201b4002801d016e36ec0498557006602ac0568e25024e03b409d806a815b02b42468c3c815736ec049803307ea25048f64079800a36ec0498033099e049c29d81e523da01e2036c0051b76024c0198e9f0c76041c099829c800b024c00e80ab024e077407c8323000a122403684d90626047a07cc0930156049c0f28781006600746738dbb085e107c07c411f812602ac6f78d11009e48e2055c11f015636ec019801d024604ee030841e8247060c1468048823f02ac014882f1a5e007409184c9023e10bc7ae839a824702ac0148d2f003a047c2178f5d15bd047e055801d041a060c014809316c2226c5c380c2815705f40148dbb012600cc4c78c4d0156482407ccc9500a502ae049817d005231344c7901d1b7600cc20f84f30a8a04ec035c17d005231344c7901d07160b2c0b8818305360c0419680ab00d63f3c2bc857101c5024e049882f01f236ec0198291103238344ce80931d3e0a2c00e80c3170e06a40968c3681f336ec019811f084a03e208fc0931a5e3a7c6dd80331c6a109439c828d037d03e640c808481db0a3474f8048812736ec0198093020e2062049c0331b76478c0424033803a0ecc1a4401d803a00cc14580928067013c00ec01d0066049a033c23b1776108c64240338066037c00e803301f209541348123052637bc1488497021a401403380ed1d4e2922033c691060e019c56e808d16560ea45e0408d827a023408f4067860e1a440c0912d00ce32aa0c0cb5316fe2e8c28a8ba481f303e40bc80c282c7063411d40f980660074091829305220444019801d1bde004c79181a90252288407c822b19122db209fc157158d048e00a81a2806700cc91c411198462b140a48407189103ee7a4880514a63062073c1d9053606a4071c00d001e069c126403381c6095400e8033007a008c25c8383063100ce03880e3020e0a6c00e803300a205e41288ee10f023dac07c80e71a1e2f6442484e104421004535842106d6179c22f83f281cf007477080fb02f201440ee8beb059233c43bf8434806701c4071810704aa09a41338307003a04342cd90050066039c08883c71329044614d81110a02125c099812312ae257446c8b6321da086c7e4884d04f210fc4a9812f0895048e13784970246063c1e388ae8267394429d84470391))) (q (q (ReplayFast.packedGroup 6 0xc41408291001609644978033000a003468e8eb71f0e0c6c1ce8dbb00b2017c8969139080e137a006c00b001a0e7412c8031035224bc01980fd04b227ac01582911e0a00146dd82390d2208ec3a6878f002601bc18d805f00b244e423f84de802700140938def002627bc3f9817b22e62672006c00b04b227ac17180310352003401582911e0a24bc0028dbb04721a442dc8033021a3e1c02e8f251f9e44e426f80ef064e019c1398623075a2f9202fc7010522016202ec00b006600c47c38fcf064e0c6c6dd829100b247b41b4400b8062001401583cd001501666568ae10ef22f6a005c0310352003411c802b04da083c1268239005609b401880051b762dec1488f0504761d1c3ad81a9001a012c4ca859b041e00cc07e82fb0006038c3068059063611c41a383451332049c0a980a5132602a437986251bfe002c2ef912d1f5e292a02cc031047200ac13681a9000a36ec0258831179e144c02c812700ca029489684610726265a02cc02b0472004c08840338062001402c805d1a3a3adc0fa857b00be06a400683450b9e00146dd82390d22172c12c802b024e054c2228f250065017e018800500b2017475b8d1d0c5207d402f8da1068a049a02fc03100b200140d4800d0b9e00ac792806d21b101762e7825913d603dc8cc805d00d60a6202cc0250061012e0158a2680630a4402f805900e200c4380804b2259017e02c803104d201c40158a2700c6017c1d78ce880bf00ac6b58369170e28ea018c05904d201646558239005600c4038869104761d1c69a805f04aa2d045708bbb00b6091c17181f519320a041ab80f30d4a2f6a031c02b2009017e0158a7a80b300ac11c893b125a36ec0b08c23158a101c02c82ed00c50166203802b0472188c4838149075e47cc0d88c468097206464a920f011d00ae1338039005630f2021cac71222122a015c043035206b2014caa716921de45894025800a19ca00bcba107f603942954001800618340488029043e076c5e18001209e00ac45588b7117e1bac31c84a3002e203477940178ee61f8c8648eab0cf20f9c45640018122076c1ce8003005600040128059092e012c183801680b300ac10e80d70c1a0e741fe8087025e14046c8805f1de23ecc93487d3005a360438186211b2a016c2ea80810e161d6c69a809d1e6a1e2444c811d1121012e10e80d70c1a465c1ad91f5031e122c7be87d70fa6161c01687751b0218842d0805b01021c2c389875b1a6a1fc479a87890b8a047486489c6804b035c04a8041092e0d6c0c780b304de0a72000c0d71a3e00041a5825d012a125c1ad818f016609bc06e40178122087c0148bc304e201043f48289051633443fc400f8a42003c1a0800a801f1bac06b85211d9a002c02f85730fa6066c05c80b500b22af2005c60d01ae49a402f8ef11b2217b401687d31b020a94151805b15ca1d840404003800600f400584051b7633aa005c9510006005c24b91731226256401e895d0dc6002c46c84b7015e0fdc4aa400b9152003c4a58003002e125c8b98913042a002c01e895d1cc64574296895b0e76255200bc003001e252c1fa800b007a257400b87e7098245cc4898b3b0a4e028466d83611d0e099409381731a89005e001803d12ba25642a58953002e244c0a08bd1019a256c04d8954802f254c001800f1296256401e895d0dc622a410a801711b200944aa852d231e331c4ad4025800600f44ae852712a6002c461844120f61f1a00bc00f1296000c01e895d1cc631d4296894712aa230c3dd863e801f002c001803d12ba2564454854b004a003c4ad801712a638bc40b880f0e621e1c3db880b0096050429388c305a211bc4aa8949087e42ea025c21900fa421200bc959001e256c2e08003007a257437188a90a96005c0db814100fa05aa00bc003004a005c2628ce0802f0534489400f802e000c025800f12a62834093400f9152009402588d90432000c378800b007a003c4ae404ba2ba000a012c003096612d44ad915d11b1005e0058b40801f04dc095872d0f86003c4a78ea11c4a25544618912801f03641bf400b81f22544001854b02360502001c95700060cec005895b02160d2c1a389131292376c4a8400b9152002c18b800f12ba0754012894a801f255c001869b002e0d1448980ed0016003c2db894a801f255c4ac86eb1152000c34d8017068a244c290833b157a065c32d89551d9a1f5440587d70f6a1f4c4a886a7095a1b2471f843f23a206844a7400b92ae22a44ac86eb00060cec46c800f12ba005c1a2891303d2148455e81ff1886003c4ae89570006005c1a289131d9a1f5440587d70f6a1dc4397833b03d22364435852106362544258821b0ace2b9c35384730cf6002a007c957115225643758003067636ec0f18347122607a44a4819b0cb62b540b48052801711fc311878b05c21db415a40038016255c00180b30d36005c025800f11b208dc48980ed1f49003e059869b002e012c4358913001e191c189814b003e118a005c95700061a6c00b804b0016022c18988d90132028c2528867049e29c2051c6470626052c086800508d63b9c8878dc900262544258809e813323640f889128117255c001800b11b2003e4a38309026a3f1c4a8400b92a2000c4ab804b062e022c48989591152087434d81530ca60d0c08d877d1642067404c80db08ce) (ReplayFast.packedGroup 6 0xae00280350ca600340154021801a19cc008c291001a00c400884970042000c017801b0067413409f9100805f2dec0028497073a054c264801b005e24ec0b080a7246a26e40418157136d0086006807880230f340068361002200840194011806200340c884d704a2004412d8f56806700040ae865711dd00c60068031000a133c2608079005e2db400d4031879a003463b80a510ea37bc02881a9074100be00084930ff100ae1d9801b0002290c5c88b0b1702312c79c40298002023200dc00116c9006601e81c71ed9004e60488408023000401c8b8e801b0974005c0011729002621d83df0575000600482390002030a004c00d04aa09a4000802b0472002c0048013000a0a44008401380020a44902401198d605945da890916550026134800b04aa01c400480050056289c019400b801a09a412a8001005608e4004800b000a31ac0b28bb507aa301a006c0010325002e06f800997fa00060058001009a08e4004800d035229c2006c00900160004023804d009209540d4801080130a44000c001001601240068255001205e4008c02b0472445c0d58a6518d6072c03f4009801608e45018fd88003002c0bc8001001a0954005804900e200ac11c803502c61d1c3a68d350e2200441718009073a324c009802b178e0f545474009801a004418982e300e2002c024802b047200d40b187471a6a0024000828104aa00a40ac88f7192500460068071001601240158239006a058c3a687110012000412a83190ca600441ce801313c22f1a009cb41005633e454d802f17990046006807100120c64000800b00920a04008834500260064378801a80332cd42ed8019012d004e5a0802b1506357a004c00b04b600341888001050201c40158e2d006200f4004831b002500c60068071001601240158239006a058c3a587f7000238b41888281003600240188cea8037002c18d8347068a006c639850d17ce34043bc8afe80272bc45f1877919d5004615f8fe7058100261a6821f19a100060068071001600ac5018009062205dc0c390cb195e084400081d7099e004407080131b961b5403085570841004e267802b00ae01245a08151131a046c48c40119bda433416185711dc90006006800902ee0c448658187042207d418b815300e2002c024802b0472280c01a81630e961fdc140818d0022004c6758031140200041a2801b007201a2000c15300160d3414a90b3234e00041fa84310a2e34fc5ef403180161a6c1a3829507ea38f45f140138016003400881772196061c10881f502a60124015823922821b4c36d8a81234e37b41a38345003647442868068802305dc8658187042232bc03883b30daa089c5af806100221ad42104011946610cc36e4009801a01c40058a030502095400880130632002400582e3009200ac11c803502c61d1c69a803e80530b8c005804906360adc15c802880130b8c038800b1406002c36a83f5009200ac11c803502c61d3438c87471a6a2d0468c81b70062002405f804b1605004e038800b0092280c3298afb062619ac3a084cd2196016401e802b047200d40b1874d0e322d040a88999132a357c67581b70be6004a02cc6d90daa16bc5028225084100c60158239006a058c3a687190e8e34d4674802b047200d402582471e6e2ea2014c0291606340c3bc8be880532d040158ceb00961de45a8844880230034038800b009200ac11c8a03006a058c3a38d350502095401880110632137417183b3007d0046038800b009200ac11c8a03006a058c3a687190ca62bec1898ff518e600a40db8345057e0a54160801107ea15c46a5839d0766004e0098b031e6e2fa2014c071069a143418d8d190051012e0158a2f0f122ae201fcc87178d00e61a68f0f0a1900c60068071001601240158239140600d40b187470dee0a0412a822500620c6426e84d905ee0bd41d98475092a20c41a28ce91a320e3c51b4031801601c4024802b0472280c01a81630e8e358c3298afb062619ac0fa8039003648bc018403983ea002c02481630e8e358c1a38031857e31b466882950202109c218843307ea29ac1ce8c0d00274084732400d801605e401c400b8016003407e84db002600c4134825500e200ce01991ed2259002e0058031007e445c90c403f801a004c018826904aa1c04019c02b194232ac53d83d51775004e0098031801a002c018823900560014038826916f6095488b8c5914ca2c845da805b0e0204643864031800a0034134800b005608e43f24013801a09a4025400d8016003407e802b002636ec11c80b7006600fc7c6874d0062096407d805905060b545628c49080e35245874031801603f401580131b7608e4136859b041e039a009c013001600c412c8033007e08e46dd8691016e00ac11d874d00b20b5452d8baf189235245878fe10c460fd40a9906915e101663888a65075a2ed47a68c14806300c411c801301fa002c6dd804b006644b41fa81a9153e04b41624033966e3162018c0050027002c006c23914e1002e018800d1a3a15dc86581f51d6e00146dd8239001609a45bd80fd15020c1c086833b055200ac0018345024e20bc0a98a3f1b4203441e68399021e0e7c16f876f1b020a947f080c6801b00c4002800b07d6002c188825504d200c4002802b024e3dac6f783451f9e20c40ac85770fe60e641cf898c8017)) (q (ReplayFast.packedGroup 6 0x34bc216400380160a2c12f800d000e010400080091332000c2fe8001132a054c457899310ca218400789188013002c12f828b001a098400481c718710026005825f05160034003804100060984127828f001200f401185fd002203ac43c859118fe1834827912f21d6009c448888d1b0e077a008c00b0516097c000816c8013002c12f828b001a001c020800304c209fc000800912563e840088223019e392c00c84d10de203241cf40118bfa356c8768c1f11f200441a189d9112a22641044011924e212c4238208801309840ba400780020034005828b0006001c61e824f12c2295c4f58023133200544708105132a18344c98865115e21842508dff00e9001e005826104fe0a34145825f001a0004003803d0012296c008801700fa431c009921a802f00f460f801311820cfc45640138442106c0278de68013002c11f826104be00040048a3d000a470c51340098016097c1458009220200341278d1b13d6000c06b8013209a098463585c111dd004e187807d138a299416b801a800f0024005825f001a0004082800714b6004c201801709ce23bc64888ec802f01f455288bf020e2292009c00b04be00340098007820a0024001800b049e0034000904d000e4404563860d00fa44bc4774009801608f4130827f051a0a3c145825f001a00040118009002a005c52d8011003a01f400f88c0803b431c00e921a803f0cfc60f88ad003b08843578de6802f008c00b896d11e1006e2548380802f05d412f834306be08842e18bd90a760484042401584c2221a004c00b0516008c12f800d0012004e52d801300020034005828b04c2004412f8a5b020a000c13f833f002e486c27388ed107e210c2778015113d005e03e88bb0976382c04f401184be062452d400980160a2c01180110012004e478807d11810026008810500160a2c011800304fe0004009889f00120cfc90d84e711da20fc42184ef002b3e840cc8a6c80130044009889f00ee01ec00180d700020034005828b04c200240db81050046097c63581cb09ce23b442190ed164e17443068dff0b7e063c7be87d31ef6323c6c0877b1e36067c19282a480270044006800b0516093c130800904be01f4084401180160a2c011801111e2275446084bb01e10046005828b04be299416b800d04fe093c00181050046000419f801121da004c44f921b11da13bc06b8fa10332122a009cad9097604bc43380168023002c11e8261049e0a2c006852b12fe191c313847b003e07f468685a88013008c12f80090026299400888f08027307c6ad90c705ae43b405e40098046097c0048013183e01f4863401384be008c0048105002223ac46885211be613ba008c07d02b60fec57e8b208013299460f8d5b218e0d0c25d8154800f413456391011a36035c4f581c109150006000826b000d000600080110012001c6dd801304c2342412c80fd002a0a0c07d90a2802b000400380090b9e36ec008801304c230f468d8d0901fa17342e4829b0f02069a009c007002200240e64001800e09840048011000e02b46cc8a711a1203f42e68259187a00040378e97087100060048d09000e02b42e7804903ea0002008c00704c200240098c3d000e00242e78d1b0206000c0088005052201246dd80150052049a00ac9110065004e00382590022001402480090b9e30f40098347002a03fc07e81470003000484a401580de0afc0614013800e0124004829104b230f400880050b9e366426b85cd0b920a041a68339035220bc497812d00024254052810308ce3002008c28b10ea002613480078012001c0068024801336ec008800d187a28f463740079b760e740068011002a0024201801b0006004c146827f1a36413411f823d049e0b8c3069101016227ac06b8021020a00745638911091615547be8fb10fa6161c6c082a5000e181c63780051479008611f8d1b13d608f41468dbb04422f645b682870a760dec15d8195091a013c06040139b7600340089238801336ec00a8011001a002c12f828d04fe006c68d8359047e08f412780ab001200145b68a3d0075002605883cd0796024c00481fb024e0cc400981ba800300046ee401580220e7400681530036008424b8015099e01042fe802b000a093c001802f005a0b8c3c18a3d1b7e29946358c590e0a2ed2016d04f0b2221e406b91f50c1a465c7be848b06b61f4c2c3802d1b02188402d85a101021c2c3898d350fe21e2418585c4805f00ac00d824f047e008400a800d000a36e4146827f0022010426785fd092e054c1ce83b31b6e0fd401780eb065e1e0c0498481147a05fa017c003209e164443c80d723ea063c8cb8f7d15e2214424590210fa6161c016890505a61dec38781f90e2e0d4c62d402b801a00440568021a3b20044006802104be064402281a91a210086008800d08260dda00dc00d187900460088015001a19cc1488011002a003461e825f00e6095c0488d1b000627ac010803d0112037c00d802983ce45cc014848c8037095c2d1801a8043440406b80432099006e1a6832905fe1b5c272401185160034008800510e900460088347001a00f433980210006006c68d8033179e2442010c00d079a06441b0803680230a2c000800d05220044010800509a61334263802b00aa09b40dc8aad078e2c9418a824900a6119c21280c5083e10dc112842f1489) (ReplayFast.packedGroup 1 0xd187a0024005825f051600340038041047a093c1478001000a000c01180eb1619001612f800f161a422c00280a4801f088c12f84d115d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26483 : (runProg 6 (evenMask 217) (s26483,get4 s26483 0) p26483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h40 h58 h84 h86 h88 h104 h106 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6649 u40 40) u58 58) u104 104) u122 122)
  have u95 := (R (R (R (R Z6650 u40 40) u58 58) u104 104) u122 122)
  have u47 := (R (R (R (R Z6651 u40 40) u58 58) u104 104) u122 122)
  have u111 := (R (R (R (R Z6652 u40 40) u58 58) u104 104) u122 122)
  have good : Claims4 f s26483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z5803,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,(R (R Z7615 u40 40) u104 104),Z1934,Z1934⟩,(R u86 Z2797 86)⟩,⟨⟨(R Z165 u20 20),(R (R Z4537 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z6853,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2217,Z7736,Z2217,Z2217⟩,(R u63 Z3136 63)⟩,⟨⟨(R u65 Z446 65),Z5025,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u95 95),Z7034,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2348,(R (R Z7851 u58 58) u122 122),Z2348,Z2348⟩,Z3326⟩,⟨⟨Z606,(R (R (R Z5660 u32 32) u96 96) u120 120),Z606,Z606⟩,⟨Z1788,(R (R Z7258 u40 40) u104 104),Z1788,Z1788⟩,(R u113 Z2538 113),Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z6714,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1974 u104 104),Z7650,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u49 Z2927 49)⟩,⟨⟨(R u65 Z221 65),(R Z4741 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1150 u24 24) u31 31),Z6889,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2247,(R (R Z7762 u58 58) u122 122),Z2247,Z2247⟩,Z3197⟩,⟨⟨Z496,(R (R Z5142 u32 32) u96 96),Z496,Z496⟩,⟨Z1465,(R (R Z7121 u40 40) u104 104),Z1465,Z1465⟩,Z2364,Z3394⟩,⟨⟨(R u15 Z634 15),(R (R Z5720 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,Z7290,Z1821,Z1821⟩,(R u49 Z2598 49),Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4078 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z6755,Z917,Z917⟩,⟨Z2084,(R (R Z7681 u58 58) u122 122),Z2084,Z2084⟩,(R u127 Z3045 127)⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),(R (R Z6975 u40 40) u104 104),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2273,(R (R Z7798 u40 40) u104 104),Z2273,Z2273⟩,(R Z3228 u122 122)⟩,⟨⟨(R u79 Z543 79),Z5183,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R (R (R (R Z7157 u40 40) u58 58) u104 104) u122 122),Z1510,Z1510⟩,(R Z2395 u106 106),Z3464⟩,⟨⟨Z691,(R (R Z5739 u32 32) u96 96),Z691,Z691⟩,⟨Z1860,(R (R Z7369 u58 58) u122 122),Z1860,Z1860⟩,Z2664,Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4513 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z6829,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2141,(R (R Z7704 u58 58) u122 122),Z2141,Z2141⟩,Z3096⟩,⟨⟨(R u79 Z344 79),(R (R Z5002 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u26 Z1313 26) u58 58),(R (R Z7000 u58 58) u122 122),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2300,(R (R (R (R Z7826 u40 40) u58 58) u104 104) u122 122),Z2300,Z2300⟩,(R u63 Z3265 63)⟩,⟨⟨Z585,(R (R Z5598 u32 32) u96 96),Z585,Z585⟩,⟨Z1712,(R (R Z7226 u58 58) u122 122),Z1712,Z1712⟩,(R (R Z2504 u104 104) u111 111),Z3524⟩,⟨⟨Z713,Z5757,Z713,Z713⟩,⟨Z1905,(R (R Z7471 u40 40) u104 104),Z1905,Z1905⟩,(R u113 Z2739 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z5812,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1944,(R (R Z7629 u58 58) u122 122),Z1944,Z1944⟩,(R u63 Z2811 63)⟩,⟨⟨(R u84 Z177 84),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u86 Z1112 86),(R (R Z6864 u40 40) u104 104),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2224,Z7744,Z2224,Z2224⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z452 65),(R Z5040 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),Z7043,(R u26 Z1397 26),(R u26 Z1397 26)⟩,Z2352,Z3341⟩,⟨⟨Z611,(R (R Z5708 u32 32) u96 96),Z611,Z611⟩,⟨Z1798,(R (R Z7271 u58 58) u122 122),Z1798,Z1798⟩,(R u49 Z2544 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z6726,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7659 u58 58) u122 122),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z6900 u58 58) u122 122),Z1235,Z1235⟩,⟨Z2251,Z7766,Z2251,Z2251⟩,Z3201⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5146 u32 32) u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1479,(R (R Z7130 u40 40) u104 104),Z1479,Z1479⟩,Z2368,Z3418⟩,⟨⟨(R u79 Z648 79),(R (R Z5724 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1828,(R (R Z7306 u58 58) u122 122),Z1828,Z1828⟩,(R u113 Z2622 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4146 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R (R Z6763 u58 58) u122 122),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2107,(R (R Z7687 u58 58) u122 122),Z2107,Z2107⟩,(R u127 Z3056 127)⟩,⟨⟨Z291,(R Z4871 u72 72),Z291,Z291⟩,⟨(R u26 Z1289 26),Z6984,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2277,(R (R (R (R Z7802 u40 40) u58 58) u104 104) u122 122),Z2277,Z2277⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5443 u32 32) u87 87) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,Z7168,Z1536,Z1536⟩,(R Z2400 u106 106),Z3489⟩,⟨⟨Z695,(R (R Z5743 u32 32) u96 96),Z695,Z695⟩,⟨Z1868,(R (R Z7387 u58 58) u122 122),Z1868,Z1868⟩,(R u84 Z2683 84),Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4517 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z6836,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2149,(R (R Z7711 u58 58) u122 122),Z2149,Z2149⟩,Z3114⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5007 u32 32) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R (R Z7017 u40 40) u104 104),Z1356,Z1356⟩,⟨(R Z2319 u47 47),(R (R (R (R Z7831 u40 40) u58 58) u104 104) u122 122),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3270 63)⟩,⟨⟨Z590,(R (R (R Z5605 u32 32) u96 96) u120 120),Z590,Z590⟩,⟨Z1737,(R (R Z7237 u58 58) u122 122),Z1737,Z1737⟩,(R u49 Z2522 49),Z3542⟩,⟨⟨Z717,(R (R Z5771 u106 106) u120 120),Z717,Z717⟩,⟨Z1913,(R (R Z7487 u58 58) u122 122),Z1913,Z1913⟩,Z2750,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5843 u106 106),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1958,(R (R Z7636 u40 40) u104 104),Z1958,Z1958⟩,(R u127 Z2846 127)⟩,⟨⟨(R u84 Z187 84),(R (R Z4547 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z6873 u58 58) u122 122),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2238 u111 111),(R (R Z7750 u40 40) u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u26 Z465 26),Z5052,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u84 Z1428 84),(R (R Z7067 u58 58) u122 122),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2356,Z3357⟩,⟨⟨Z615,(R (R Z5712 u32 32) u96 96),Z615,Z615⟩,⟨Z1810,(R (R Z7275 u40 40) u104 104),Z1810,Z1810⟩,(R u49 Z2551 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z6731,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2019,(R (R Z7666 u58 58) u122 122),Z2019,Z2019⟩,(R Z2961 u122 122)⟩,⟨⟨Z244,(R (R (R Z4850 u32 32) u72 72) u96 96),Z244,Z244⟩,⟨(R u26 Z1245 26),Z6915,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2255,(R (R Z7776 u40 40) u104 104),Z2255,Z2255⟩,Z3213⟩,⟨⟨(R u15 Z513 15),Z5156,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1494 u95 95),(R (R Z7136 u58 58) u122 122),(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2378,Z3437⟩,⟨⟨(R u79 Z659 79),(R (R Z5731 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1838,Z7344,Z1838,Z1838⟩,(R u113 Z2634 113),Z3697⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z6807,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2130 u106 106),Z7692,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3063 127)⟩,⟨⟨Z300,(R (R Z4910 u32 32) u96 96),Z300,Z300⟩,⟨(R u26 Z1294 26),Z6990,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2287,(R (R Z7816 u58 58) u122 122),Z2287,Z2287⟩,(R u127 Z3248 127)⟩,⟨⟨Z562,(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7181 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2477 u47 47),Z3498⟩,⟨⟨Z703,(R (R (R Z5747 u32 32) u96 96) u120 120),Z703,Z703⟩,⟨Z1873,Z7412,Z1873,Z1873⟩,(R Z2694 u120 120),Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z4522 u32 32) u96 96),Z139,Z139⟩,⟨Z1038,(R (R Z6841 u40 40) u104 104),Z1038,Z1038⟩,⟨(R Z2160 u58 58),(R (R Z7722 u58 58) u122 122),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u1 Z408 1),(R (R Z5011 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1366 u31 31),(R (R (R (R Z7021 u40 40) u58 58) u104 104) u122 122),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2329,(R (R Z7841 u58 58) u122 122),Z2329,Z2329⟩,(R u127 Z3296 127)⟩,⟨⟨Z595,Z5623,Z595,Z595⟩,⟨Z1757,(R (R Z7247 u58 58) u122 122),Z1757,Z1757⟩,(R u113 Z2527 113),Z3566⟩,⟨⟨Z721,Z5777,Z721,Z721⟩,⟨Z1922,(R (R Z7581 u40 40) u104 104),Z1922,Z1922⟩,Z2764,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z5858,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1969,Z7644,Z1969,Z1969⟩,Z2870⟩,⟨⟨(R u1 Z200 1),(R (R Z4551 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1120 86),(R (R Z6880 u58 58) u122 122),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2243,(R (R Z7758 u58 58) u122 122),Z2243,Z2243⟩,Z3175⟩,⟨⟨(R u26 Z475 26),(R (R Z5138 u32 32) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z7106 u58 58) u122 122),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2360,Z3378⟩,⟨⟨(R u15 Z619 15),(R (R Z5716 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1815,Z7283,Z1815,Z1815⟩,(R u113 Z2577 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3931 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z6745,Z864,Z864⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7670 u40 40) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u63 Z3025 63)⟩,⟨⟨Z258,(R (R (R Z4854 u32 32) u72 72) u96 96),Z258,Z258⟩,⟨Z1274,(R (R Z6931 u58 58) u122 122),Z1274,Z1274⟩,⟨Z2259,(R (R (R (R Z7781 u40 40) u58 58) u104 104) u122 122),Z2259,Z2259⟩,(R Z3224 u122 122)⟩,⟨⟨(R u15 Z524 15),(R Z5173 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1499 u95 95),(R (R Z7144 u58 58) u122 122),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2388,Z3455⟩,⟨⟨Z680,(R (R (R (R Z5735 u32 32) u96 96) u106 106) u120 120),Z680,Z680⟩,⟨Z1852,(R (R Z7355 u40 40) u104 104),Z1852,Z1852⟩,Z2647,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4428 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z6820,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2135,(R (R Z7696 u58 58) u122 122),Z2135,Z2135⟩,(R Z3092 u58 58)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1302 26),Z6996,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2291 u106 106),(R (R (R (R Z7822 u40 40) u58 58) u104 104) u122 122),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u127 Z3254 127)⟩,⟨⟨Z574,(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),Z574,Z574⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7215,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2493,Z3506⟩,⟨⟨Z708,(R (R (R Z5751 u32 32) u96 96) u120 120),Z708,Z708⟩,⟨Z1896,(R (R Z7446 u40 40) u104 104),Z1896,Z1896⟩,(R u113 Z2727 113),Z3761⟩⟩,⟨⟨⟨Z152,(R (R Z4530 u32 32) u96 96),Z152,Z152⟩,⟨(R u86 Z1058 86),Z6846,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2198,Z7728,Z2198,Z2198⟩,Z3124⟩,⟨⟨(R u65 Z434 65),Z5017,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R (R Z7030 u58 58) u122 122),Z1376,Z1376⟩,⟨(R Z2343 u111 111),(R (R Z7847 u58 58) u122 122),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3319⟩,⟨⟨Z602,(R (R (R Z5656 u32 32) u96 96) u106 106),Z602,Z602⟩,⟨(R Z1762 u106 106),Z7253,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2533 113),Z3579⟩,⟨⟨(R u15 Z727 15),(R Z5797 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1930,(R (R Z7590 u40 40) u104 104),Z1930,Z1930⟩,Z2787,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5805,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1941,(R (R (R (R Z7617 u40 40) u58 58) u104 104) u122 122),Z1941,Z1941⟩,(R u86 Z2799 86)⟩,⟨⟨(R Z167 u20 20),(R (R Z4538 u32 32) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z6855 u58 58) u122 122),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2218,Z7738,Z2218,Z2218⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z447 65),Z5034,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u95 95),(R (R Z7035 u58 58) u122 122),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2349,(R (R Z7852 u58 58) u122 122),Z2349,Z2349⟩,Z3327⟩,⟨⟨Z607,(R (R Z5661 u32 32) u96 96),Z607,Z607⟩,⟨Z1789,Z7262,Z1789,Z1789⟩,(R u113 Z2540 113),Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),Z6719,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1975,(R (R Z7651 u58 58) u122 122),Z1975,Z1975⟩,(R u49 Z2930 49)⟩,⟨⟨(R u65 Z225 65),(R (R Z4744 u72 72) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z6894 u40 40) u104 104),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2248,Z7763,Z2248,Z2248⟩,(R Z3198 u58 58)⟩,⟨⟨(R Z506 u90 90),(R (R Z5143 u32 32) u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1470 u31 31),Z7123,(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2365,Z3395⟩,⟨⟨(R u79 Z645 79),(R (R Z5721 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1822,(R (R Z7291 u58 58) u122 122),Z1822,Z1822⟩,(R u49 Z2609 49),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4079 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R (R Z6757 u40 40) u104 104),Z934,Z934⟩,⟨Z2099,Z7683,Z2099,Z2099⟩,(R u127 Z3049 127)⟩,⟨⟨Z282,(R (R Z4861 u72 72) u106 106),Z282,Z282⟩,⟨(R Z1285 u90 90),Z6977,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2274,(R (R Z7799 u40 40) u104 104),Z2274,Z2274⟩,(R Z3229 u122 122)⟩,⟨⟨(R u79 Z544 79),Z5186,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1519 26),(R (R Z7162 u58 58) u122 122),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R Z2396 u106 106),Z3465⟩,⟨⟨Z692,(R (R (R Z5740 u32 32) u96 96) u120 120),Z692,Z692⟩,⟨Z1864,(R (R Z7376 u58 58) u122 122),Z1864,Z1864⟩,(R Z2670 u20 20),Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4514 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1010 84),Z6830,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2143,(R (R Z7705 u40 40) u104 104),Z2143,Z2143⟩,(R Z3097 u58 58)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5003 u32 32) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1341,(R (R Z7009 u40 40) u104 104),Z1341,Z1341⟩,⟨Z2303,(R (R Z7828 u40 40) u104 104),Z2303,Z2303⟩,(R u63 Z3266 63)⟩,⟨⟨Z587,(R (R Z5599 u32 32) u96 96),Z587,Z587⟩,⟨Z1723,Z7227,Z1723,Z1723⟩,(R (R Z2505 u104 104) u111 111),Z3536⟩,⟨⟨Z714,Z5759,Z714,Z714⟩,⟨Z1906,(R (R (R (R Z7473 u40 40) u58 58) u104 104) u122 122),Z1906,Z1906⟩,(R u113 Z2743 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z5813,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1955,(R (R Z7631 u58 58) u122 122),Z1955,Z1955⟩,(R u63 Z2814 63)⟩,⟨⟨(R u84 Z181 84),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R Z6866 u40 40) u104 104),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2235,Z7745,Z2235,Z2235⟩,(R u127 Z3153 127)⟩,⟨⟨Z455,(R Z5041 u106 106),Z455,Z455⟩,⟨(R u26 Z1398 26),(R (R Z7046 u40 40) u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,Z2353,Z3351⟩,⟨⟨Z612,(R (R Z5709 u32 32) u96 96),Z612,Z612⟩,⟨Z1800,(R (R Z7272 u40 40) u104 104),Z1800,Z1800⟩,(R u49 Z2545 49),Z3632⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z6727,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7660 u40 40) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),Z6907,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2252,(R (R Z7767 u58 58) u122 122),Z2252,Z2252⟩,(R Z3202 u58 58)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5147 u32 32) u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1480,Z7132,Z1480,Z1480⟩,Z2373,Z3420⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1832,Z7321,Z1832,Z1832⟩,(R u113 Z2623 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4147 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z6783,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2108,Z7688,Z2108,Z2108⟩,(R u127 Z3057 127)⟩,⟨⟨(R u86 Z292 86),(R Z4874 u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u26 Z1290 26),(R (R Z6985 u40 40) u104 104),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2278,(R (R Z7807 u58 58) u122 122),Z2278,Z2278⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5454 u32 32) u87 87) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),(R (R Z7169 u58 58) u122 122),(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2454,Z3491⟩,⟨⟨Z696,(R (R (R Z5744 u32 32) u96 96) u120 120),Z696,Z696⟩,⟨(R Z1869 u104 104),(R (R Z7391 u58 58) u122 122),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u84 Z2688 84),Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4518 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z6838 u58 58) u122 122),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2151,(R (R Z7715 u40 40) u104 104),Z2151,Z2151⟩,Z3116⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5008 u32 32) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,(R (R Z7018 u40 40) u104 104),Z1361,Z1361⟩,⟨Z2326,(R (R (R (R Z7832 u40 40) u58 58) u104 104) u122 122),Z2326,Z2326⟩,(R u63 Z3272 63)⟩,⟨⟨Z591,(R (R Z5606 u32 32) u96 96),Z591,Z591⟩,⟨Z1750,(R (R Z7241 u40 40) u104 104),Z1750,Z1750⟩,(R u49 Z2524 49),Z3543⟩,⟨⟨Z718,(R Z5772 u106 106),Z718,Z718⟩,⟨Z1918,Z7567,Z1918,Z1918⟩,Z2753,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z5846 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1959,Z7641,Z1959,Z1959⟩,(R u127 Z2849 127)⟩,⟨⟨(R Z189 u72 72),(R (R Z4548 u32 32) u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z6875,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2240 u111 111),(R (R Z7751 u40 40) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3164 127)⟩,⟨⟨Z466,(R (R (R Z5091 u32 32) u87 87) u96 96),Z466,Z466⟩,⟨(R u84 Z1429 84),Z7078,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2357,Z3359⟩,⟨⟨Z616,(R (R Z5713 u32 32) u96 96),Z616,Z616⟩,⟨Z1812,(R (R Z7276 u40 40) u104 104),Z1812,Z1812⟩,(R u113 Z2568 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z6738,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,(R (R Z7667 u40 40) u104 104),Z2022,Z2022⟩,Z3018⟩,⟨⟨Z247,(R (R (R Z4851 u32 32) u72 72) u96 96),Z247,Z247⟩,⟨Z1254,(R (R Z6916 u58 58) u122 122),Z1254,Z1254⟩,⟨Z2256,(R (R Z7777 u40 40) u104 104),Z2256,Z2256⟩,Z3217⟩,⟨⟨(R u15 Z517 15),(R Z5158 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1495 u95 95),(R (R Z7138 u40 40) u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2382,Z3439⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5732 u32 32) u96 96) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1846,(R (R Z7346 u40 40) u104 104),Z1846,Z1846⟩,(R u113 Z2635 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4327 u32 32) u87 87) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),(R (R Z6811 u40 40) u104 104),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2131 u106 106),Z7693,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3071⟩,⟨⟨(R u15 Z302 15),Z4912,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1296 26),(R (R Z6991 u58 58) u122 122),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2288,(R (R Z7818 u40 40) u104 104),Z2288,Z2288⟩,(R u127 Z3249 127)⟩,⟨⟨Z565,(R (R (R Z5458 u32 32) u87 87) u96 96),Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7187 u58 58) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2478 u40 40) u47 47),Z3500⟩,⟨⟨Z704,(R (R Z5748 u32 32) u96 96),Z704,Z704⟩,⟨Z1885,(R (R Z7427 u40 40) u104 104),Z1885,Z1885⟩,(R u49 Z2706 49),Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4524 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1046 u22 22),Z6843,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2162 u58 58),Z7723,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u1 Z415 1),Z5012,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z7026 u58 58) u122 122),Z1369,Z1369⟩,⟨Z2330,(R (R Z7842 u58 58) u122 122),Z2330,Z2330⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z599,(R (R Z5653 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1759 u106 106),Z7248,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2528 113),Z3572⟩,⟨⟨Z722,Z5784,Z722,Z722⟩,⟨Z1923,Z7583,Z1923,Z1923⟩,Z2767,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),Z5865,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1971 u104 104),(R (R Z7645 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2881 u24 24)⟩,⟨⟨(R u1 Z201 1),(R (R Z4552 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1127 86),(R (R Z6882 u58 58) u122 122),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2244,Z7759,Z2244,Z2244⟩,Z3177⟩,⟨⟨(R u26 Z478 26),(R (R Z5139 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1447,Z7107,Z1447,Z1447⟩,Z2361,Z3380⟩,⟨⟨(R u15 Z621 15),(R (R Z5717 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R (R Z7286 u58 58) u122 122),Z1817,Z1817⟩,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z6747 u58 58) u122 122),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7671 u40 40) u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u63 Z3030 63)⟩,⟨⟨Z262,(R (R (R Z4855 u32 32) u72 72) u96 96),Z262,Z262⟩,⟨Z1277,(R (R Z6939 u40 40) u104 104),Z1277,Z1277⟩,⟨Z2260,Z7788,Z2260,Z2260⟩,(R Z3225 u122 122)⟩,⟨⟨(R u15 Z529 15),(R Z5174 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1500,(R (R Z7153 u40 40) u104 104),Z1500,Z1500⟩,Z2389,Z3458⟩,⟨⟨Z688,(R (R (R Z5736 u32 32) u96 96) u106 106),Z688,Z688⟩,⟨Z1853,(R (R Z7361 u58 58) u122 122),Z1853,Z1853⟩,Z2652,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4446,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1006 84),(R (R Z6822 u40 40) u104 104),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2137,(R (R Z7698 u40 40) u104 104),Z2137,Z2137⟩,(R Z3093 u58 58)⟩,⟨⟨(R u15 Z317 15),(R Z4964 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1305 26),Z6997,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2292 u106 106),(R (R Z7823 u40 40) u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u127 Z3257 127)⟩,⟨⟨Z579,(R (R (R Z5462 u32 32) u87 87) u96 96),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7216,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2501 u104 104) u111 111),Z3517⟩,⟨⟨Z709,(R (R Z5752 u32 32) u96 96),Z709,Z709⟩,⟨Z1899,(R (R Z7452 u58 58) u122 122),Z1899,Z1899⟩,(R u113 Z2731 113),Z3762⟩⟩,⟨⟨⟨Z154,(R (R Z4532 u32 32) u96 96),Z154,Z154⟩,⟨(R u86 Z1059 86),(R (R Z6847 u58 58) u122 122),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2209,(R (R Z7729 u58 58) u122 122),Z2209,Z2209⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z437 65),Z5019,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z7031,Z1382,Z1382⟩,⟨(R Z2344 u111 111),(R (R Z7848 u58 58) u122 122),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3320⟩,⟨⟨Z603,(R (R Z5657 u32 32) u96 96),Z603,Z603⟩,⟨(R Z1763 u106 106),Z7254,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2534 113),Z3589⟩,⟨⟨(R u15 Z728 15),(R Z5798 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1931,(R (R Z7596 u58 58) u122 122),Z1931,Z1931⟩,(R u86 Z2788 86),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),Z5807,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1942,(R (R Z7622 u58 58) u122 122),Z1942,Z1942⟩,(R Z2800 u120 120)⟩,⟨⟨(R u84 Z175 84),(R (R Z4539 u32 32) u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6856 u40 40) u104 104),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2219,(R (R Z7740 u58 58) u122 122),Z2219,Z2219⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z449 65),(R Z5036 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),Z7040,(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2350,Z3328⟩,⟨⟨Z609,(R (R Z5662 u32 32) u96 96),Z609,Z609⟩,⟨Z1796,(R (R Z7264 u58 58) u122 122),Z1796,Z1796⟩,Z2541,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z6721,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1976 u104 104),(R (R Z7653 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u49 Z2932 49)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z6896,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2249,Z7764,Z2249,Z2249⟩,(R Z3199 u58 58)⟩,⟨⟨(R Z507 u106 106),(R (R Z5144 u32 32) u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1471 u31 31),(R (R Z7127 u58 58) u122 122),(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2366,Z3397⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5722 u32 32) u96 96) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1826,(R (R Z7292 u58 58) u122 122),Z1826,Z1826⟩,(R u49 Z2610 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4080 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z6759,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2102,(R (R Z7684 u58 58) u122 122),Z2102,Z2102⟩,(R u127 Z3050 127)⟩,⟨⟨(R u86 Z283 86),(R Z4868 u72 72),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1286 u90 90),(R (R Z6981 u58 58) u122 122),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2275,(R (R Z7800 u40 40) u104 104),Z2275,Z2275⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z545 79),Z5189,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u86 Z1534 86),Z7163,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R Z2397 u106 106),Z3467⟩,⟨⟨Z693,(R (R Z5741 u32 32) u96 96),Z693,Z693⟩,⟨(R Z1866 u104 104),(R (R Z7381 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2671 u20 20),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4515 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1011 84),(R (R Z6832 u40 40) u104 104),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2145,Z7707,Z2145,Z2145⟩,Z3105⟩,⟨⟨Z354,(R (R (R Z5005 u32 32) u96 96) u106 106),Z354,Z354⟩,⟨Z1343,Z7012,Z1343,Z1343⟩,⟨Z2304,(R (R (R (R Z7829 u40 40) u58 58) u104 104) u122 122),Z2304,Z2304⟩,(R u63 Z3267 63)⟩,⟨⟨Z588,(R (R (R Z5601 u32 32) u96 96) u106 106),Z588,Z588⟩,⟨Z1735,(R (R Z7231 u40 40) u104 104),Z1735,Z1735⟩,(R u49 Z2515 49),Z3539⟩,⟨⟨Z715,(R Z5768 u106 106),Z715,Z715⟩,⟨Z1911,(R (R Z7482 u58 58) u122 122),Z1911,Z1911⟩,(R u113 Z2744 113),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z5839 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1956,(R (R Z7632 u58 58) u122 122),Z1956,Z1956⟩,(R u63 Z2815 63)⟩,⟨⟨Z182,(R (R Z4545 u32 32) u96 96),Z182,Z182⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z6867 u40 40) u104 104),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2236 u111 111),Z7746,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3154 127)⟩,⟨⟨Z459,Z5043,Z459,Z459⟩,⟨Z1404,Z7048,Z1404,Z1404⟩,Z2354,Z3352⟩,⟨⟨Z613,(R (R (R Z5710 u32 32) u96 96) u106 106),Z613,Z613⟩,⟨Z1808,(R (R Z7273 u40 40) u104 104),Z1808,Z1808⟩,(R u49 Z2547 49),Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z6729,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,Z7663,Z2015,Z2015⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1238 26),(R (R Z6910 u40 40) u104 104),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2253,(R (R Z7768 u58 58) u122 122),Z2253,Z2253⟩,(R Z3203 u58 58)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5150 u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1490,Z7133,Z1490,Z1490⟩,Z2376,Z3432⟩,⟨⟨(R u79 Z657 79),(R (R Z5728 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1833,(R (R Z7331 u58 58) u122 122),Z1833,Z1833⟩,(R u113 Z2624 113),Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4148 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R (R Z6786 u40 40) u104 104),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2121,Z7689,Z2121,Z2121⟩,(R u127 Z3061 127)⟩,⟨⟨(R u86 Z293 86),(R Z4875 u72 72),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u26 Z1291 26),Z6987,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2285,(R (R Z7811 u58 58) u122 122),Z2285,Z2285⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5455 u32 32) u87 87) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7171 u58 58) u122 122),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R (R Z2475 u40 40) u47 47),Z3495⟩,⟨⟨Z697,(R (R Z5745 u32 32) u96 96),Z697,Z697⟩,⟨(R Z1870 u104 104),(R (R Z7396 u58 58) u122 122),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u84 Z2689 84),Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4519 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1020 84),Z6839,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2154,(R (R Z7716 u40 40) u104 104),Z2154,Z2154⟩,(R Z3118 u122 122)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5009 u32 32) u96 96) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1363 u31 31),(R (R Z7019 u40 40) u104 104),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2327,(R (R Z7836 u58 58) u122 122),Z2327,Z2327⟩,(R u127 Z3291 127)⟩,⟨⟨Z593,(R (R Z5607 u32 32) u96 96),Z593,Z593⟩,⟨Z1751,Z7243,Z1751,Z1751⟩,(R u113 Z2525 113),Z3553⟩,⟨⟨Z719,(R Z5773 u106 106),Z719,Z719⟩,⟨Z1919,(R (R Z7571 u40 40) u104 104),Z1919,Z1919⟩,Z2755,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z5848 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1967,(R (R Z7642 u58 58) u122 122),Z1967,Z1967⟩,(R (R Z2855 u87 87) u120 120)⟩,⟨⟨Z194,(R (R Z4549 u32 32) u96 96),Z194,Z194⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z6877 u58 58) u122 122),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2241 u111 111),(R (R Z7752 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u26 Z471 26),(R (R Z5116 u32 32) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1430,(R (R Z7100 u40 40) u104 104),Z1430,Z1430⟩,Z2358,Z3372⟩,⟨⟨Z617,(R (R (R Z5714 u32 32) u96 96) u120 120),Z617,Z617⟩,⟨Z1813,(R (R (R (R Z7277 u40 40) u58 58) u104 104) u122 122),Z1813,Z1813⟩,(R u113 Z2570 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6739,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7668 u40 40) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3019 63)⟩,⟨⟨Z249,(R (R (R (R Z4852 u32 32) u72 72) u96 96) u106 106),Z249,Z249⟩,⟨Z1261,Z6921,Z1261,Z1261⟩,⟨Z2257,(R (R Z7779 u40 40) u104 104),Z2257,Z2257⟩,Z3219⟩,⟨⟨(R u15 Z518 15),Z5160,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1496 u95 95),Z7141,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2383,Z3451⟩,⟨⟨Z669,(R (R (R Z5733 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨Z1847,(R (R Z7352 u58 58) u122 122),Z1847,Z1847⟩,(R u113 Z2636 113),Z3710⟩⟩,⟨⟨⟨Z87,(R (R (R Z4328 u32 32) u87 87) u96 96),Z87,Z87⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z6817 u58 58) u122 122),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2133 u106 106),Z7694,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3079⟩,⟨⟨(R u15 Z305 15),(R Z4914 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1299 26),Z6993,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2289 u106 106),(R (R Z7820 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3250 127)⟩,⟨⟨Z567,(R (R (R Z5459 u32 32) u87 87) u96 96),Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7195 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2479 u40 40) u47 47),Z3501⟩,⟨⟨Z706,(R (R Z5749 u32 32) u96 96),Z706,Z706⟩,⟨Z1886,(R (R Z7433 u58 58) u122 122),Z1886,Z1886⟩,(R u49 Z2707 49),Z3759⟩⟩,⟨⟨⟨Z146,(R (R (R Z4526 u32 32) u96 96) u106 106),Z146,Z146⟩,⟨(R Z1048 u22 22),Z6844,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,Z7724,Z2189,Z2189⟩,Z3122⟩,⟨⟨(R u1 Z424 1),(R Z5014 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,Z7027,Z1370,Z1370⟩,⟨Z2339,Z7844,Z2339,Z2339⟩,Z3317⟩,⟨⟨Z600,(R (R Z5654 u32 32) u96 96),Z600,Z600⟩,⟨(R Z1760 u106 106),(R (R Z7250 u40 40) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2530 113),Z3575⟩,⟨⟨Z723,Z5785,Z723,Z723⟩,⟨Z1924,Z7585,Z1924,Z1924⟩,(R Z2776 u22 22),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z5872 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1972 u104 104),Z7648,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨(R u1 Z211 1),(R Z4733 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1141,(R (R Z6883 u58 58) u122 122),Z1141,Z1141⟩,⟨Z2245,Z7760,Z2245,Z2245⟩,Z3185⟩,⟨⟨Z481,(R (R Z5140 u32 32) u96 96),Z481,Z481⟩,⟨Z1452,(R (R Z7111 u40 40) u104 104),Z1452,Z1452⟩,Z2362,Z3392⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5718 u32 32) u96 96) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z7288,Z1818,Z1818⟩,(R u49 Z2595 49),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z6752,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z2029 u111 111),(R (R (R (R Z7672 u40 40) u58 58) u104 104) u122 122),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3031 63)⟩,⟨⟨(R Z270 u22 22),(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1280,Z6960,Z1280,Z1280⟩,⟨Z2261,(R (R Z7790 u58 58) u122 122),Z2261,Z2261⟩,(R Z3226 u122 122)⟩,⟨⟨(R u15 Z531 15),(R Z5176 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1506 26),(R (R Z7155 u40 40) u104 104),(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2390,Z3460⟩,⟨⟨Z689,(R (R (R Z5737 u32 32) u96 96) u106 106),Z689,Z689⟩,⟨Z1858,(R (R Z7363 u40 40) u104 104),Z1858,Z1858⟩,Z2658,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4470 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z6826,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2138,Z7700,Z2138,Z2138⟩,(R Z3094 u58 58)⟩,⟨⟨(R u15 Z320 15),(R (R Z4980 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u26 Z1310 26) u58 58),Z6998,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R Z2294 u106 106),(R (R Z7824 u40 40) u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z580,(R (R (R Z5463 u32 32) u87 87) u96 96),Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7220 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2502 u104 104) u111 111),Z3519⟩,⟨⟨Z710,(R Z5754 u106 106),Z710,Z710⟩,⟨Z1900,(R (R Z7460 u58 58) u122 122),Z1900,Z1900⟩,(R u113 Z2732 113),Z3763⟩⟩,⟨⟨⟨Z159,(R (R Z4534 u32 32) u96 96),Z159,Z159⟩,⟨(R Z1075 u87 87),(R (R Z6849 u40 40) u104 104),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2212 u47 47),(R (R Z7731 u58 58) u122 122),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z440 65),(R Z5022 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1388 u95 95),Z7032,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2345 u111 111),Z7849,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3321⟩,⟨⟨Z604,(R (R Z5658 u32 32) u96 96),Z604,Z604⟩,⟨Z1765,Z7255,Z1765,Z1765⟩,(R u113 Z2535 113),Z3591⟩,⟨⟨(R u15 Z731 15),(R Z5800 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1932,(R (R Z7604 u58 58) u122 122),Z1932,Z1932⟩,(R u86 Z2789 86),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z743 79),Z5810,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1943,(R (R Z7626 u58 58) u122 122),Z1943,Z1943⟩,Z2806⟩,⟨⟨Z176,(R (R Z4540 u32 32) u96 96),Z176,Z176⟩,⟨(R u86 Z1108 86),(R (R Z6863 u40 40) u104 104),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2223,(R (R Z7741 u40 40) u104 104),Z2223,Z2223⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z450 65),(R Z5038 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z7041,Z1394,Z1394⟩,Z2351,Z3335⟩,⟨⟨Z610,(R Z5673 u106 106),Z610,Z610⟩,⟨Z1797,(R (R Z7265 u40 40) u104 104),Z1797,Z1797⟩,(R u49 Z2542 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R Z6724 u40 40) u104 104),Z811,Z811⟩,⟨Z1977,Z7657,Z1977,Z1977⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4761 u72 72) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1155 u31 31),Z6897,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2250,(R (R Z7765 u58 58) u122 122),Z2250,Z2250⟩,(R Z3200 u58 58)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z5145 u32 32) u96 96) u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1478,Z7128,Z1478,Z1478⟩,Z2367,Z3399⟩,⟨⟨(R u79 Z647 79),(R (R Z5723 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1827,(R (R Z7300 u40 40) u104 104),Z1827,Z1827⟩,(R u113 Z2621 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4145 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z6761,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2105,(R (R Z7686 u58 58) u122 122),Z2105,Z2105⟩,(R u127 Z3051 127)⟩,⟨⟨(R u86 Z290 86),(R Z4870 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,Z6982,Z1287,Z1287⟩,⟨Z2276,(R (R Z7801 u40 40) u104 104),Z2276,Z2276⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),(R (R Z7166 u58 58) u122 122),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R Z2399 u106 106),Z3488⟩,⟨⟨Z694,(R (R Z5742 u32 32) u96 96),Z694,Z694⟩,⟨(R Z1867 u104 104),(R (R (R (R Z7382 u40 40) u58 58) u104 104) u122 122),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u84 Z2682 84),Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4516 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z6834,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2147,Z7710,Z2147,Z2147⟩,Z3107⟩,⟨⟨(R Z375 u40 40),(R (R Z5006 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1355,Z7014,Z1355,Z1355⟩,⟨(R Z2318 u47 47),(R (R Z7830 u40 40) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3269 63)⟩,⟨⟨Z589,(R (R Z5604 u32 32) u96 96),Z589,Z589⟩,⟨Z1736,Z7233,Z1736,Z1736⟩,(R u49 Z2518 49),Z3540⟩,⟨⟨Z716,(R Z5770 u106 106),Z716,Z716⟩,⟨Z1912,(R (R Z7485 u58 58) u122 122),Z1912,Z1912⟩,(R u113 Z2745 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z5841 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,Z7633,Z1957,Z1957⟩,(R u63 Z2826 63)⟩,⟨⟨(R u84 Z183 84),(R (R Z4546 u32 32) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R (R (R Z6868 u40 40) u58 58) u104 104) u122 122),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2237 u111 111),(R (R Z7749 u40 40) u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3162 127)⟩,⟨⟨Z463,Z5045,Z463,Z463⟩,⟨(R u26 Z1410 26),(R (R Z7052 u58 58) u122 122),(R u26 Z1410 26),(R u26 Z1410 26)⟩,Z2355,Z3353⟩,⟨⟨Z614,(R (R Z5711 u32 32) u96 96),Z614,Z614⟩,⟨Z1809,(R (R Z7274 u40 40) u104 104),Z1809,Z1809⟩,(R u49 Z2548 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z6730 u58 58) u122 122),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,Z7665,Z2016,Z2016⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),Z6913,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2254,Z7770,Z2254,Z2254⟩,Z3211⟩,⟨⟨Z512,Z5153,Z512,Z512⟩,⟨Z1491,Z7134,Z1491,Z1491⟩,Z2377,Z3434⟩,⟨⟨(R u79 Z658 79),(R (R Z5730 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1834,(R (R Z7342 u58 58) u122 122),Z1834,Z1834⟩,(R u113 Z2632 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4325 u32 32) u87 87) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z6792 u58 58) u122 122),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2128,(R (R Z7690 u40 40) u104 104),Z2128,Z2128⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z295 u72 72),(R (R Z4887 u72 72) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u26 Z1293 26),Z6988,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2286,Z7813,Z2286,Z2286⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5456 u32 32) u87 87) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,Z7179,Z1659,Z1659⟩,(R (R Z2476 u40 40) u47 47),Z3496⟩,⟨⟨Z702,(R (R Z5746 u32 32) u96 96),Z702,Z702⟩,⟨Z1871,(R (R Z7397 u58 58) u122 122),Z1871,Z1871⟩,(R u84 Z2693 84),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4520 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z6840,Z1023,Z1023⟩,⟨(R Z2159 u58 58),(R (R (R (R Z7717 u40 40) u58 58) u104 104) u122 122),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R Z3119 u122 122)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5010 u32 32) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1364 u31 31),(R (R Z7020 u40 40) u104 104),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2328,(R (R Z7839 u58 58) u122 122),Z2328,Z2328⟩,(R u127 Z3293 127)⟩,⟨⟨Z594,(R Z5618 u106 106),Z594,Z594⟩,⟨Z1754,Z7244,Z1754,Z1754⟩,(R u113 Z2526 113),Z3563⟩,⟨⟨Z720,Z5775,Z720,Z720⟩,⟨Z1920,(R (R Z7577 u58 58) u122 122),Z1920,Z1920⟩,Z2756,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R Z5849 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1968,Z7643,Z1968,Z1968⟩,Z2860⟩,⟨⟨(R u1 Z199 1),(R (R Z4550 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1119 86),Z6879,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2242,(R (R (R (R Z7753 u40 40) u58 58) u104 104) u122 122),Z2242,Z2242⟩,(R u127 Z3166 127)⟩,⟨⟨Z472,(R (R Z5127 u32 32) u96 96),Z472,Z472⟩,⟨(R u84 Z1440 84),Z7102,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2359,Z3375⟩,⟨⟨Z618,(R (R Z5715 u32 32) u96 96),Z618,Z618⟩,⟨Z1814,(R (R Z7282 u58 58) u122 122),Z1814,Z1814⟩,(R u113 Z2573 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3930 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z6741 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7669 u40 40) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3024 63)⟩,⟨⟨Z251,(R (R (R Z4853 u32 32) u72 72) u96 96),Z251,Z251⟩,⟨Z1273,(R (R Z6925 u40 40) u104 104),Z1273,Z1273⟩,⟨Z2258,(R (R Z7780 u40 40) u104 104),Z2258,Z2258⟩,Z3223⟩,⟨⟨(R u15 Z519 15),Z5161,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1497 u95 95),Z7142,(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2384,Z3452⟩,⟨⟨Z671,(R (R (R Z5734 u32 32) u96 96) u106 106),Z671,Z671⟩,⟨Z1848,Z7354,Z1848,Z1848⟩,Z2645,Z3713⟩⟩,⟨⟨⟨Z88,(R (R Z4426 u32 32) u96 96),Z88,Z88⟩,⟨(R u88 (R u84 Z1002 84) 88),Z6819,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2134 u106 106),Z7695,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3091⟩,⟨⟨(R u15 Z308 15),Z4917,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1300 26),(R (R Z6994 u40 40) u104 104),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2290 u106 106),(R (R Z7821 u40 40) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u127 Z3253 127)⟩,⟨⟨Z573,(R (R (R Z5460 u32 32) u87 87) u96 96),Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7201 u58 58) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2492,Z3505⟩,⟨⟨Z707,(R (R (R Z5750 u32 32) u96 96) u120 120),Z707,Z707⟩,⟨Z1894,(R (R Z7437 u40 40) u104 104),Z1894,Z1894⟩,(R u49 Z2719 49),Z3760⟩⟩,⟨⟨⟨Z148,(R (R (R Z4528 u32 32) u96 96) u106 106),Z148,Z148⟩,⟨(R u86 Z1057 86),Z6845,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2197,(R (R Z7726 u58 58) u122 122),Z2197,Z2197⟩,(R Z3123 u122 122)⟩,⟨⟨(R u1 Z426 1),Z5015,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,Z7029,Z1371,Z1371⟩,⟨(R Z2342 u111 111),(R (R Z7845 u58 58) u122 122),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3318⟩,⟨⟨Z601,(R (R Z5655 u32 32) u96 96),Z601,Z601⟩,⟨Z1761,Z7252,Z1761,Z1761⟩,(R u113 Z2531 113),Z3578⟩,⟨⟨(R u15 Z726 15),(R Z5796 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1929,(R (R Z7587 u58 58) u122 122),Z1929,Z1929⟩,(R Z2778 u22 22),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z6713,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1973 u104 104),Z7649,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4740 u32 32) u72 72) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z6884,Z1142,Z1142⟩,⟨Z2246,Z7761,Z2246,Z2246⟩,Z3186⟩,⟨⟨Z486,(R (R (R Z5141 u32 32) u96 96) u106 106),Z486,Z486⟩,⟨Z1464,(R (R Z7117 u58 58) u122 122),Z1464,Z1464⟩,Z2363,Z3393⟩,⟨⟨(R u15 Z630 15),(R (R Z5719 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1820,(R (R Z7289 u58 58) u122 122),Z1820,Z1820⟩,(R u49 Z2597 49),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4077 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 (R u84 Z903 84) 86),Z6754,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z2083,(R (R Z7677 u58 58) u122 122),Z2083,Z2083⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4857 u32 32) u72 72) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1282 u90 90),Z6971,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2262,(R (R Z7793 u58 58) u122 122),Z2262,Z2262⟩,Z3227⟩,⟨⟨(R u79 Z539 79),(R Z5177 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1507 26),(R (R Z7156 u40 40) u104 104),(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2394,Z3462⟩,⟨⟨Z690,(R (R Z5738 u32 32) u96 96),Z690,Z690⟩,⟨Z1859,Z7366,Z1859,Z1859⟩,Z2659,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4472 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z6828 u58 58) u122 122),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2140,Z7702,Z2140,Z2140⟩,(R Z3095 u58 58)⟩,⟨⟨(R u79 Z341 79),(R (R Z4991 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u26 Z1311 26) u58 58),Z6999,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2295,(R (R Z7825 u40 40) u104 104),Z2295,Z2295⟩,Z3264⟩,⟨⟨Z581,(R Z5467 u87 87),Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7222,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2503 u111 111),Z3521⟩,⟨⟨Z712,Z5755,Z712,Z712⟩,⟨Z1901,(R (R Z7467 u58 58) u122 122),Z1901,Z1901⟩,(R u113 Z2738 113),Z3764⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4536 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z6851,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2214 u47 47),(R (R Z7734 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z441 65),Z5023,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1389 u95 95),(R (R Z7033 u58 58) u122 122),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2347 u111 111),(R (R Z7850 u58 58) u122 122),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3325⟩,⟨⟨Z605,(R (R Z5659 u32 32) u96 96),Z605,Z605⟩,⟨Z1770,(R (R Z7256 u58 58) u122 122),Z1770,Z1770⟩,(R u113 Z2537 113),Z3593⟩,⟨⟨(R u15 Z732 15),(R Z5801 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,(R (R Z7611 u58 58) u122 122),Z1933,Z1933⟩,Z2796,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26483 ok26483)
