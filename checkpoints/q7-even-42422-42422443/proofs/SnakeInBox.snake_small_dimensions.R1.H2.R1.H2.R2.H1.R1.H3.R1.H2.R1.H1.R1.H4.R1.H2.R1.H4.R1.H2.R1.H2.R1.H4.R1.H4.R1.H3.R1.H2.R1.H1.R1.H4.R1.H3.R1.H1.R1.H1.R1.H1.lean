import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 1826967) (lf 7896161339924160348238) (lf 1826967) (lf 1826967)) (node (lf 999912930287337614) (lf 6272631650169745866760) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 1098999263142838320) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 8043483056850111528976) (lf 1138699) (lf 1138699)) (node (lf 102266259726474) (lf 1099000913752653832) (lf 102266259726474) (lf 102266259726474)) (node (lf 14430134471) (lf 747674507178983436) (lf 14430134471) (lf 14430134471)) (lf 8121147479)) (node (node (lf 1812111379) (lf 7600923333064909127704) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 1099000915631702052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520916) (lf 8117450179329202356244) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067245805)) (node (node (lf 88520954912905) (lf 2064508) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806208975238511067168) (lf 1044940129259290680) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7047274567) (lf 9002893904764476096550) (lf 7047274567) (lf 7047274567)) (lf 3490065))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 9150593983432754987092) (lf 12953329821) (lf 12953329821)) (node (lf 63228026183699) (lf 8560036922513145774088) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507192107241) (lf 8560280149878373056580) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624500363) (lf 9150404794865009737744) (lf 13624500363) (lf 13624500363)) (node (lf 1351139265060569100) (lf 1062972117002059788) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1843353) (lf 990868890009862156) (lf 1843353) (lf 1843353)) (lf 66528440393833)) (node (node (lf 46731190542357) (lf 9150539907251877609496) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543159) (lf 1098983323579875366) (lf 4362543159) (lf 4362543159)) (node (lf 70925010313297) (lf 6789167521225479897124) (lf 70925010313297) (lf 70925010313297)) (lf 115457138689183988937637950)) (node (node (lf 10537361555) (lf 113261912113206) (lf 10537361555) (lf 10537361555)) (node (lf 15369543813) (lf 945864786217418822) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 1062942977796210730) (lf 136905372803303) (lf 136905372803303)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3342709) (lf 11074183301) (lf 11074183301)) (node (lf 3691372583) (lf 122610311200831) (lf 3691372583) (lf 3691372583)) (node (lf 64327135158341) (lf 7231952413996934955016) (lf 64327135158341) (lf 64327135158341)) (lf 7718199347)) (node (node (lf 5301723143) (lf 8043708236831480463376) (lf 5301723143) (lf 5301723143)) (node (lf 3288719377) (lf 1004423673115541524) (lf 3288719377) (lf 3288719377)) (node (lf 138003542139083) (lf 9002956940865608237068) (lf 138003542139083) (lf 138003542139083)) (lf 17249018101)) (node (node (lf 954846693886673028) (lf 100067235512366) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 107764957872176) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892581) (lf 828752496758816804) (lf 1892581) (lf 1892581)) (lf 9445859000902036996286)) (node (node (lf 10478164982626875818004) (lf 123158187999296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1908935) (lf 122609640030288) (lf 1908935) (lf 1908935)) (node (lf 16846266603) (lf 1098979471933243440) (lf 16846266603) (lf 16846266603)) (lf 3440955))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 7046897703) (lf 1004410478170505224) (lf 7046897703) (lf 7046897703)) (node (lf 14832804037) (lf 9003056017858387312648) (lf 14832804037) (lf 14832804037)) (lf 13724936103172250681428)) (node (node (lf 44533509398541) (lf 8264843990133075312664) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446929) (lf 882810541331480612) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725987057749) (lf 8707628896098669903892) (lf 68725987057749) (lf 68725987057749)) (lf 16980599019)) (node (node (lf 13745439023113) (lf 131953610063926) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123805) (lf 134155384815664) (lf 16980123805) (lf 16980123805)) (node (lf 7852564517) (lf 765703199339659302) (lf 7852564517) (lf 7852564517)) (lf 17249018049)) (node (node (lf 8117288054694580748428) (lf 123159530176596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 5460866824533992112136) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 945866977925742640) (lf 131957302051044) (lf 131957302051044)) (lf 3162439)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 2214830105) (lf 9150539936938691559502) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 738665111048454152) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 8707908135768241799218) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 7822203192758487072784) (lf 5033287691) (lf 5033287691)) (node (lf 1053944579064422538) (lf 1004393985764278284) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16577650839) (lf 6789167508031340363788) (lf 16577650839) (lf 16577650839)) (lf 7986667575)) (node (node (lf 10134659219) (lf 113259898847256) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1004400584578973734) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 8117513229723985657876) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224719085)) (node (node (lf 10268876937) (lf 117661971955796) (lf 10268876937) (lf 10268876937)) (node (lf 96718788228421268019740704) (lf 1004411581708681284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040927463) (lf 828755793683021866) (lf 16040927463) (lf 16040927463)) (lf 3326229))) (node (node (node (lf 2483134469) (lf 3260771) (lf 2483134469) (lf 2483134469)) (node (lf 15100813465) (lf 8855446081551400173658) (lf 15100813465) (lf 15100813465)) (node (lf 12470512453668838203410) (lf 9002776794681489833992) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 132507124990184) (lf 9003002015344788996178) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887580933094851559428) (lf 8855301925681393827856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 860278798225293332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 828739302619283468) (lf 51133398278219) (lf 51133398278219)) (lf 13872528070710259515496)) (node (node (lf 10182981046450943836164) (lf 105563585773596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 882810541734133802) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450596896) (lf 9002776810074652622884) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2105567)) (node (node (lf 12550627475) (lf 136351656640566) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 1044957722384859206) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145189) (lf 97861903990832) (lf 16175145189) (lf 16175145189)) (lf 3359023))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 126456052433063) (lf 1004384089891045384) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132995510293) (lf 9002839845076273135624) (lf 51132995510293) (lf 51132995510293)) (lf 16443662515)) (node (node (lf 11745239183) (lf 7896161305839299887120) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 1099000914557960212) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029675210) (lf 9003074034455920082956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16712114361)) (node (node (lf 3691192343) (lf 100067235512366) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 122609103093808) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 8117450188125295378468) (lf 1990887) (lf 1990887)) (lf 8658034801)) (node (node (lf 10537361549) (lf 9150539929242110165056) (lf 10537361549) (lf 10537361549)) (node (lf 1613961) (lf 134155384815696) (lf 1613961) (lf 1613961)) (node (lf 16040943787) (lf 945863679390810160) (lf 16040943787) (lf 16040943787)) (lf 3375425))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (node (lf 7046832165) (lf 1004413776705437704) (lf 7046832165) (lf 7046832165)) (node (lf 14295802005) (lf 7231790286609372577804) (lf 14295802005) (lf 14295802005)) (lf 139104933028083)) (node (node (lf 82209907429036952849072140) (lf 105563317338136) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816619585683) (lf 1004413778584485924) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492374438441861204) (lf 909808493555744788) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846315707)) (node (node (lf 31337759285257) (lf 1572928) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551351525532) (lf 1004418177570586674) (lf 138551351525532) (lf 138551351525532)) (node (lf 15638241477) (lf 882796790993518630) (lf 15638241477) (lf 15638241477)) (lf 3162371)) (node (node (lf 86441664369572614215221262) (lf 119861129461846) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128656686538890) (lf 7231754255613330292744) (lf 128656686538890) (lf 128656686538890)) (node (lf 1957999) (lf 1098989367538040880) (lf 1957999) (lf 1957999)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 8855419053356566134862) (lf 2214797329) (lf 2214797329)) (node (lf 1513262256791076880) (lf 9002749773083725561864) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722695729) (lf 1044936275599687736) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (node (lf 2885984269) (lf 1004403881369075724) (lf 2885984269) (lf 2885984269)) (node (lf 1843415) (lf 9002776796880513089548) (lf 1843415) (lf 1843415)) (lf 16712130743)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 1004411579695415334) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 6272640672762163413028) (lf 778331) (lf 778331)) (lf 139104664527069)) (node (node (lf 12416458905) (lf 131955757547606) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 1004423676336767044) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 945849385739485226) (lf 16040911015) (lf 16040911015)) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 122605479125012) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 981902380739747986) (lf 891787497708060680) (lf 981902380739747986) (lf 981902380739747986)) (lf 1990771)) (node (node (lf 702640716170477700) (lf 117657408552976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 122605479002132) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398212635) (lf 8117459182130410602508) (lf 51133398212635) (lf 51133398212635)) (lf 13872528070710125199416)) (node (node (lf 117108525670547) (lf 8265006121918684200988) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023577) (lf 1044957720505810986) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 891802890870849572) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2056415)) (node (node (lf 14698373275) (lf 9150593966940080570422) (lf 14698373275) (lf 14698373275)) (node (lf 1468229558850871302) (lf 122609103142986) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1925227) (lf 882806686598234160) (lf 1925227) (lf 1925227)) (lf 3277107))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 3288653861) (lf 1004393985495842824) (lf 3288653861) (lf 3288653861)) (node (lf 14295916741) (lf 990866690986868744) (lf 14295916741) (lf 14295916741)) (lf 16846315699)) (node (node (lf 11745222791) (lf 9150539902853831098384) (lf 11745222791) (lf 11745222791)) (node (lf 401425) (lf 1004396186398179364) (lf 401425) (lf 401425)) (node (lf 9224371956382669815962) (lf 7748371182666264117268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16712016057)) (node (node (lf 10268893319) (lf 9150449847353957941294) (lf 10268893319) (lf 10268893319)) (node (lf 12550758555) (lf 122609640030256) (lf 12550758555) (lf 12550758555)) (node (lf 7315726437) (lf 1044925280483409956) (lf 7315726437) (lf 7315726437)) (lf 8657969217)) (node (node (lf 10805813397) (lf 117661569302606) (lf 10805813397) (lf 10805813397)) (node (lf 1663051) (lf 1099000918718709842) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1098986069003108400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522881))) (node (node (node (lf 1677860873) (lf 7600743184681767469072) (lf 1677860873) (lf 1677860873)) (node (lf 3825606665) (lf 1004418174752014344) (lf 3825606665) (lf 3825606665)) (node (lf 134704470204565) (lf 738667307924226060) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461525)) (node (node (lf 720655664502898824) (lf 119856968712216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102266796662930) (lf 1004418176631062564) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103322218715) (lf 1044916484390125588) (lf 139103322218715) (lf 139103322218715)) (lf 9298289549712696230074)) (node (node (lf 10330428900450345598984) (lf 136352327729216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 1062972119552196658) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 945847186716229670) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 1564833) (lf 123159932829786) (lf 1564833) (lf 1564833)) (node (lf 44535523139655) (lf 6051198663690790535176) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 129749620490288) (lf 7449731119) (lf 7449731119)) (lf 3293515)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 6509830161) (lf 8265123246295321624660) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 7305658325498614562824) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184976) (lf 9003002001051137835064) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 7315267621) (lf 1004413776973873164) (lf 7315267621) (lf 7315267621)) (node (lf 1843413) (lf 891789696731316236) (lf 1843413) (lf 1843413)) (lf 16577781943)) (node (node (lf 14161436819) (lf 8265069170114444247064) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 1004423674323501094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 747687703466000420) (lf 1827035) (lf 1827035)) (lf 9445872513900345131228)) (node (node (lf 3959660571) (lf 105565330604086) (lf 3959660571) (lf 3959660571)) (node (lf 1459221260487139332) (lf 1062972120760156228) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1908841) (lf 1098971775351783466) (lf 1908841) (lf 1908841)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 1867941) (lf 122608834625599) (lf 1867941) (lf 1867941)) (node (lf 1744981) (lf 990866690986606600) (lf 1744981) (lf 1744981)) (lf 7852679219)) (node (node (lf 85771571798148) (lf 136349106503696) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260750) (lf 1004411578487455764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 990868890010124300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16712130793)) (node (node (lf 117108525670533) (lf 136349911810076) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184537) (lf 122607492284464) (lf 136902151184537) (lf 136902151184537)) (node (lf 876647) (lf 990882084149395492) (lf 876647) (lf 876647)) (lf 2023615)) (node (node (lf 51129237069845) (lf 113262583201856) (lf 51129237069845) (lf 51129237069845)) (node (lf 13893165191) (lf 1044957722653294666) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 945857082320945200) (lf 7449960523) (lf 7449960523)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 3825606695) (lf 122604673695752) (lf 3825606695) (lf 3825606695)) (node (lf 121510330785941) (lf 9002956938666584981512) (lf 121510330785941) (lf 121510330785941)) (lf 68727597867123)) (node (node (lf 1187857) (lf 9150666003643397701648) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 860285396368900132) (lf 7583703057) (lf 7583703057)) (node (lf 53332555816989) (lf 7231871355800711905300) (lf 53332555816989) (lf 53332555816989)) (lf 8389615675)) (node (node (lf 12282159239) (lf 8043735274921919152174) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 129749620351024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 8707854084876131860516) (lf 7852630117) (lf 7852630117)) (lf 17249050849)) (node (node (lf 10537312397) (lf 136353267253326) (lf 10537312397) (lf 10537312397)) (node (lf 1486246157188972619) (lf 1062977070374420584) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104396091627) (lf 1044943972181000240) (lf 139104396091627) (lf 139104396091627)) (lf 3227973))) (node (node (node (lf 9731907717) (lf 9150269686876188377104) (lf 9731907717) (lf 9731907717)) (node (lf 10920940896786848202760) (lf 1044957718224109576) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 47834326425623) (lf 8117306059743079727116) (lf 47834326425623) (lf 47834326425623)) (lf 1117027414004498644)) (node (node (lf 87970662170760) (lf 100065759117336) (lf 87970662170760) (lf 87970662170760)) (node (lf 1089973376620322962) (lf 1044957720103157796) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103322218709) (lf 7748461254658811691028) (lf 139103322218709) (lf 139103322218709)) (lf 70926889558109)) (node (node (lf 10268893333) (lf 1785946) (lf 10268893333) (lf 10268893333)) (node (lf 1581247) (lf 1004413779926663224) (lf 1581247) (lf 1581247)) (node (lf 9003074085041038983332) (lf 1098969576328527910) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293449)) (node (node (lf 1564827) (lf 131956428636256) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 7748299118475156291592) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 1062964968028782640) (lf 16175194319) (lf 16175194319)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 1564815) (lf 8043735292514105196622) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 738665108900970504) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 1062977062656868400) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 95667175669776) (lf 2885787659) (lf 2885787659)) (node (lf 128655344124075) (lf 1004384090159480844) (lf 128655344124075) (lf 128655344124075)) (node (lf 16577650899) (lf 8560036924712169029644) (lf 16577650899) (lf 16577650899)) (lf 8121147447)) (node (node (lf 3422724115) (lf 8265006119719660945432) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 1004396186532397094) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 9002893894868871446548) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16980599029)) (node (node (lf 101715631349909) (lf 116562057658446) (lf 101715631349909) (lf 101715631349909)) (node (lf 11806492703664705568816) (lf 1044957721445335096) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047274535) (lf 1044926379995037734) (lf 7047274535) (lf 7047274535)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 15100813469) (lf 9298167936022699835476) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668972429395) (lf 8707610875103090622472) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 141303419347177) (lf 9003002007648207601732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 1099000914021089292) (lf 26941189349415) (lf 26941189349415)) (node (lf 2039961) (lf 1044912086343614476) (lf 2039961) (lf 2039961)) (lf 66528440393785)) (node (node (lf 83418980732527781374738436) (lf 9150593950447406153752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 1099000915765919782) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555735073) (lf 765702101975515172) (lf 53332555735073) (lf 53332555735073)) (lf 2105595)) (node (node (lf 10537361547) (lf 117659958689846) (lf 10537361547) (lf 10537361547)) (node (lf 125358554259588) (lf 1004418178912763974) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175145191) (lf 8117513241818613563434) (lf 16175145191) (lf 16175145191)) (lf 3424553))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 127558314950719) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734814781461) (lf 828737103596027912) (lf 46734814781461) (lf 46734814781461)) (lf 16577896691)) (node (node (lf 5301985295) (lf 8265069165716397735952) (lf 5301985295) (lf 5301985295)) (node (lf 7583703087) (lf 1044940126843371540) (lf 7583703087) (lf 7583703087)) (node (lf 121510733373595) (lf 8560280119092047478796) (lf 121510733373595) (lf 121510733373595)) (lf 141303956283577)) (node (node (lf 954848892909928580) (lf 1425454) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120780440) (lf 122608700391472) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925349) (lf 8560118002699601379364) (lf 1925349) (lf 1925349)) (lf 8658067577)) (node (node (lf 10478164982626875817996) (lf 131954281152576) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630345) (lf 120959097602128) (lf 1630345) (lf 1630345)) (node (lf 15906726091) (lf 891820483057057840) (lf 15906726091) (lf 15906726091)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 7046750217) (lf 891817738707189768) (lf 7046750217) (lf 7046750217)) (node (lf 16443482325) (lf 9003074032256896827400) (lf 16443482325) (lf 16443482325)) (lf 13724918087124272316500)) (node (node (lf 44532435656713) (lf 95667712540696) (lf 44532435656713) (lf 44532435656713)) (node (lf 1466419) (lf 1004410480049553444) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 828743699055116308) (lf 53332555767837) (lf 53332555767837)) (lf 16980599003)) (node (node (lf 31337759301653) (lf 136351656640566) (lf 31337759301653) (lf 31337759301653)) (node (lf 12886425756) (lf 1004403883919212594) (lf 12886425756) (lf 12886425756)) (node (lf 6778560549) (lf 8707628905994274553894) (lf 6778560549) (lf 6778560549)) (lf 17248952545)) (node (node (lf 270359) (lf 131955623329876) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 6051162634893771505672) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 990902974870536240) (lf 138554573168874) (lf 138554573168874)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 9298113889528636407886) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 8117306057544056471560) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 7748515317645549535288) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885902347) (lf 8855220860888101011472) (lf 2885902347) (lf 2885902347)) (node (lf 3288686629) (lf 105012756086796) (lf 3288686629) (lf 3288686629)) (node (lf 135804116164759) (lf 765688907835981836) (lf 135804116164759) (lf 135804116164759)) (lf 16712130803)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 860288695038050342) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 9002956945263654748180) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249050869)) (node (node (lf 12416393365) (lf 119860995244116) (lf 12416393365) (lf 12416393365)) (node (lf 12953526433) (lf 1004413780731969604) (lf 12953526433) (lf 12953526433)) (node (lf 16577798375) (lf 882798990016774186) (lf 16577798375) (lf 16577798375)) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 12953329809) (lf 9150666044325327929434) (lf 12953329809) (lf 12953329809)) (node (lf 133605361361107) (lf 801715503818473480) (lf 133605361361107) (lf 133605361361107)) (lf 140753663541484)) (node (node (lf 86321394720907) (lf 9150449830861283524624) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 1004393986301149204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626206978131) (lf 8707691942095406694412) (lf 67626206978131) (lf 67626206978131)) (lf 13872528070710259515448)) (node (node (lf 10182981046451145187332) (lf 1277980) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 1004410480452206634) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821469) (lf 801730896981262372) (lf 17248821469) (lf 17248821469)) (lf 2105535)) (node (node (lf 14698111123) (lf 7822347328837284118582) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883271) (lf 1062972120894373958) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016101) (lf 990889780730806320) (lf 16712016101) (lf 16712016101)) (lf 3408175))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 126455515504774) (lf 860277697908342792) (lf 126455515504774) (lf 126455515504774)) (node (lf 64327672045589) (lf 7748515291257270468616) (lf 64327672045589) (lf 64327672045589)) (lf 16577880275)) (node (node (lf 13892722831) (lf 8043735258429244735504) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446959) (lf 860278799299035172) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191345281055680184474) (lf 6272631656766815633428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249018089)) (node (node (lf 5838675991) (lf 105564793733166) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 5369225264) (lf 12550824107) (lf 12550824107)) (node (lf 1990891) (lf 8560172045895129923620) (lf 1990891) (lf 1990891)) (lf 8658034785)) (node (node (lf 121506572230797) (lf 9150593972437638709312) (lf 121506572230797) (lf 121506572230797)) (node (lf 15637979273) (lf 1004423677276291154) (lf 15637979273) (lf 15637979273)) (node (lf 16846250187) (lf 990899676335603760) (lf 16846250187) (lf 16846250187)) (lf 3440961))) (node (node (node (lf 13745036271623) (lf 6715299469142098378768) (lf 13745036271623) (lf 13745036271623)) (node (lf 3825508361) (lf 105012487913480) (lf 3825508361) (lf 3825508361)) (node (lf 16443416725) (lf 8707529812508821061644) (lf 16443416725) (lf 16443416725)) (lf 139104664576213)) (node (node (lf 82209907429036952849072136) (lf 1245208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213631667) (lf 105014366961700) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839366271999406669852) (lf 81369229557780) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16846250203)) (node (node (lf 10330320810210796666888) (lf 116561118134336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16912957596) (lf 1004423675128807474) (lf 16912957596) (lf 16912957596)) (node (lf 15638241445) (lf 891803990382477350) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 1319067) (lf 123159664394326) (lf 1319067) (lf 1319067)) (node (lf 128657491845258) (lf 7453115184498247565320) (lf 128657491845258) (lf 128657491845258)) (node (lf 7584211023) (lf 115454224498736) (lf 7584211023) (lf 7584211023)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 9150566958536455831630) (lf 4362346521) (lf 4362346521)) (node (lf 1513271052884099088) (lf 747672308155727880) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084186193) (lf 1062950674377605176) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403029131) (lf 1179664) (lf 10403029131) (lf 10403029131)) (node (lf 7315218469) (lf 882810539720867852) (lf 7315218469) (lf 7315218469)) (node (lf 2040023) (lf 801717702841729036) (lf 2040023) (lf 2040023)) (lf 16577880279)) (node (node (lf 14161207443) (lf 131951596797976) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1004413778718703654) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 747687701318516772) (lf 778327) (lf 778327)) (lf 16980549869)) (node (node (lf 12416393353) (lf 123159932829786) (lf 12416393353) (lf 12416393353)) (node (lf 178127595274309) (lf 1044942878508122180) (lf 178127595274309) (lf 178127595274309)) (node (lf 16577781959) (lf 990885382684278826) (lf 16577781959) (lf 16577781959)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 122606552866852) (lf 1351717) (lf 1351717)) (node (lf 1089988771796639890) (lf 909801896485978120) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986913395)) (node (node (lf 79174300680324) (lf 119856431841296) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384938639) (lf 1004400583371014164) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 8560181039900245147660) (lf 67626072694859) (lf 67626072694859)) (lf 136905775554793)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639513) (lf 1062972119015325738) (lf 8120639513) (lf 8120639513)) (node (lf 843877) (lf 909817289648767012) (lf 843877) (lf 843877)) (lf 2056383)) (node (node (lf 8043618171440365453450) (lf 113262180548666) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229559387742214) (lf 1004418179181199434) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449976939) (lf 891813885987192880) (lf 7449976939) (lf 7449976939)) (lf 3309875))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 3825524773) (lf 860280996443275272) (lf 3825524773) (lf 3825524773)) (node (lf 16443416787) (lf 1044909887320621064) (lf 16443416787) (lf 16443416787)) (lf 16309182643)) (node (node (lf 13892706439) (lf 8855401004873196158992) (lf 13892706439) (lf 13892706439)) (node (lf 925745) (lf 90164181729316) (lf 925745) (lf 925745)) (node (lf 1810525) (lf 8117306064141126238228) (lf 1810525) (lf 1810525)) (lf 9445854497302812360888)) (node (node (lf 12282175639) (lf 113261375242286) (lf 12282175639) (lf 12282175639)) (node (lf 16845856939) (lf 122610311200816) (lf 16845856939) (lf 16845856939)) (node (lf 7852597349) (lf 1062939679261327396) (lf 7852597349) (lf 7852597349)) (lf 8657838145)) (node (node (lf 10805813389) (lf 119860592590926) (lf 10805813389) (lf 10805813389)) (node (lf 58829979639883) (lf 1044957723861254236) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 108857020432432) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 7822104113566684741648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046897713) (lf 990896930509520904) (lf 7046897713) (lf 7046897713)) (node (lf 9003002017000365523092) (lf 6789140486433576091660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040563618513108)) (node (node (lf 720655664502898824) (lf 123155503644696) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133053390700723) (lf 990896932388569124) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709890977949) (lf 1062930883168043028) (lf 123709890977949) (lf 123709890977949)) (lf 2072701)) (node (node (lf 10330428900450345582600) (lf 1687630) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516155) (lf 1099000916571226162) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 990883183661023270) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 1826977) (lf 131956025983066) (lf 1826977) (lf 1826977)) (node (lf 61028331806795) (lf 6124985639985762959368) (lf 61028331806795) (lf 61028331806795)) (node (lf 110620845065368920025317422) (lf 134148203872304) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342667)))) (node (node (node (node (lf 80273610948740) (lf 3473761) (lf 80273610948740) (lf 80273610948740)) (node (lf 6510092321) (lf 8855419056655101018196) (lf 6510092321) (lf 6510092321)) (node (lf 63228026216531) (lf 7453232278088559411208) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225344864161882050265136) (lf 8707908139066776682552) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624270987) (lf 7084369458605781860368) (lf 13624270987) (lf 13624270987)) (node (lf 7315267597) (lf 1004418175020449804) (lf 7315267597) (lf 7315267597)) (node (lf 2040021) (lf 909804095509233676) (lf 2040021) (lf 2040021)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 9150512885654113337368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1044940128051331110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 8117315080136474017828) (lf 1827031) (lf 1827031)) (lf 1056887)) (node (node (lf 6107144219) (lf 7600923349557583544374) (lf 6107144219) (lf 6107144219)) (node (lf 1459221260487139332) (lf 1099000917779185732) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 8121032807) (lf 8707691958588081111082) (lf 8121032807) (lf 8121032807)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 15302172804) (lf 122609103093823) (lf 15302172804) (lf 15302172804)) (node (lf 51132995625029) (lf 1044909887320358920) (lf 51132995625029) (lf 51132995625029)) (lf 7986896979)) (node (node (lf 3154255887) (lf 138548129792016) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1004413777510744084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 1044912086343876620) (lf 121510733439179) (lf 121510733439179)) (lf 136905775456441)) (node (node (lf 702645114753925252) (lf 138548935098396) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105565532897432) (lf 101159298072624) (lf 105565532897432) (lf 105565532897432)) (node (lf 942183) (lf 1044925280483147812) (lf 942183) (lf 942183)) (lf 1958111)) (node (node (lf 18143888187405) (lf 116561118134336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575865442438) (lf 1062972121162809418) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449960491) (lf 990893079265738800) (lf 7449960491) (lf 7449960491)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 3288653833) (lf 860288693024784392) (lf 3288653833) (lf 3288653833)) (node (lf 134704470319301) (lf 8560280116893024223240) (lf 134704470319301) (lf 134704470319301)) (lf 68727597867109)) (node (node (lf 44531361898505) (lf 9298239956233342550032) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 1004400584444756004) (lf 4362477585) (lf 4362477585)) (node (lf 68725718605909) (lf 7748380189865518874644) (lf 68725718605909) (lf 68725718605909)) (lf 8255266907)) (node (node (lf 14429905047) (lf 105565330604086) (lf 14429905047) (lf 14429905047)) (node (lf 12953542813) (lf 129755190755376) (lf 12953542813) (lf 12953542813)) (node (lf 7315693637) (lf 8707908128071660404772) (lf 7315693637) (lf 7315693637)) (lf 17249050817)) (node (node (lf 121506572181645) (lf 138552290541646) (lf 121506572181645) (lf 121506572181645)) (node (lf 1486237360290619402) (lf 1099005865245966440) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104396091621) (lf 1062958370958917680) (lf 139104396091621) (lf 139104396091621)) (lf 3260741))) (node (node (node (lf 10268778629) (lf 85771570872336) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 1062954524547579912) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672326) (lf 8560027917512914272268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1135041812513980628)) (node (node (lf 87970662154376) (lf 7600878297068635340824) (lf 87970662154376) (lf 87970662154376)) (node (lf 1499191) (lf 1062954526426628132) (lf 1499191) (lf 1499191)) (node (lf 123709890928797) (lf 8117396136133673811988) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492573)) (node (node (lf 101715094462601) (lf 1835104) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564859) (lf 122607895183416) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 828753596270444582) (lf 1892455) (lf 1892455)) (lf 3326217)) (node (node (lf 1826971) (lf 136354475212896) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 8559955857719852957704) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 1098993765584617520) (lf 16175194287) (lf 16175194287)) (lf 3162451))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 8265096221399022469198) (lf 1826959) (lf 1826959)) (node (lf 1071978770998018190) (lf 6789140484234552836104) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 1099005860212703280) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 7084333429808762830864) (lf 5033271307) (lf 5033271307)) (node (lf 128654538793098) (lf 860277698176778252) (lf 128654538793098) (lf 128654538793098)) (node (lf 16577650887) (lf 8707610877302113878028) (lf 16577650887) (lf 16577650887)) (lf 7986896983)) (node (node (lf 5570207763) (lf 8855301930079440338968) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 105014500917286) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811344028) (lf 1044916484390387732) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 16980599021)) (node (node (lf 10805780629) (lf 123159127523406) (lf 10805780629) (lf 10805780629)) (node (lf 11806492703664705568800) (lf 1062972119954849848) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927751) (lf 9002956955159259398182) (lf 7449927751) (lf 7449927751)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 9298239993616737894484) (lf 10805780625) (lf 10805780625)) (node (lf 12470404365078758055954) (lf 765686706665242632) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1153054011731837160) (lf 9003056050843736145988) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946263563) (lf 7822284257551779889168) (lf 1946263563) (lf 1946263563)) (node (lf 61026184060943) (lf 860277698713649172) (lf 61026184060943) (lf 61026184060943)) (node (lf 1117015867253227672) (lf 1062926485121531916) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926621122665)) (node (node (lf 10182981046451145187346) (lf 9150666008041444212760) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 105014769352746) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 8560054952304818077732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105591)) (node (node (lf 12550643867) (lf 119858981978166) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 990900782491205702) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 8707908131370195288106) (lf 16712016103) (lf 16712016103)) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 860264503768612872) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158293) (lf 7748461248061741924360) (lf 64327135158293) (lf 64327135158293)) (lf 16846332147)) (node (node (lf 9731956875) (lf 8855364976076177129488) (lf 9731956875) (lf 9731956875)) (node (lf 4362477615) (lf 1044957719029415956) (lf 4362477615) (lf 4362477615)) (node (lf 138003407855819) (lf 9003001976861882023948) (lf 138003407855819) (lf 138003407855819)) (lf 16712114409)) (node (node (lf 954848893111279748) (lf 116559910174766) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 136352328261784) (lf 122608834625584) (lf 136352328261784) (lf 136352328261784)) (node (lf 1990885) (lf 8707691955289546227748) (lf 1990885) (lf 1990885)) (lf 8658067553)) (node (node (lf 86322065875085) (lf 136352327729216) (lf 86322065875085) (lf 86322065875085)) (node (lf 15637995657) (lf 122610311200848) (lf 15637995657) (lf 15637995657)) (node (lf 15906726059) (lf 909834881834975280) (lf 15906726059) (lf 15906726059)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 3825606693) (lf 1004411577682149384) (lf 3825606693) (lf 3825606693)) (node (lf 14832803989) (lf 6051198665889813790732) (lf 14832803989) (lf 14832803989)) (lf 13724936101522781798484)) (node (node (lf 44533509398537) (lf 7084333434206809341976) (lf 44533509398537) (lf 44533509398537)) (node (lf 1378164161762451474) (lf 1004411579561197604) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 68725987057693) (lf 882786895388868628) (lf 68725987057693) (lf 68725987057693)) (lf 16980598971)) (node (node (lf 18143619751945) (lf 1523770) (lf 18143619751945) (lf 18143619751945)) (node (lf 16913006778) (lf 1004411580500721714) (lf 16913006778) (lf 16913006778)) (node (lf 15906709733) (lf 801731996492890150) (lf 15906709733) (lf 15906709733)) (lf 17248952513)) (node (node (lf 221207) (lf 136353669906516) (lf 221207) (lf 221207)) (node (lf 128657491869899) (lf 630578717843881992) (lf 128657491869899) (lf 128657491869899)) (node (lf 138554371817700) (lf 1044946171204288560) (lf 138554371817700) (lf 138554371817700)) (lf 3227975)))) (node (node (node (node (lf 1161938600137375748) (lf 3539291) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4362346525) (lf 8265105228598277226574) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192721) (lf 8560027915313891016712) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 8117450199120411656248) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5033385995) (lf 9150368766067990708240) (lf 5033385995) (lf 5033385995)) (node (lf 3288686605) (lf 122604942131212) (lf 3288686605) (lf 3288686605)) (node (lf 9076798001593970114710) (lf 8560054939110678544396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130791)) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1004403883113906214) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 9003001981259928535060) (lf 1826911) (lf 1826911)) (lf 17249050861)) (node (node (lf 101715631349897) (lf 123159530176596) (lf 101715631349897) (lf 101715631349897)) (node (lf 17248559289) (lf 122608700489796) (lf 17248559289) (lf 17248559289)) (node (lf 15638257831) (lf 891806189405732906) (lf 15638257831) (lf 15638257831)) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 15100813457) (lf 9150666047623862812768) (lf 15100813457) (lf 15100813457)) (node (lf 133605361377491) (lf 828737101985349640) (lf 133605361377491) (lf 133605361377491)) (lf 140753663541480)) (node (node (lf 86321394720901) (lf 113259361976336) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 1004396185324437524) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278171) (lf 8117450174931155845132) (lf 51133398278171) (lf 51133398278171)) (lf 13872496543863466164280)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 1004418177033715754) (lf 4362543129) (lf 4362543129)) (node (lf 15101304993) (lf 828752495148138532) (lf 15101304993) (lf 15101304993)) (lf 2056439)) (node (node (lf 12550627467) (lf 9150512902146787754038) (lf 12550627467) (lf 12550627467)) (node (lf 1468229559387799623) (lf 1099000917913403462) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16712081641) (lf 1044932977064558640) (lf 16712081641) (lf 16712081641)) (lf 3522863))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 126456052375686) (lf 1004392885984198664) (lf 126456052375686) (lf 126456052375686)) (node (lf 64327135043605) (lf 9002893888271801679880) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 11745222795) (lf 8265096187314162008080) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 1004393987374891044) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 738671705970737172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956185273)) (node (node (lf 5838921751) (lf 7822284274044454305838) (lf 5838921751) (lf 5838921751)) (node (lf 12550824091) (lf 12818448432) (lf 12550824091) (lf 12550824091)) (node (lf 133056612319460) (lf 8707745998485074772004) (lf 133056612319460) (lf 133056612319460)) (lf 8658034753)) (node (node (lf 14832345243) (lf 9150666030031676768320) (lf 14832345243) (lf 14832345243)) (node (lf 1908873) (lf 1044957723190165586) (lf 1908873) (lf 1908873)) (node (lf 16846250155) (lf 1044942872669356080) (lf 16846250155) (lf 16846250155)) (lf 3473729))) (node (node (node (lf 1140924423) (lf 7084234350616960499728) (lf 1140924423) (lf 1140924423)) (node (lf 7046897701) (lf 122604673957896) (lf 7046897701) (lf 7046897701)) (node (lf 134705007206597) (lf 6125057699778824273932) (lf 134705007206597) (lf 134705007206597)) (lf 139104933028069)) (node (node (lf 79724190736521) (lf 116558433779736) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945163411) (lf 122606553006116) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492372788973043740) (lf 945837291111579668) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16846250171)) (node (node (lf 10330428900450345598996) (lf 123158187999296) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16913006748) (lf 1044940128856637490) (lf 16913006748) (lf 16913006748)) (node (lf 16443613413) (lf 909818389160394790) (lf 16443613413) (lf 16443613413)) (lf 3195139)) (node (node (lf 1319063) (lf 131955757547606) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212746) (lf 8117197971152999383048) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584210991) (lf 120952453726256) (lf 7584210991) (lf 7584210991)) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 6509830169) (lf 9150593980134220103758) (lf 6509830169) (lf 6509830169)) (node (lf 1513271053890756624) (lf 6789149491433807593480) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129722499121) (lf 8117513249515194957880) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 7315218445) (lf 1004410478438940684) (lf 7315218445) (lf 7315218445)) (node (lf 1761433) (lf 828739301008605196) (lf 1761433) (lf 1761433)) (lf 16577880247)) (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 122606687223846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 6789149506826970382372) (lf 778319) (lf 778319)) (lf 16980549853)) (node (node (lf 6789122479188201341064) (lf 131956025983066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 178126521409540) (lf 1044957722250641476) (lf 178126521409540) (lf 178126521409540)) (node (lf 16577781927) (lf 1044928579018031146) (lf 16577781927) (lf 16577781927)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 827429) (lf 122606687084582) (lf 827429) (lf 827429)) (node (lf 1089990970819895442) (lf 74772159791112) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 8255348851)) (node (node (lf 85771571798154) (lf 123154966773776) (lf 85771571798154) (lf 85771571798154)) (node (lf 855780147877691534) (lf 1004403881905946644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033349713947) (lf 8117477196528920117260) (lf 50033349713947) (lf 50033349713947)) (lf 16712130805)) (node (node (lf 117108525703317) (lf 119857237147676) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719513) (lf 1099000916034355242) (lf 106115288719513) (lf 106115288719513)) (node (lf 876645) (lf 90165322580004) (lf 876645) (lf 876645)) (lf 2023663)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (node (lf 14430101703) (lf 1004423676739420234) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 909828284765110320) (lf 7315742795) (lf 7315742795)) (lf 3326259))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 2617548809) (lf 1004396184519131144) (lf 2617548809) (lf 2617548809)) (node (lf 14295916693) (lf 1098953083654373384) (lf 14295916693) (lf 14295916693)) (lf 9224480056519836713138)) (node (node (lf 13892968591) (lf 8855419019271705673744) (lf 13892968591) (lf 13892968591)) (node (lf 4362477585) (lf 105014366699556) (lf 4362477585) (lf 4362477585)) (node (lf 53332555817045) (lf 8707601874500905631764) (lf 53332555817045) (lf 53332555817045)) (lf 8389615731)) (node (node (lf 14429659287) (lf 117659421818926) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 127556167467056) (lf 16845856923) (lf 16845856923)) (node (lf 7047258181) (lf 8117513238520078680100) (lf 7047258181) (lf 7047258181)) (lf 17249050873)) (node (node (lf 121506840682637) (lf 123159127523406) (lf 121506840682637) (lf 121506840682637)) (node (lf 50033081278475) (lf 1062972122370768988) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 945864778902454320) (lf 8389533805) (lf 8389533805)) (lf 3178821))) (node (node (node (lf 9731907719) (lf 8264825971336519286800) (lf 9731907719) (lf 9731907719)) (node (lf 7046832137) (lf 1004423672310235144) (lf 7046832137) (lf 7046832137)) (node (lf 1761367) (lf 7231862344203410636812) (lf 1761367) (lf 1761367)) (lf 1135043461982863588)) (node (node (lf 79724123619464) (lf 131951596797976) (lf 79724123619464) (lf 79724123619464)) (node (lf 133053122240658) (lf 1004423674189283364) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733455517) (lf 1098959680723877908) (lf 121510733455517) (lf 121510733455517)) (lf 68727732084845)) (node (node (lf 84122774184073) (lf 1736788) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 1004410481391730744) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 1044926379994775590) (lf 16443547813) (lf 16443547813)) (lf 3326211)) (node (node (lf 1269911) (lf 136354072559706) (lf 1269911) (lf 1269911)) (node (lf 61028331806791) (lf 666607514862911496) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 990907372917112880) (lf 16175194347) (lf 16175194347)) (lf 3539279)))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 9298140914424935563348) (lf 10805813401) (lf 10805813401)) (node (lf 50033618214931) (lf 747672310303211528) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991730552880) (lf 8117513256112264724548) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11476885643) (lf 100065222246416) (lf 11476885643) (lf 11476885643)) (node (lf 7315169293) (lf 1004423672578670604) (lf 7315169293) (lf 7315169293)) (node (lf 1745049) (lf 76971183046668) (lf 1745049) (lf 1745049)) (lf 9150697582724241866934)) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1044957720237375526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 8560036937906308562980) (lf 1827023) (lf 1827023)) (lf 1056879)) (node (node (lf 6107127819) (lf 7822284278442500816950) (lf 6107127819) (lf 6107127819)) (node (lf 15369674949) (lf 1004413780866187334) (lf 15369674949) (lf 15369674949)) (node (lf 8121098345) (lf 8560181056392919564330) (lf 8121098345) (lf 8121098345)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 15302172804) (lf 14965932095) (lf 15302172804) (lf 15302172804)) (node (lf 64327672045651) (lf 1062924286098276360) (lf 64327672045651) (lf 64327672045651)) (lf 8255332435)) (node (node (lf 5301739535) (lf 7822347307946563190800) (lf 5301739535) (lf 5301739535)) (node (lf 401455) (lf 122605479264276) (lf 401455) (lf 401455)) (node (lf 138003542139091) (lf 1062926485121794060) (lf 138003542139091) (lf 138003542139091)) (lf 16712130745)) (node (node (lf 7822122132367603810436) (lf 7896134290838605381660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136352328261814) (lf 105015708942384) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 1062939679261065252) (lf 942187) (lf 942187)) (lf 1958079)) (node (node (lf 51129505521685) (lf 117660629778496) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630405) (lf 1099000918181838922) (lf 1630405) (lf 1630405)) (node (lf 7181262891) (lf 1044936275599491120) (lf 7181262891) (lf 7181262891)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 7046832167) (lf 1004403881100640264) (lf 7046832167) (lf 7046832167)) (node (lf 117112149942421) (lf 9003001974662858768392) (lf 117112149942421) (lf 117112149942421)) (lf 68727597867093)) (node (node (lf 26939175837705) (lf 85772107743256) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583834161) (lf 860288694903832612) (lf 7583834161) (lf 7583834161)) (node (lf 51133398294557) (lf 9002758786880050085908) (lf 51133398294557) (lf 51133398294557)) (lf 8255135803)) (node (node (lf 7896026202252887867526) (lf 1490998) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980123835) (lf 129757338239024) (lf 16980123835) (lf 16980123835)) (node (lf 7315693605) (lf 9003056033251550101540) (lf 7315693605) (lf 7315693605)) (lf 17249018097)) (node (node (lf 14832345237) (lf 117661971955796) (lf 14832345237) (lf 14832345237)) (node (lf 1486246156383641610) (lf 1099005867393450088) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1135039063399416036) (lf 1098987168514752560) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293509))) (node (node (node (lf 10268844169) (lf 85771570872336) (lf 10268844169) (lf 10268844169)) (node (lf 3959808043) (lf 1062972116733624328) (lf 3959808043) (lf 3959808043)) (node (lf 12618104422856248672278) (lf 8707601870102859120652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1135043461982748884)) (node (node (lf 1204243) (lf 8264961083723387158552) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1062972118612672548) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 9002839851673342902292) (lf 139103322218653) (lf 139103322218653)) (lf 68727329366109)) (node (node (lf 10268893321) (lf 1966192) (lf 10268893321) (lf 10268893321)) (node (lf 1564855) (lf 1004418177973239864) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 8560118003799113007142) (lf 7449944167) (lf 7449944167)) (lf 3326221)) (node (node (lf 1237135) (lf 138553498501216) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929465358) (lf 9002677715489687502856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1044956066809086000) (lf 16040943823) (lf 16040943823)) (lf 3227987))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 8191210140627507527822) (lf 8855392031758801862734) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192783) (lf 7231862342004387381256) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 1099008059235991600) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885804043) (lf 95667175669776) (lf 2885804043) (lf 2885804043)) (node (lf 128655344099466) (lf 1004392886252634124) (lf 128655344099466) (lf 128655344099466)) (node (lf 14430036119) (lf 765688905688498188) (lf 14430036119) (lf 14430036119)) (lf 7986798679)) (node (node (lf 5570453523) (lf 9298023787849274884120) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 122606686961702) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 1062930883168305172) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16980599005)) (node (node (lf 101715094446217) (lf 131955220676686) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705503264) (lf 1099000916973879352) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6912794663) (lf 801734195516145706) (lf 6912794663) (lf 6912794663)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 12953329817) (lf 8265123247394833252438) (lf 12953329817) (lf 12953329817)) (node (lf 12470512451469814947858) (lf 8707628889501600137224) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1153054011731837160) (lf 9003074065242245660740) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946296333) (lf 8265006115321614434320) (lf 1946296333) (lf 1946296333)) (node (lf 61026049777679) (lf 1004392886789505044) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794139) (lf 1098955282677366796) (lf 1794139) (lf 1794139)) (lf 66528306077753)) (node (node (lf 10182981044251920580612) (lf 100066027552796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825655833) (lf 122606955397162) (lf 3825655833) (lf 3825655833)) (node (lf 106390194929471084095471648) (lf 8707628904894762926116) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2105583)) (node (node (lf 14698127515) (lf 131953610063926) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 1004423676470984774) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 828760191729549360) (lf 136905372803301) (lf 136905372803301)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 100067236438150) (lf 1004379691844468744) (lf 100067236438150) (lf 100067236438150)) (node (lf 64327672045637) (lf 8560117987306438590472) (lf 64327672045637) (lf 64327672045637)) (lf 16443662547)) (node (node (lf 9731956871) (lf 9150512881256066826256) (lf 9731956871) (lf 9731956871)) (node (lf 3288719377) (lf 1062972117538930708) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855771) (lf 8707908114877520871436) (lf 138003407855771) (lf 138003407855771)) (lf 136905641238713)) (node (node (lf 1237015) (lf 131953073193006) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 111063492804656) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 7748515306650433257508) (lf 1925351) (lf 1925351)) (lf 8658067521)) (node (node (lf 10537361557) (lf 9150512907644345892928) (lf 10537361557) (lf 10537361557)) (node (lf 1908933) (lf 127558314950736) (lf 1908933) (lf 1908933)) (node (lf 16040943819) (lf 107757508788272) (lf 16040943819) (lf 16040943819)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 3288637449) (lf 909832137216704520) (lf 3288637449) (lf 3288637449)) (node (lf 16443416773) (lf 666609713886167052) (lf 16443416773) (lf 16443416773)) (lf 13724936103172250566740)) (node (node (lf 82208726765350394861289480) (lf 100065759117336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1378164162030886930) (lf 909832139095752740) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 68725718556701) (lf 891794094777827348) (lf 68725718556701) (lf 68725718556701)) (lf 16846315739)) (node (node (lf 31338296188949) (lf 116560715481146) (lf 31338296188949) (lf 31338296188949)) (node (lf 138551351525532) (lf 122607492530226) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443580645) (lf 828753594659766310) (lf 16443580645) (lf 16443580645)) (lf 17248821441)) (node (node (lf 188431) (lf 138552693194836) (lf 188431) (lf 188431)) (node (lf 119860593516682) (lf 6789032397843495747592) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554573168868) (lf 1062960569982206000) (lf 138554573168868) (lf 138554573168868)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 8265123242996786741326) (lf 6509830173) (lf 6509830173)) (node (lf 1513271053890756686) (lf 8707601867903835865096) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722695761) (lf 9002893914660080746552) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 7315267627) (lf 1004400582834143244) (lf 7315267627) (lf 7315267627)) (node (lf 1761493) (lf 8707628891700623392780) (lf 1761493) (lf 1761493)) (lf 16712130775)) (node (node (lf 14161191059) (lf 119856968712216) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1004410480183771174) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 8707908119275567382548) (lf 794719) (lf 794719)) (lf 17249050845)) (node (node (lf 10805780617) (lf 131955623329876) (lf 10805780617) (lf 10805780617)) (node (lf 1153027620231119008) (lf 1004418178778546244) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 93463857463338) (lf 16040911047) (lf 16040911047)) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 15101075617) (lf 9298240000213807661152) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970954121427) (lf 882780298319101960) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 140753663525096)) (node (node (lf 702640716170477700) (lf 116557896908816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 105013292957716) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978123) (lf 9002893890470824935436) (lf 67626206978123) (lf 67626206978123)) (lf 13872528070710259417144)) (node (node (lf 117108257235091) (lf 131951865233436) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705081) (lf 1004423674591936554) (lf 8120705081) (lf 8120705081)) (node (lf 17248821409) (lf 882795691481890852) (lf 17248821409) (lf 17248821409)) (lf 2056431)) (node (node (lf 14698111115) (lf 9150539923744552026166) (lf 14698111115) (lf 14698111115)) (node (lf 1468220762757849094) (lf 111063492853834) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1117024664621465828) (lf 1062947375842476080) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652230) (lf 860278797419986952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832804051) (lf 909801896888844296) (lf 14832804051) (lf 14832804051)) (lf 16846315731)) (node (node (lf 13892706443) (lf 8855391997673941401616) (lf 13892706443) (lf 13892706443)) (node (lf 532529) (lf 860280998322323492) (lf 532529) (lf 532529)) (node (lf 9224371956933029609626) (lf 7231862348601457147924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018041)) (node (node (lf 10268893331) (lf 8855301942174068244526) (lf 10268893331) (lf 10268893331)) (node (lf 16845856947) (lf 115461539381296) (lf 16845856947) (lf 16845856947)) (node (lf 1876069) (lf 9002893903664964468772) (lf 1876069) (lf 1876069)) (lf 8657969249)) (node (node (lf 88521223348365) (lf 116562057658446) (lf 88521223348365) (lf 88521223348365)) (node (lf 127556637982856) (lf 1062972121699680338) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 1062957271447273520) (lf 15772246187) (lf 15772246187)) (lf 3506497))) (node (node (node (lf 1677795335) (lf 83572547584016) (lf 1677795335) (lf 1677795335)) (node (lf 7046733833) (lf 945860934235734024) (lf 7046733833) (lf 7046733833)) (node (lf 134705007206549) (lf 6272631652368769122316) (lf 134705007206549) (lf 134705007206549)) (lf 139104933028053)) (node (node (lf 88520417976457) (lf 117657945423896) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 945860936114782244) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492374438441811996) (lf 990873288056373268) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846119099)) (node (node (lf 10330428896601853558792) (lf 131954281152576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 1044957721042681906) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 91264834207782) (lf 15906676933) (lf 15906676933)) (lf 3219847)) (node (node (lf 1319055) (lf 136353804124246) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 8707493781512778776584) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 127550328799280) (lf 7449960527) (lf 7449960527)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 4362346513) (lf 9150666037728258162766) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 7231871349203642138632) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 9002956965054864048184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 123154966773776) (lf 13624254603) (lf 13624254603)) (node (lf 3288637453) (lf 1004411577950584844) (lf 3288637453) (lf 3288637453)) (node (lf 16711868569) (lf 882782497342357516) (lf 16711868569) (lf 16711868569)) (lf 16577781975)) (node (node (lf 14161240211) (lf 7822347312344609701912) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1004418176765280294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 7231871364596804927524) (lf 1843423) (lf 1843423)) (lf 16980484317)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (node (lf 178127595151364) (lf 1062957277017636932) (lf 178127595151364) (lf 178127595151364)) (node (lf 15503777959) (lf 1062942977795948586) (lf 15503777959) (lf 15503777959)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 1351812) (lf 14965792816) (lf 1351812) (lf 1351812)) (node (lf 1089990970954113170) (lf 945830694041813000) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 7852679251)) (node (node (lf 85771370446980) (lf 131951059927056) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 1004410478975811604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 8560199054298754662412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775554745)) (node (node (lf 117108257235077) (lf 123155772080156) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184567) (lf 105015306240048) (lf 136902151184567) (lf 136902151184567)) (node (lf 942181) (lf 945846087204601892) (lf 942181) (lf 942181)) (lf 2023647)) (node (node (lf 15944730714125) (lf 8043735281518988918842) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843527) (lf 1044946177043005514) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 101160438923312) (lf 7315742763) (lf 7315742763)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 7046750245) (lf 105012487651336) (lf 7046750245) (lf 7046750245)) (node (lf 134705007206611) (lf 8117513223126915891208) (lf 134705007206611) (lf 134705007206611)) (lf 2007157)) (node (node (lf 7600842263877932630150) (lf 9150593946049359642640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583834161) (lf 122606552743972) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057755) (lf 747678905225494548) (lf 68725987057755) (lf 68725987057755)) (lf 8389615707)) (node (node (lf 12282159251) (lf 123156980039726) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 127558314950704) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 8560280132286187012132) (lf 7047258149) (lf 7047258149)) (lf 17249050865)) (node (node (lf 14832378013) (lf 131955220676686) (lf 14832378013) (lf 14832378013)) (node (lf 58829979607051) (lf 1099000919389798492) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788193594314408036) (lf 990900775847247920) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195205))) (node (node (node (lf 10268778631) (lf 8855121781696298680336) (lf 10268778631) (lf 10268778631)) (node (lf 7046897673) (lf 1044940126038065160) (lf 7046897673) (lf 7046897673)) (node (lf 65426781003847) (lf 738667310071709708) (lf 65426781003847) (lf 65426781003847)) (lf 1135043461982863572)) (node (node (lf 87970662170764) (lf 136349643374616) (lf 87970662170764) (lf 87970662170764)) (node (lf 133053390676114) (lf 1044940127917113380) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103053766813) (lf 7231952420594004721684) (lf 139103053766813) (lf 139103053766813)) (lf 70926889558125)) (node (node (lf 101715094462613) (lf 1753174) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 1004411580903374904) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1062940778772693030) (lf 15369543845) (lf 15369543845)) (lf 3211529)) (node (node (lf 1269903) (lf 138553095848026) (lf 1269903) (lf 1269903)) (node (lf 44535523106831) (lf 7231790284410349322248) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 1044950569250865200) (lf 16175194343) (lf 16175194343)) (lf 3211601)))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 8855446078252865290324) (lf 10805813393) (lf 10805813393)) (node (lf 63227757748243) (lf 8117315064743311228936) (lf 63227757748243) (lf 63227757748243)) (node (lf 111225898279994892218925104) (lf 9002956971651933814852) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13624369291) (lf 7822239221555506102288) (lf 13624369291) (lf 13624369291)) (node (lf 1351139265060618252) (lf 1044957718492545036) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 2040033) (lf 945832893065068556) (lf 2040033) (lf 2040033)) (lf 2039929)) (node (node (lf 15944596496403) (lf 8855392002071987912728) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 1062972118746890278) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 765702099828031524) (lf 1843297) (lf 1843297)) (lf 974959)) (node (node (lf 6107389979) (lf 8265006136212335362102) (lf 6107389979) (lf 6107389979)) (node (lf 14295801989) (lf 122608834707526) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044900) (lf 8560199070791429079082) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 122609640030271) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 1098953083654111240) (lf 51132995624981) (lf 51132995624981)) (lf 8255332403)) (node (node (lf 5301723147) (lf 7896134284241535614992) (lf 5301723147) (lf 5301723147)) (node (lf 4362477615) (lf 1004418175557320724) (lf 4362477615) (lf 4362477615)) (node (lf 121510733439131) (lf 8117513225325939146764) (lf 121510733439131) (lf 121510733439131)) (lf 141303956283625)) (node (node (lf 954848893111279762) (lf 8043735265026314502172) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1116998273120780440) (lf 122607894986800) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1594336947366314084) (lf 1098968476816900132) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1827007)) (node (node (lf 51129237020685) (lf 119859653066816) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277897) (lf 115461539381328) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 1062950674377408560) (lf 16040960235) (lf 16040960235)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 3825524745) (lf 882810539452432392) (lf 3825524745) (lf 3825524745)) (node (lf 134704470319253) (lf 8707908112678497615880) (lf 134704470319253) (lf 134704470319253)) (lf 112434676557187077582389332)) (node (node (lf 44531361882121) (lf 7084252369413516525592) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 1004403882979688484) (lf 7583703057) (lf 7583703057)) (node (lf 68725718605853) (lf 765693303735009300) (lf 68725718605853) (lf 68725718605853)) (lf 16980599027)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (node (lf 16980074653) (lf 134153237332016) (lf 16980074653) (lf 16980074653)) (node (lf 7852564549) (lf 9003074047650059616292) (lf 7852564549) (lf 7852564549)) (lf 17249018081)) (node (node (lf 14832345229) (lf 119860995244116) (lf 14832345229) (lf 14832345229)) (node (lf 1486246157188947978) (lf 1099008066416705644) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1135039063399416036) (lf 111056043720752) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661))) (node (node (node (lf 684626317392527492) (lf 7822122127965194256400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649227) (lf 1098983321566609416) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 9002749775282748817420) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023543)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1098983323445657636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053717661) (lf 7748515297854340235284) (lf 139103053717661) (lf 139103053717661)) (lf 14020102025499227553884)) (node (node (lf 12416393367) (lf 2031736) (lf 12416393367) (lf 12416393367)) (node (lf 1564847) (lf 1004423675531460664) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 7748515307749944885286) (lf 7986815079) (lf 7986815079)) (lf 3457297)) (node (node (lf 1564823) (lf 136355548954736) (lf 1564823) (lf 1564823)) (node (lf 1071978770998051014) (lf 6125057697579801018376) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 1062970465587003440) (lf 16040943791) (lf 16040943791)) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p29107 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc721acc37b06b1123628d848c862b0df418a431986fa0c62268c51909a1133628c84cc8997146426544cf8a32133a298c5170a613d962b88ebc9ec715d411d4e7386fa39ca238c04308e13d862b386749ebf17ec3164ed182060b9476881289ebb03e47adc05f04953d660b68f5790321e36424878c8573091c126859105713d5615a80d1019201fa3cdc79b03d13d4e0e382069ea300bc1cc4f4f9b0a04a27a6c1051e213d2e2b385af1e93152433a47a390921e8a7a3c7bb100b207c40247b990921ee27a2c05f040d3d0e2fd86269e8301f40648f3f844a03e279ec6631e770e6479cc7dd107d33760818f1099b3336466e4f3788ca04fa79ac787107d3cce2b783a29e6317642ed854c9e5f1d0415982069e5b019c2cb83ba9e570344066801a9aff143c3a9852499b70b4416988a899b3336466d844d1afd3366222844119b13ca62718d489e4f0dfc0648e589e3f1634763800f049938762228e1c9d331d2c2718f1f041e20840e087978fa61e5a6a4c21b1d31351e112819499a333446a38ccf087e3522294c50f0a513c962fb85f50a993c8e1be815306293c8640c88479092211a78fc50f041e138c2924f1d8b1a16ba78dc05b006a01fa78cc57718b938a607d87d49c47343471184431c513c5e392872d0e313c4601781271b0b3b5c1cc4d818ca63c4266eccdd1b0a110c6c04f1595922f442218b9a9e27374467a84431bf53c4608c8432927324e427189fa9e1f1d5c4098efb0a993a6628787530a4a3a641c34f0d83d607d40ca4f0b806e016c03f4f0983e608040ca4f07808a0e8a782cefb1dfd3c0e00b807e9e03146c28b84a49dff016c1264efd8a32146c2174efb8b2a16443a04e91843a0652669c10f086533467488cd10876334a748c44908863552409c7571d211de640987789df337746f483f11be53bde2c682489deb02ec1554ef38b9e028414342bb86fe0aea778c57504793bbe15b8be78c0617fc2a6438f8ece0e3a4b8c5550731258e4b18c2d01be32524b1c0e101ca2f9a47bc8f712e2256c198896292e30c8c195897091ef23dc473832511d13bb66b482631b993bae1bd86450c920d62774c02b1dcf156c1cd47dd90261f723c3c8130f0d3b9601e82369dc71b24235818b027e19dc1b083449dc315b438986749dbf1c5476ec4630ced3b6e0df8ed99ce23a2476bc7df0f131f1c3c44c5d808a08f262bcc57089610fc62c4c5798ae111462e47bd8a8e152437842cd8b2e1ef2154c5ed06ee0b3405d82a89dab032407b47478e8e0e12293c50f0e9e10342934ed38ab60e5a768c0fb0f053b3e75a87550e811ebe28e851b07751b361168eae8d771aec366874081f7213c3d740f581f607bc07a423b808208ea713c0cb01e535366a685610aba389a6a6cd4d0ab2353a68bc26704b6345a766cd2f04aa35a2765c119086d3b26012839700e61dde3bb87d69d8f15ac11e4e9786e23a5a762c025072d3b0e03080d507753b0618187bc9d7f15ac75ec03d04793aee04b83e69d73103420388ac8f53217c3d44eb783e2080c0794817999a095466b4793902e215c3c94eb58dc23ace36f854c9d6308ac757c0c901f13ab669a80b99ade095461a40b5816a004405c4eab812e0fa2754c3790ec20cdc1c74ea786f20e3a752c5670cde16ba751c5670d8e16ba750c22b01f2018406583ba8807147406a84029d3f025c1f54e9d8dce10ac2664e9b8aca170c2f04e998f9e207640f881c9d2f086c1c44e958076392c00d4e9386f61bb4748c5f50e813a3e064822b01e13a3625489e89d17190c2a6868d0cf13a26226810302513a1e196832713313a162c3805507651dde42887769d0717ec3154e818dca1d0273fc1df016d39f63ab87189cf71dac3ea4e798e2e178a73bc351040d39d63ec882f908620ba3b8c771107a1992739c69b02b60c623f5c7eb109e1f520c0c18102ea081a738c55f1cdf00bc226839a9cdb15141d14e6b8c4618843a04e69888a04140944e67841e07a4292879910be20523c2c8330f09399635986bf0e81398e0a5868102e21abc730c78f103e212a72fc46b027d39762fc862a9cb707bc0f682bb0e6a0c6a72cc5fb0575395e1ba81490d060c043578e558f6e217c4224bef8dc613320a2c56b047104fe0a28013027d2f8e5f18299052e2fba5f1cbe30536303a729c095015d1ae635c86cb0e8139462c68e4f861218be031824c8c5318a4393862e9c9b173c05083e89c97042c0848206880718142014e4986fe0ae2723c0030fe1391628e84028fcf204c3f347e1909e1faa3b5c76b0fc1390e3f187ec82ab055410347ff8ee21ffa720c001105b16041d8476f8ede20b23d8c7710f611f8e3b787e28fe316d41ee44718ae611c41d142b586fe0ad23b9c7730fe11dfe08784550285179e40d88370efd178e2f385430bc538fe0ac8157003538f60a8814f003538ee37181a70999214e31585650c591ef6033824c8cfb1ef442f8852870f0dc41c346778cfa151433b4d97991e321c14e8d96991f0a6414b828b191d38e66388d3d052a347a71bcd5f1a7e0a6c63f4e35853a0a646534e338c2e185470d4e318aa61a9c32f4e2f888e10ec70b4e099c5e36bc30b8e089c5f18543078dac9c5b1cac394805f00c6081a715c03f07452f867158be1003e008c6324be19c562fc40148be09c570084013802d17c5) (q (ReplayFast.packedGroup 6 0x8f42b58b1b207225fc19e86a7161540e6395837d0e720de4369818b06752c161628b04a06f00dc778503586fa0dfc819c05b048d19463a8821705c203a2326c6510c9940c636c86fea05f1d8c816c22d0a6140ae39287350c4d40a6340814b08fd1dde3bb83948f1f1a040a5874b042a05b43c5878f1002212c23f86af074a16641e7502783621bbc2665025818a031c00d47ab845e1eaa716c7271c5a0aea811c689029a0c02810c35b1f69407e0a5868108f9317e7018c5f04ce356a80ec26b1a7520d62b183989037206c13982651ab5206e69e826d1c051c7e38f881b1a86099c6de481b84ea09bc696471f985a311c1348c048c33206440d8847106a1abc38f86189d2b025474a501b812a02da3c9c20f033613643c98524a0330cac0a486830601405e80b829d053634ea80bcca3053231ea80ad015192a0a646395015853a0a6c696501399560a5c6a24cc79ab6380c14b8cc69ee316747b8501182b61232807c21502e1403608b8113040d356614d8d58a0171d2c7abc2151ead28b60078015016d285e1bd81a5040d285627985308773034c2fc83b88ddb1c8c37486ed10a6153246bca0908122342463c8c7145a23642048a16918f231c206840b1429231e46b8407118d402630280d50809401e79c865ea00b0a4456a5003812a40062e282849fff22e44fd840d13fd179e324867885531b74154413781a2090c15d412f825e04dc00d40eb8432179c0754ffd806602ba3cbc6050f2d3fee2e682869ff30ad413f8e3e9fef0ba47954ff5821a0bc23cbc0d505750aa613e82a90f2e0d227f9c4031de617c27f8c01702753fbe7f681708feb1e643fa47ab8ece14c23cbc7bf0f55070e0cc86d90f2e070a7f6c78d0ee93fae0c5813e9fd315541cb4fe78ede1e822f8c0d50be13f961118fbe9fc70f343164fe1807e3cca7efc03500b2006a7eec187006a3f6e02c807e9fb307dc07c4fd78f1a1f2c1c44fd58a86152c33c4fd38aea08e27e8c19306893f3e01b8fcd8ae208f21dcc3b908093f2e71e8e3f06813f2637082869f8f200440a85289f8b06840d1801a9f871a4c3a0464d8c9a1d023b9c7730f393f060cc86d906913efe3b185309f7b17141414c8b852e322a0aac51b02a93eee3b2862c9f7304cc096801a9f6f1d9c111853103be3da227ec75909f93d5e2948f5702e13ed615a82bb0bfe0a1a2f3c5e70a513ece0fe81949f630e147b981709f5f38fc18d4fad8dde13427d5c22501e13ea60a983189f4f31dc645828b19390b2616480bb01d13e2601d80b081d30e1c7c480e885df1ba4177485b818e03e2177c1a905de0d623cbc6ff0f2e216a7d2c0cb01f13e8e0a9831a9f4301f479f4f9f80b6092a7cec2931ac13e6e06584050c5a0f1407c4f998b1a092a7cbc57104713e560d384ce9f2707dc0794f918336137c36b84b89f1f0f0c07c471d83621bbc267461f8f22203230dc61f0e3a186a7c2cf850f9e3e3640e85289f171d441c34f898f021f3a7c3c0c91c9113f627e82230a610a861c382a10f4e1f327c2c753070d3e0e01b823c8f271e4c0e14f8181923dba7bfc8350c393df604b80b69ef71b8c267483b8f8e20ea7bcc3730fa93dde01b8ec69eeb20e42944f738f1e1f3a7b8c5eb0c3920e640e88389edf17ec72445f18c0a3922155c5f105553db63ff87da9ed709f46b04f2f84c634ea1c7c379071d35fe3e7881d1afd3bd63ee879c9ddf01047634edb9b7e362414a8c9480b3015c02c82069d9b15942d74e89844e3a9a733c1e91051396e2fc84049caf005403f4d178abe3cf266dc5651e3925c62fc862490cf00dc11b48659a5e157c69f486388823392430cbe5187a0a54612485f9946380c14a8d9490bb17ec15b48578232194c17b4855801e005c0a1485186fe3cba427c50f1ccd21261bf8eee9087345c766483d8656395a41bc2cf19b5204e01289708e8f1b84409437786ee3bd21b8c3710e8d207e0178eda8fa71d9431547d183e2396a288c02f1d110e261b8838886030dd418042ab86ee0aaa17fc37505fd0e161b8838487070dc41c1438186e20e0225cc51109710ff628a83fc8f331f4c3cc47c78fa61f423e2c7d30f891eb63e987ac8f231f4c3c841e9903e07a23cac81f0f291e0640f87808f1f207c3c7400d8f8e00323bec7c70ef91dee3e3877a8f6b1f1c3da4835906e20d23d3c8370f4d200e42488029067215c42a47bf90ae1efa412c85f10491db642f876c9013217c404480190be20023dbc85f0f6d20c6419883c902320cc408480f9086203a3fcc8430ff11fbe42187ee8be721442f947f790a21fda3cfc84f0f3d0dce42783728ff7213c3fd472190ce1c82415c8610e4120a64328720904f218c390482590ba1c822f9c8310be514fe414853e9047209c29f47a1904a14fa3cfc8230a7d1e76415853e83d31e7c0f447998f4207a23bac79d03d11db63cc81e8801b1dd400647698eda00321b9c76900190d261b98348896f144425b447b8a2611ea23ec51308f911fe289847e8a4b143c2924d7f843635fa5f7c51917dd0e3e117838e9d83165c76045278432149a74bc7531d2d3da61158ed49d97194c7654e6d807e39b274ec5191d3939661bf8e589c7713dc71d4f67808208da15bc37f056d132628c84c88803147420043ff8a3a0ffa202c51d08090c5e1be831686370df418d431d86fa) (ReplayFast.packedGroup 6 0x1124552803b0efd268638a867692b3150c2a586728eff07643bf42a3950a2b545758ad9054a0bf439e872b06fa0a8c57d862b0c2a269a151cad9054a0bf41be837f13422b3c151894092ab25543d9427d970240ec13e8a848e67142424c850684fb0be41bd837d06fe0de41788ff505e600642a5864905122b3c1b28aef15c22a94221873306f61cfc395837f06f20d8c0ef8e3b15e611cc38c906b15ce12a44db827d12b12f6e0b48f1097870a941288a8a977f004c00c80b2976f00540594baf803202c25b6cb6d05492e06152825317012e9638b85e497430df41bc81930da20d0a5c9c37b06fa414a5c0c2a504aa09441be837914ae2cf40c9833a96db09441298b3c969b11043314b478d4e198a30fc61f02e126861bd837f0b8a2682582c4a907bd2bde02683f10761253e1f88e471c86390216ac2c105aa253a462c62d01ee185c07088c49587390c1ee4a5394ae0a2c5294a4f8c8e10ca152ca4f06fa0dfc77b82a49553076405b49b58ace1b1432389b494ff07740a1433f8b8a0a22152ca4f067e0a9253dc453086529de3f3879c94e7037444c47c983be1dfa19fc37d06fe1f2419f4a6f8a8e179219fc37d06fe091c007823c854b0a9419f8a6f0aae15545704a6f9726158c57b433f854a0cfc52745dd8a8e17724f4c54b0bb926be19089ae937f170c75549b38ada1c4433949a59062198a2e8c4bb085d0cfe2e889b315c226fc19f86c9136640d457b8add04ee292a19fc37d06f2269447b833f15b926962b68ae1134a2b640af89e9154a29ae2358a638e2619da4f4c1031e2210e422186790c8e2bba4dfcaf7134a2b641be837915fe26fc4bf86a715ba0cfc0af818b14ce2a924dfc9a515b22bfc395837d0e720de43699039067629ac55249b393d20df41bc89b314c626fc81a833d14ee09ac5c049bf94c626945b6872b0e721b4c5ed837d06f226fc19d8ac314d7057c533c44d19b9298e1be837914c640fc1be83790679298e39587390da625fc81a826f14fe1a9c52d49b393662e4a52fc6d3148b1a9c4bf49e993d217424f7c5dd0a9619d24f4c37b06f22aa24dfc37d06f22c124d9d03504de297a4d2c37b06fa0dfc4d1c2f305e2152400b824e92ab1f741cc45d18ba240d44aa8a7693430254144495595ee099c5aa45d192aa26842e8903514bd17462e8903514f517462e8803113461dac3ea8396934741bc1be837f048e092481a8047002a151c5318a6707d20fbc41645d187a21ccc1bd873d06fa0dfc4d185470ba2093c00a828093470dec1bf829905260a0c59249a192aa40d4525495580d241bc1e742a5949e0df41bf82a50f93150412442c98b6e1e7a152c3c705920f24152849d1e0e0e8c525803f148a0a5c52b42a585920f2453b8a6b0e7a1cac15283a3007e3adc5228a570c5a185c3dbc0e1116d0a961648a4f20de0f2453182030e7a1014228846120e2126c247849914de29cc8368a67054a3a3236ec5bd07b90dbe00983a28593293c837873d04060df41bf8405059241b483883a3001e0044127854707d10b2652782c906fa0dfc83983c7149e41bc1be845108c21274838849b09321b741528ba5174212a448789f5134a052c80c868120790a96527906f04061cf4202837d06f20a944df890f13e227d44e989a50e9a084c80c83f11f1a1eea152ca4f20de080c39e840506de0a9236ecbaf176e01a439e82030e5607c431680f9168e039430b88b686df0fc44aa42a58a260dec1b7837d06fe0de44dc89d5136626844a989d9121208543a5819f0dba1a240a6832520321eec3db87b903d21f2441382a5071125565e184a9177d243625489348593293c486806920de1cf4101837f06f20f1c24e84950942128c20283a3137a25544e889eb13de00fc3a5821b1d6e22c44d1840905912436527837d06fe243483949b58e2a19ca4d1c73d0e560dfc1bc862d1346221c45a88b71d72228c1658b4c9347037406f8b4c921b293c83781ff0e721144246890d06fa07fc527906f0e72114424689a302920de44de821306f626d483889e9033e0dfc4aa873d04060dbc24d840513de274480c87bb0a2a030c0f4486b90d60c9443650738746003c12350718e6607e42288461099941be1be837f0b2e019c127506d86fa0dfc1f283e70a8e0054127506b8b863a7a834c0150161419e25d8e9ea0cb15cc58550618ae64182831c6470ce541862368e2aa0bf1d0c41e42f986f60df408c865305f141762b48e2aa0b70dec1bf9048a0b30dec1bf8fbca0af049c79a8662a0ab07641b150538c920bca828c37d06f2062c827c6c9067d4136323904b8ace19e2811c7110ced3d1e7a39022a09302541405047837e04a2822c04d0765410e0878140a08315cc2338b0a86cf1bcc0da8366a0770dec1be82f305e22c6e2a2801304792c1681c833c949f293c1be837f06f2256c5828940961700e41d14acb8c72198a554c71306c9293e1be837916160cec5548acb20761b440c98b1b04de293a81ecf4708fd2c86190896a96170de45858b21094640ea590c321064e23a2554d03b03fe07c41bc8b211ec615d4554823d006e293c364903d16152c8681d837d06f22c8481fc4a306752c865908aa9207607fc39581f10e720de458586d30ad608f401b8a4f207b06540b4832111d140ee1be837912fe0cf41948b0a96432c841be83790082))) (q (q (ReplayFast.packedGroup 6 0x23ac8459083077e2e0c5628bdd0312231e85b8a78877f113422090a31589036e46380db077e1fce28b851903be140a1dfc73b121a174c3948625178e1fcc5e69081217a106446390911772081428b81f30a3a41fc5028a1f07e2102c5d483bf119941fe39d890d0ba61ca43128bc70fe62f3484090bd0832231c8488bb911d608140f9907f07e2101c2048ba9119e0efe1df80f2a0ff08140f9851d140e103483f88bca17b42445dc85190a3a0ef45d48bc721770fc44e94a1b8a3a1464501851714321cec3948bc70c4a286a06dc8c70fe62f3406d8bdd121a174c8488bb90e621ca428c8bd30e3210f450ec4a90dfa2872463c7f3179a036c5ee9091177224342e987310e5214642308bd30e3212a437e89f68fe7114428c851b08b710c477e80e38a8a0dba06dc0db179a116c83940db8ae6195c48685d321222ee4475908114861cec39485170a1a14742338b0b14f211c45628f09020a008418f86c9077a2f1c3128ba908f211dc02690bb0fe61dec03980d901c6036c463800d0d5a02344238774a1772f1c8488bb9077a2ea41f8890d0b6a0f643f884a9153e41845e950b784d6421e7b18af88ee31dc43ed4a6f8a8229ba486d0b912193cd64bd892b09b225e2486c90d153e2f6428d8519210e2f34765907908623bf48398b6f158a004c07e86310a8a2f7479a8bd308960e8c5ca90a18abe3c4279ac5170a323f8485d85010a062e5437981b50abe199479a8510a10f2f648438e8117a5421e8438bdd212242da50dc4071435421e5ec907b210e2f4a83dc5170a3241ea843d091177212a4850843f0876421c56250a1a1222ee4102851703e6146428e8a1914062f1c1f8840917523e3c465490d97b242445dc8519214242c45e9890d172a42e48398a53179942e624e88ea921b119c858856d212224345dc50b381be0fc4460490d97a6028c28d81f303f614641d1847100262b140f08431037e24345e650b18e22118c85850a197b242cc5e98e812172428285dc51b0a3210e42268445172a2f347998013086142e628b8519036a1c5c28350b397b242cc013802b158a42e45ca50b397ba146c28c90b3217242ec5e6810f086e151411d8b56a17723ac24e909117722f745ca8447216942e68488bdd08ba2f3423490b7887a2ee485ac7311549117622e9078a1672b148598b950ade31745abcb5715f142ce22581bf103e39c45b787df212e1e245e6810502452e865d087dea11f42bc598903f211d42c628b85190a0142be28c851d0142173c1f650ad8e2a1412855c64905ed42a681f8bd8a113009c082844321123ba2853c7150a0d4296379850687f311e423b83fb07f2399a438c0df07e221c2851d0791799428621c846508c2113c2318ac5172a2f345ee802f0abe427e0828d850245427628c851d07ce0f9400885430745247e2038912922f145c28e891d122e101c48f40c1817e03041b94f7f908e1aba170c2e11efd426e2ba8ebca1333aec5dc50978a3614647655095808611a40a04b57852e2d5a849cf350cc9424628c851d1d76393481f8a9f1662423e14a8bd8a11b146428b81dd0a05422e0c590831589422676b8122a103420439d87290c59421e2388b94a10b0f945dc50818a2e146c4f590810a3614745e3840713a1420e226844317ba41cc5e650818a3627b27bfc7510bd6085c2058f7f0711149e3a7840d0a4e20e430e507f80fa03ca7bfcf7f0f9941f62a585e4a0df41bc54f4a8f8a36146407e810502062a6c5478653086d41ee3888500a0f3146c28c9070a0ef110454d5075887211342218aa3153641ce3238efca0e3043c218506f9f2e2a1c1348a8ca0db077428250518ae208ea81fc5190a3a3e4e2e183e49d03145c28c87170a0118fe31f86d905cd318e11383391d4d31563ab8e8094f7403453d4bfb83d63e4a01cc39f00712c160428b04874314f42144039874200e21d9c42700120eca01cc04300720f1c5fd804517e209a45fa4aa5882e134c55243a198aa0e8262bc6e309912a962648aa498ab11144ba4c298b8a17925d2c5c50bc10e8663183a10072011420b8c1118aa315c1488ba50b8a30a262ac039007e315234bc6970a99315662a8c3f01ea0384457503d8b860fa2631c3c70072318c222903d008a00e46078c0d207e183c604503f8c52278a81ec29d052e30f281dc2850a8e092a81cc5cf07d5318e01c804518c60a74608501182be12927fac2751a7d3e360c8817f040d3db60d384d09c8f0d2c17b47f1810a1fc2721c581009a0ec257bc58115ed3906181824c97870c0c17a4ba18f12049a5c0c69b20212db601d814315ff006405b4afb9eda0e6a529c43b154909f613e8b6d04fa2f0c13e905b054a094412b825516aa2e845294af3904a2bbe42286ae95d71b2476f4ae7806602da56cc1070c8210a2567c56d0cf51f1e2e185e48eff1b2433c42a38f8e213213ec27d15b22b84151877f15b92a96254898a950b11947f5477f950a0dec1bc877f20aa2a923bfca850efe040c575883f159e2bfc31c8ae6959f0dec1bc905b06ca2b3c3898afb051e2b52575c02f06f60de43c387dd15d62bfc1b287131dce2bea575c37b06f214440da836295cf157c017837b06f219943798369036a3d3a4dbcf3b0cc9013e043804f00191dfe3bf844308822a948288afe8eff2bbc1bd83790efe2bcc0ef83628eff) (ReplayFast.packedGroup 6 0x2f345d483f3095220345dc8687009e201c23f43f397521f6c40887d50ff61f843ef80030c7e052c1ea8b9501b602242358ac5005e118c5e98453179a041421c8a430a1a10a429e863d0c7611fc4038805009e2ee41ec83df01820fcc04688290f32148410484ea809f147428d8f2d163a000c31f814b07aa2e5406d808908d62b140178453179a0414521850d215e2cc41e1804f14f20594025879901160032406c63f0112036c2318bd308a62f341ea8b950a3212a420d8bb9215e41ac5988bd90b6e156c3cf463f8a32147431f90988e2308543cc819c8c7f036c044846317a6114c5e6851b0a323a322ddc5170a321c4428343d58112119c06d408981122e5406d83d508e22b1225cc7150a010f560448b9501b6000c0af85170a3641942528a790d9205a45c1408981b641cc5e685170a320224841843b158a2f4c38a906c8113036c1ea8089005e00c48438ac487ab036c2a7855b17b21c4c83e867a8113036c8398bcd0006057c28b851b094a1b245c1808901fa04145628141006a231a044c08907a912ce8578bb887ab14644ef419d87ea1484390408987321f5445f8ba90112036c8398bcd033a146c4c4419d88360f52044c3990faa18fc45f8ba90006036c28d87d9105e1dac3ef9073179a146428e8a01029611dc5e384b906e60ec404085390b0a02241f38bb881130674001821501b641cc5e68a430a1a12cc254808917a61e6483d872117b21d3c3a285d68973036c8398bcd0a3a146c50084770836000c0a582151486143402883ab0f3e16c4511879903d2208440684b9095216d45e9852517b21d143888a0a89731b6c521850d177212e48578521166216ec4144a238a32147425a908480ab01542c383b0917f036c28b851b0006057c25286c91706147479683c3163a097c53c463f8a2e26321eac5190a3a0ea41d383730f3e02041ea85b107da2ee222dc637212639a206dc0db172a18fc50d8bd308b611445e68bc70a32147475d8bb9095222fa22dc0db172a18fc50d8bd308b62f7439d87310e52145c28e8bc71fc22f6438c86250dfa288c50584071449286e23087f2917f146428e88bf13a518fe06d8b950792036c5ca863f1772427453c846117a62a7c10281f303f611a456281e1037e2f1c07980df10f918fe31f80db172a2f1c45fc3f1077a2ea2405c4311dfa005c2a487ae8c7f29e454f820503e614745e380f301be22b222dcbdd0a36146421c863f158a111422d8bcc81c7038c218463f88722f7410281f308ba2f3421e8bd30fe60ef41e48a9f178e03cc5d48a7901be0efc1f8909d17710efe28d85190a3a22fc20c88c081b72f7406d8439077d036e06d803115f200ac7728a9e81b72f742af839b0fb620c431f86370cc6000c5ee863f01b6047420b839102be1a7c780880b08e5286610a874b0a4a3c84357480b8a2e18dc2af839b0fb620c43ef87890f8b146473486650df306d485240898112014400640db97ba18fc31b80db0abe0e6c3ed88310006057c56287c50d3e199437c87ff17a51f165ee863f0c6e036c2af839b0fb620c432f86f9158a1bcc5e985170a32119428046f989521bf48548bb88c7f036c5ee855f07361f6c41887d501f61f7c0018a430a36143428c8bcd1d962dbc25b9081158912de31c87890abe144408186650cc608240cd863f05ce0b9426f84b70292202c40687b90f8a1e6480c804f1f81036e5ee855f07361f6c41887df0f121f5407d80031486146c28c80db179a3b2c5b786390df22f4c8408ac50a22040c331820903720b944c984e50cc9264e28b851b0a1a146428e8a27141e053480f80c1121b200c3ba46f997ba1f6c41887df0f12157c37c86f3089e146c28c8ecb16de145c83c8505158a06d428846f997ba146c28c8ecb16de108e31c866481b72f742af839b0fb620c43ea87fb0006057c31b84230852041456280db17a6243437c865f0d3e1ffa486c00302be1ca439b831f0da61ffe2328f008df32f4c56280030a2e146437c846514311be60a582150e8a3d6429240db97ba157c1cd87db106218dc3ea87fb0846036c03480030a2e146433286630df2264c10a878f8666398a06dc55f07361f543fd86370852041421187db10620e4400185170a32198c4c983330f1d000e8488bb9121a16d406d8b9514362f4c8518bcd095210ec00187ff17ba18dc214800b000a0f7c3f58ee68fff422c85b8af8800716d43fe87ff0fde1f6c1ef80031dcd422e8458f63158942de8458ac501b62e5450d8bd321462f3421d9091177212a448685b500623b9c3ea87e10ff60f7c56c808f16de2cc4324810d1c8d422e06d8b9514362f4c8518bcd0876243401781052115428e50d8bd3121a036c5ca851b0a323b2c5b79081158a00bc224810321172e84773508188aa41e250dd0b9143541fe02e87ae9437134c48680db172a156c2e9873b0e52146c28c8bc70c4a41fc50d908b21022f3483c8431158a03f47885081921a036c5ca88eb2102107420d90a314f242dc3ea8ee7005e062456250b7921a036c5ca855b21222ee42da87e107ba0fc45d4805d0f5e15ec3cf50a3921a036c5ca855b21222ee42da851b0a3a009476287d50fc20f741f88ba91e5a2c740258372a11741fc48680db172a156c8488bb911d6145c28e800707aa2814503860d0c2a149c45e8ec900fa29e283fc0db172a)) (q (ReplayFast.packedGroup 6 0x11745d98bbd0c6e000c2a9843d083a1cc439484690f3a1f9c3bc83fd0ade1c645dd86fd13cd0ff65d88a3b0146081428b851b03e6143428c8b0b077a29a40798b9d003e037c464804d1c8611e423b83f700e6233446584ad09561c420b5c0db009e000c84085210aaa00ac0b583fd17662ef421d863707361f543cf841d8a3614742c1858116263cb45ce43fd8056000c2aa9081010a10741fe84b184ea2d4220ec02b08762c143f5839a87fb000c2aa908117a229c422383c307362e8c3ea87e1083a0f720b5c0db009e148401580030aaa420428b850d0a32147429e816b147e2ecc5e885b5088e2f3c1cd87d50fb620c41fe8a7103120f0c5d1853500a2014c5e083f113a6275448484b109ae148c3b68e310f1605c229ad08107862e8c3b58bb3105a10761f88bc087fb4204828826f15e105ae001851b0a3a14d40b58a6904c62c4c1d9cf2d079d0eb63fa83fc82d7013c29a8bbd1476036c290802b0006155421d839b0fb620c43ea87fb0ed614f429c850d00d2062434386db095a0f0c5ce816b0bde0eb420e847708f203041d984d70cbe1a9441481e90a462ec21d9c5170a1a2784488849b13f61a9c352816f0f221c821d6c53d0a720eca0b5c3c3173a06240348a3b0a2e143428e83ad076211e40288bb113aa24242918fed02d51a1e015855508760e6c3ef877d0faa1fec28c851d0852002c07e89d3031200d428b8519176204ec4f881b5081202a229ac0db095214644bc4521a102000c5c58b9b171e154c31b84a90a6a18ec31f85b50a422e648288ae28c7f1dcc582463b8a3614742c18581161e3cb45c445359716146428e83c3171242ec5c64521800613ae1378a60896b2b8c238c26916850f5628d851d16463cb45d640db81b642045e540db809e036c24d804f01b62ed40018bd707aa11a45c8855308720e6c3ea876b0112290428b851b0a1a146428e84710d4e2dfc0c584eb07862f145d383f1121227444e989d50762052c10a816d096a01447f644eb89d6000a238c00308e213ae53a84b384ea2d4a238cbb50a3a0f0c5e28ba707e227621eac02b08d22e4206dc0db0056007c0148b9114ea2bd42bb8b0a81b72f5c83c8bcb0c6e000c2a98bb5010a0f541ec8b910882146c28c851d13ba277c4e780db07350f660218f3287ab41e45e580030e761ca428d851917aa2f14312860f13e627b420c89e287530a5c5a940898a3614742c1858116323cb45d3404f80060f642598471009e022206dc41d07a61f541b9879f008e0ea41ea40899ec62bd414e829117aa01ac597404f81b641cc39884eb0aaa00ac29083970fb202245e7856d1ec62bc4148804f1659148621d8aa489d741cc39885170a322e3c2548aa513e213844fb871317323d8c14e8ae289d30a5c5a140dba0e62ecc5da8b8b0876036c5dd85170a32277c4f084d70e26279a044c7ef011112ce83980a3040a07cc0fd851915822aec0f08abf095212cc49f843b156e41945248abd01e6037c44044b395762b048398abf09521cc455285170a32138c4f843f384d22ac21ecc46b15822aec1ec8ac707e61f5456080a303e607ec0f083d9158e1c4c2b6843906d6114c55f84b315660d2c556828d156112ce2548ad90ffa1fbc5828535096608f400e804507362ada1f9c0a303e607ec0f08abb07e62b02259caa7052e2ac2208c4a915b10fce38987fb0fc210e41b58453157e12a45828ad90b7a2acc1a58aac87b3146c28c83d9157e191c21b8013053a3bc455343d98b6a10e458287e10faa3ba455b8573053a317455343d58af61ebc5d343ab821a0bda06dc29d1ec62ba2044c5b5160a0a747b18af080d715b4027c7131851000e06d804f153e000c5628f6316ad000e1d583d5172a013c54f802b011210e406d806b17a6114c5e6810507b20e6c3ea87df0fc21fec3be8429000614f45988b0509650f6604480db0756013c0358453179a04145e983d5172a2a7c21c85350a6e156c2148bd90ffa1fbc582903f177101ae044846301b5000e0278a9f01060f545ca802b01b6000c0df810501520dcc14a829100d62f6457c8a790ada3e0a1d5c04f153e022406d845308c62f345e984a9211e2ee2027c04f178d067628c851d1d75013e1ea8b9501b602242358ac5005e118c5e98439072a1f543fd87e108a62f34082804f033a2ee425483f1085214f41ec419d87aa2e5406d808908d62b14017846317a610e41ca804f0fae1fdc3ea87fb0fbe000c31f814b08a62f340828a430a1a42bc598819d07e614ec1d583a70852003425680870f320854108841087e706741ea8b950a3241ac5ec855b215e2cc42db873b0e52189404480db08a62f3431f846b158a00bc2318bd308720e5402784770fb620443ea80030296041432b8a430a2e143428e880d0f3e18f41f984e909d6283c10481b901821e62274c50d0a3214742908825108a1aa427484070936284a274c49b14550fce28c851d07ea18ea0cec3d5172a14648358bd90ab642bc59885b70e761ca4312808901b6114c5e6863f08d62b14017846317a610e41ca804f08ee1f5c3fb87db10221f543fd81051486143428e83f3101a1e7c31e84e90a420674390863b8c1a2842274c5170a1a14642748a290df6183439043f388ee14ec2c283a7085212ac39085210c26103a027c7df0faa000c31f814b0112036c2318bd308a6) (ReplayFast.packedGroup 6 0x11431d83c9104a02240228f190c750226137847a808b16042c18807008a10e4226844307aa41cc1fe4045900e00bc2c08583008a0c7c411857f0a6614ec2bd851b0a1a14742cd83d50d920e643ea87df0ff61e243dd8f2d0f5e0f0c023882506022c2484b83fd020a10a42138f1102520dcc0cd814b08fe059404480bf12191eee403802f0a6601142c085830b360f5436483990faa03ec18f857f0a7615ec588883f1dfe20941808b650c920bd400b824c860300bc1cc87d50ff603ec28b851b02063c44172815f02c20c0425287bb08a620141fe847f084d20fe17d830316ca040c172459b900e00bc299853b0b3520a601783990faa03ec08182e520323c42411c51b0a3a28e47968a34900f16042c180450a6614ec2cc816b07e611ec840872100620ff41ea84410b37166c79e47878a2e146447988f109b2076446e44b99622016c72044af96ca3cb458440458b061604410804504ee20921fec51b0a3a2c5c7968ba282c7297c1ea4045808a425c2c18581104214cc29d83c31746208c1fe84af0972058c1ea86a707923cf431d4163808a160441183fd0b0620841e4863b212e16041e18ba3097212bc0828a390afe14cc29d850d07323c443ea87df02ce058c3fd87890852109c094847f0336201c3cc80c10113145c28e8983130a118c26c8088897316042c184390886111431d906507a912be01783c90c7501162c18581104215ec10087370632208c1fe88bf162201140108eff14c901162c185811042208c1fe88bf1622080439b83190af63bfc41183fd0b02160c41088bf16ca040c412804502d216042c185330a7610e45ed81270c761e1c233883f168e0f52022c5830b02208441183fd104a05a4440847b105222fc39487370b323c0436988ed0b0241cc5d18583104a1cec102872903e61664221843f0c76022402290611e662e7c54b80f3095e189425c48bf8b0614cc2bd851b0a32147479687af07862c2452883bd002e040c0b4863b1e22110c21c8431162d22062c1858110e709b4410482984021cdc18c85810b0615ec78483c31dfe2c42412c51b0a3a29947968a509047160c2c088210b32047436d826d08f5208628d851d16ee3cb4586480d95ca1ff61348b448feb0fcc0c583f3021a1de401d81d902751f9e2a585450bc911ee28d851d08f51e4604a82848ef3013c83747218d921c823b9c26904de29623b4c3f3009e41bc3b484a303b2397a3b4ca6b07e51c860c5846b1e011a8628c851d012e0fb21f9c16b154e0fcc001416b8d42426c36d86a102d60f4e7b28ac682d71b6c1e9816b156d0f4e3508a1b07a505ae36d851d0d4214645648ebb157616d439080030aa60ff43b9816b0ed11dce36d86a115921c8400185530a3a146475d8abb0b6a0ff40b58fe70b3d1da6411879d105e1f742eb865d07251c8628d85190c6e18e455f8ecb15651c460ed85170a321bee23285028db70f4c35081db0a2e1464281846507a51a861e9804f1506119435081dd1fd51aa60c487fe8d432a44001827315190b262a882c88d0f07641b6465f85ea0d621e9cf670cbe013c00187310e52146c28c851d15060ff45638ac10aa21a1c56487190dfa3aec55d85b513ee12a455f8ecb156618e4411882f07a51a1e027909b1505197e02790511eca2a0a2f7c45320e5013e027903f0bdd12e630780df0971115e22b90728bdf17bc02790af052a0a6c59345ef809e2b1c2f78afd0a3214741f28543047512be28d851d0b06160425745ef809e42bc2f7829d05222cca2f7d03f009d16e62bb8f068973146c28c84b88a6b0fc402a40db836a140a027c53501b642340274535809e119406d45238de61412290c0351e06050225cc8cf11aa106446944af97563cb458f446f83ba145c28c846f215912b62e282868957116483c447b8b0616045668f2d15c911de10d87531afe0e22236c18b0ffd036e55d80db157a0fc455e80a300061cec102872903e614744628ab088bb118474044218a2e146423684b8883b0dcc210879e87a7175c0b5c6111561036e001851d0a361072027c0030a36147402780db15822aec0b583d3083b2ae479683c31556098c52443d395922b0455b84470aa600ac1cd87d50fc2021405181f303f607841e983db07e22af21e9c3fd088e154c015839b0fb620c43ea876b1462146c2868519095212bc55f8ecb156618e456586a10d4a1e7c2dc83d31052201420e847b08fa014c1d8441d8a2e146c28e8a0d09b224f21fec51b0a3a160c2c08aab1e5a2ae20b5c00302d62afc2548abd014608140f985190a3a0ef41e48ab9149203cc859416b810a146c28c84511dfa10c42a4854501fa005c58587af14922ae455e801f07e201343b487e31c85036e02780a3040a145c0f985190a3a036c0b5845d07fa11a41de83c901e610745e08ba314e20fc406f88bd11861354460441d809e036c0b583fd083a10f45e480a3040a07cc1de83c9175a03cc54083bf87e2037c1df441d809e036c0b583fd08d242d21fec003177a0ff423b841d0d4e2de40c584691e0111de5de845d176610f451d80a3040a1ca428b851b03e6143439b85190a3a1b4c234818b17620ef41e48b9d14d203cc06f88bd10e6233446588c907ee052c36d84ad08ee1c4220ecbbd08ba2ecc21e80a3040a145c28d81f30a3a11a42528a211762062407988d687fb)))) (q (q (q (ReplayFast.packedGroup 6 0x16641f9872107f106e68208b4282cb09b413b8ae320822932046c16504e609dc0dc816504da0c9c04685550b322a1c027802706de04141cc87df0f1204a41f6c5170a3206d4853842482cb16641fc872107e60dbc017855507321f7c3c48327020a1b240b2834502be048c0c9808d1dbe12ba0b2c14d07f21b240b28edf0b321c841f9802f0aaa0dbc1cc87df0f121f541938105011a12c419a8fd307da09a4546904716a50fb63fd87e1029a011410281f30a3214745438adb15ae2bd413a8641074229343cf8ae900b616c407b83ed002201fa258c6c91dbe166439083f30682057c0c98123095f1dcc7e98425950e06fc57a41658c920c0c17a82f3002e05921dfc4b114e1023604683278bde0c9c13a8a71206e09a457843278bde2d42046c599064e426c04683f30ed21c8457e826d1709023684d8327011a109457e408d805e02242aa836f07321f543fd87e1020a426c1df808d21622bd2046c51920d62ba451984a9011a277a1dfc51920d600bc2aa836f07321f7c3c487d50ff604140a6826904da1dcc09481b50b762d245a98b3f08220efc59c44718ada3b8438989e8884b09a45ae43278b320c9c39083f3005e15541b783990fbe1e2408286c90146174c2cc873b0e52189c28b8519025225fc2ce8995132e106e3a58792864f0fe4136827704e60c9a1fccb3f04ea09a452e903715bd0f565038a1f0812233a193cad7037340dc52c414d8b320534027816b07e62a245669081162e06e41fc8b23088210f45878a1b163106e62cc814d07e6013c544816b159a420458b8557008a106c59181b90c6e057c1938425161e11c479e83990d3e1f543ff87fb0f3e2c642d883d50d422c7c58987f508222c22212cb2321022c5c39887290a3211a40ce8a1b1fc22c4c58c8b1f0e322872193c599029a05ac1938acc883716640a683f302d62b341fcc721064d06e62cc814d07e6013c544816b159a06e4193c26d161906e60c588ed031611943c38b18829b0dbc25781b9161e1554788814d16460fe41b782010e6e057c78086c9161a0c6c193895e87fb2c844af414d87f20dbc0dc8b0f0b3211c42aa83990fb620c40a68b17095e18dc788866302be0ff21fcc36f03722c3c2cc84710aaa0e643ed88310fbe1e240a68b1707f22c642318b230c6e145c3e243f986de02240dc8b0f0b3211c42aa83990faa1fec3f0814d162e12bc51a85190a3a023458990af207e3aec5818b1f052a2a22046c5170a1a146428e84a9084a27c421489d30a7a18f424e849b07be243c4fa808d042a1d2c1fc43a189520e8458241b9829a2c5c0dc84611632022458a841b162642bc0ce8b03151240fc14a8b1e8837146428e83d787e212a44e941b9829a2c5c257836f0112146428e81b92082294458a8021213a2c4c1f8800d140615442548b1f1d022c62006c04d008a146c28c851d07e228045018e4308361fa43f1800d07ae1e820dcc14d162e02240228b230aa618dc58a909d16260fc41e48a510372390c2d88a7683730084044804d029a2c5c31b8553095e0dbc02285190a3a390c50187e90fc600343d0808107ae0fb4589414d86de047404482010a361cdc28c851d0b32105c765831d03722c3c1e48451162a41cc77e8431037a152c00c831f07da2c4c1f88a0113561a240a68f4708f906e628d84af06de145c2cc855508e206e48398efd164618c479e8f110d3e40420dcc3990fb620c43ef87890faa03ec28d85191d962c2420b84af146a1434227845316322c8c31c81b8895f146c28c810502062c5c7658b0888e300bc018816b15990efe02d83031c821524179816586061cfc102816486df11c41df836f095e13ac21c907308861442257c43908e241cc1df84af088611fc1368b7c895f10e423883bf06de11fc1368b7488ff145c28d86c903261292238c3bf06de11c41df855706de10e408e80450a36146428e844d08923c545eb8b231d9610c477e8b7301fa006400b85490c62152c1f68bbd08fe0b9417d824c88ff1ec429f85b51d022f7a1dfc36f077e11fc2578ae3089a2c02257c439023a146c28c84b7089a12bc78a44b78872146c28c8b8f095f10c458d8efc88ff0efc21c90731fa62bc21dfc36f088610fc2228ae317362e4481b8aeb077d10862ba877e877f298413b8b7486df02241b785770872151477e857309721fcc1e483be86df10e458584390112146c28c847f095e38ac1df836f08610efe1df8a71088a108454043bf8872427410281f304de2a1c5748af101e60efc57644af896e12bc21f8af10a2309bc53844b989722f5c2228bca8973112c21f8bd0896f10e483984af08962c041378a80895f2bd41378a7488ff10e478341bd8e52145c28d87371e121b4c25241b98a223cf4788866505ca06e40de84b709ca264a044c089104a11fc13a8b4488ff147428d8f2d0112209413a8b0688f7146c28c880a87fb1a7c78043d58b6216d43508b1286030c0c19e416586960ae20b1c1d91f1102261e1880d011215047c140bf8faa0e62044c7290e6e166483f8165011202fc410830115ca40dc0b1430182ca022405f887285c7110c1cd4165a0fe2c4402d82010e6e0b8c0b283190499059683f8b111dfe05943fe8ae5206e0f542a98b110c7220fc3d987dd079239bc5c441658b3205ac40640bfa0fe12e2044c51b0a3a12ba022c5810b06) (ReplayFast.packedGroup 6 0x133c26481ab08652c166a8826718a52c0e27884ce95f30f3c2498f2c95b3282c1034acb80620e6a563c68306561aba562c0cb1e7d2ace1da8606955b1d4c7ab4aa5822a081a512c1b1035210d2461c465140115e608a88a883c7078c2bc8299191e0a5c46182511909078e51885790a820a64145896f04a2099c51281e30a8615043c88f9f1ac5078e0198243141e02ac0f1496f859e0b4c4b74a25984e230c61142438e4e08ac4c48033016e283c03e809515223d520f2ca29099d078e11587271312032454890208343289405b41738e7a1cec71f8a17040e3ed40d08243003505be0b981e302dd07060f281c095231cbc39d87270e6a393c4284a3f9e5a3b0c15a4987930e226446cc409132d0b5646c82d905a928ae1478d208d13077c1b645798d1215e451583cd10ce21cc1398aac94571a241e685791dca28ac51f8a5184e6096468e4a3f918609cc5284a2b9a8a350c1478d211186097468a48778e9a2a42344c5790d1221da46cc97f10d20cac447487790ee15ac46c4877954a21dc46ccbe304e22ab243bc5750e6a1c9c4c48ea7044e1b4c43b8a3f145521de16982d111b20ccc43b4aada02a3512552c0f5106d1a262bc87270d123a9c4c489d285ab25fc4b0832b11e90b0e16a82d705b20b0c4424a3f9c66384c3088e108d1315e4344856b0b5628fc41b82bf019203e41128aad05a62a92556cd45180a0a3c69088c31487096c68a46898af23b9441b82bf019203e434487d11186290a344c0c901f2089434488f70e3d2a9616789058666241254fca9f188e097460a4a9f84ea096c6be4a5f84e209645ff4a3f859e0b4c4e64a35947e297a2bcca35079a15e24c9c5430a823da44c980f69523084c7d840af812602ba511c097016506b60d181ad06d50b0616982c08af328d42a1854115222a941c58a9f0c0e3e7c06580f7006601f403a857914452a7e1c5873d0e7603247b4803300fa15e41a08aad040e0c2454f8fca955b3da4555c033141d2a965488a3500fa15e41a24a9f812a23722bcc8670af12a4651a886711ae28aa544cd53053631da51aca31146a16ac2a185411512181c06580f904560afe16982be9513032475880f9044a0d1253fc1b106b128d651a8a310a86150453f8607057e032c1c580f894ff3ac453dc2cf1385290e521827514a329446ad4a7980ce092a536cbff04ba3032535c6c9068928d651a88d694bf349c1468c7c94a30a3c69249f5819a27d2467c2d1119d290e6078a41851e300251fc29b051e31ba51dcd53051e348a51cc213070928d65188ee501e928c61698a2b85a22262505c1f714160ad2514c1b1034e0daa160c2c1113122a61a682f69117222c0fe8ff891171cf439d8735040e3fdc18e42bf92de0afc4a342c18582251a16ac2d511520afc4454a27944e185c30a8d0e944f341c3088d048d131c9c39a86890f65288e1a08a23144b025c1e1840094471cf439a8fcb00360c7408a857a943b1a0c0a48e668af30f242bc4a159ca2081a509c00f20d128460ec80b4815f0724057493f807624fa4a7c5430a82253a2bcc6c90af1283e04981c9016d235e50788d71ab5283e30a86111aa128360108c0694170d4404e8fb4940f0d441434385870a280e7bf87ca9403077409f49f5812a0ad24f9c35d05ed27a61b080b493a7088405a49ab83b204fa4cace4b0275253e758894e9327032c303498984563a9a4afcea703a602d24a7cfa50c0d24fe0ec8baf027524f60ef80b492531a0c357490f820a0dca486cef51ce1237606482b491af185c6a948d58192087c07c48d3812a02ca465c0330165232631c88c782060b9a461c5430a82230a462c21f01e10c9e081832691870abc1258015050923061578282917f068408d48818aaa2f6a2f7c5ef14f51bb639786ec81d3085c074487f8aa62d1a171c02f05c521ce80b8cc6907f40d478247318b121cc241ec5551ea120961bd8c54904700ac1cd482181a238b2406c74b10791fd62b187f490171d9475348078446285236dc11d0db520160658e5a8ffb146471d414d829a2c723fac031072d1fa60f581f701ed1f8e1b681a506b11f162aa8ec48f7715dc75e43ed888a0fb23d9c71f04ca09cc60647b19f6a0a023d7c04114fd1e8601a818902811e4e2c4858b0e811e1e2798fe48eff02540488e488ee7069c26647698e6a1cbc32a8f248e7f07d40f681e08e6316fc2b2854c8e430184103468980d21b4c2ba863d8e3e18ee1388277203917ae10f80c7040d166e152825504a2295a0a8cefb049a05447a2457f8c9a0bda2bdc51d0196081a29fc21302d914ce2cb8eb48a4f24a44b5812111d114467b2862889d717f42a644c38c9219ca25cc09f09860faa25bc095050d12d6393872f0e3112c63b08c62895f17ac293445b864a0c8c4914425a0ee2a521fcc3f113ad0fb6016845a87af2ef48578b34864f18e417241b98e9608547e3901e82cb192433a408d894619e2006c08d001a3c6481b8a6104ea2d0a006c08d040a07cc0fd8165064e04741b7800d096a410423380f30ee62b7c1f68a8715da293436480df1dbe078443f400d811a0034571826904de06e4530400d811a0594193836f0bde02240ce90612082119c7f083f90aa20f5c5788ae915da2934082894f00190f5e04485190a3a09a41378b5114ea29a41eb8a6c87f32bf41378a7c864f)) (q (ReplayFast.packedGroup 6 0x3aee19489989d3f35d41298d3a9d1b095c6b34921865a0cbc4904e819b7e325414e8d2c922b3a0448a89c49d030cbc19988fe9a430a746904e398bae39d41c94915865a245270bc3cd0c51365e71c8e171b2e0a446524e3384ae35da3d1cf9d1aed09e613c87a30f952c6658c8e329cef05ec1034e6f8aca1782731c1711ee60e02730c05b18b1203e40787d89cab3b5462c4d7f8abe00bc2268f3b0ccd218e6bf88631e25390e6518257190138ee71d8cf5088e339271dc44b08923742719cd351bde095c6b74923865e248a6bdc22d1c4d16462c8824894db29b46bd4e3188a20e8a716cc2d1b7a098c6b34cab9a8a32ac1488d9a9c2f38e41498d969c2730f41378d3c8dbb023c36e4da18e7a1cec80684329a3b111c68b4b1d8ade180258bc9e313c2101c4e74a6d962e2c745364cfd8abe3d3267cc1050abe11047884cf78abe3572625ccf719fa110467c4c4784d6304a610c10508863c42606c5611c0d2ffe68e8c21181a2ffc1308c049843311c13682531841311e6258c469a3b368413b825f04d634726d0cda11a2a098c6a14da184de09546be4c598b22092a626ce07089a33ca625c25718292ff60128d1690cb21942b085631ba12fe65fc844d0886385a5fcce0f088a382a5fbcc4b17ee2fe42208bfc9897312c226844318b1312e62684451895363601d845918c535ee6c68c3b1af6300a6c6cd8d1e5e344a6c6c26f04aa35d26c1cc3b04da300a6bfcd7f1e25294e6748cef19ca294c6764d7f888a11346e44aff80262bfa6bdc26f04ae304a6b1c6370cc9356e3f583dc9aa730f46018293184934a66f882931b1d349e04980b69a33346413b825f1b05346670882631af523ee2fe8e9f18a50c9619288fa9a1f0abc5ec4d09805e113468b489b8ca6226a683c02d17ed34162ad8d4c95132a2414c8cbd052e2a22680cd35053a3272670cd3b1b2a0a4c7014ccb9b160a4c69748df9a620a4c6c6420d841a237a4cdc4d913bd24c6195899a91bf237c49842a38e9a0a8c1c449b18e7a1cec47ed00d0861116e22d89b1066223f2663cd0908823402654cca30d4e329a17fc68305fd218e4318cec91c3086c3a98f84907720ec7c5420d91be084c10688e09363116c4d84ab38b1e2aca216c42d09490a8e15186ac991f32a406e8c42990b10244844c7f90ae2e0233ec67d1f8131f62798f949623086458848a1891e26ea44dc119086921e64bf8891066221a21c2c683064a0e12435c87910d60cc4195889a90f322ac43c8323114107ae0f5853098df06441184c6b9d4e07b418d48a98e7a1cec39a831d040e22a439e873b02222a92631c10f027931762b783ce98ab163c1dd4c5381961002358c6810d62407a1c2c74d070928e63a68a3891bf086c107821511bd309e2e482889847006417b4b9583da2e52498c903041224c260ec9c31382101c4dc44df89be27c25dcc73d0e5e1cec3938bb89803171c1f44091812602441034bdd83263a9a5d7d021016905ce0b98baf17b92b6639e873b055e0ac456c4bdd82e6220a4f4c9e90bc92c7e39e873b0fa22cd473b417385a605ca58acb15181d05ce0b98b1f1e82251a5ecc5c905092f4e15e8942979b0f3c24a83ba978f02741034bb99df6093a471c2bd11c52ec60f58fd8975b171c7554b838bea1792548c1ed170519f633e903094f7135c4bc4173857a05ca427c4d90336213a445cccb051e33520b9c17312851f462e482828bab0a6414b8c6a85df17544c0417382e60b4c2fd8a7a84870abc3e841ada02a404a0b9cbaf175a180c0b98361035a090c7b441ad9d622eba0b9c727131208ac06485ff0c063ac403a8079068205cc54888dd111612dc7b44173941606b4157817300360bbc1b54b6585320a2c67044f589ea2d925d7c5fb14612eb60d08be697570d0475348db85a6236a467c2d3119d24a660e82671a311e5672a89288c0f0f3407a43718a92152c303416d8242084c27383710f961f3c3c6879502d92ea675e8ba3847a00dc07a4b9d85d63c925cdc319062e05641254b9583fa03e25c2c34113112e0e0fe80f696ff1cbc39a82eb063a07d41ac4b77807604ea5b9c5bf0bbd07062e4879082db07040b64b6f8b1216ba300c5bf0bc113ae30084ea96cb10ac3b94aef9cc214fa38dc6530a991ac64008aee8d5b1ac438d86ac8d5f1a043574b33834217823d9c7b304e21c7a598c2bd166528ee5988a3a96af035c103488d85a20af44464b4780fa03d259ac09905092cc614c8b3096670b3c4a64b319b420a2c6a94b23801e005410f80b69643123c7964b1f857a2c7a0d0c2bd03422c7e2fd894291cb0b3c15e88e492a30b3c15e8950963b09a41288c2096332c646a882511b052c6e7cf8f5c963309a412e8d18962f09d412d82671a392c561458c26946b323c51a4b1389ee3e524abc34b0505254e4ab840912a52c463a58528961f006400b80d6910b0b4416782bd11092c360ad831c91070b4415e8882958b01f456249f593ea3ed246dc2d111b5264e38b87aa925f24bc090898e83430684518494f866e1b4a0f1cd29051a31fa0d0c96f0456078c2a185410bc60d8458686070196253c4c9807903412c364b78eb10192078c4b7822b0bc60d842a0824301ed2c2e5858c7305163222585c297051a34824a3c2bd128d017602e8400961339e43d54b05960a09d41348c08960f) (ReplayFast.packedGroup 6 0x15b485d50bf84563aa27dacfb50825429e3b28bdc8f7b3f9c21a435594520d543de4d7d8eae29ba68ac70514dd06060c081e0851317341a9828894a335f45288d1498db31b412890a698db320c1348c6c8b7f16fc2e0874096af02445ab50998bf6426285ec7251d4d42ee5f3854d0b8a3922455c2cf115524be49788f4a1733f1410f820701ee02ac71f50b78b7e17147c350b59ff20e343a050b38c8e10d2858c6690cda15327fec77f1ff942b638a82aaa15300ac1cb48a5806a22924a6c187140122960c3814091131d740d742c791120b1c16288a49113253416d8888a117171484550a784ba31ea6a1c0cb018a0fa268acd7d1a2a09746a150a38c5205cc2f290998eae18b26bec2691af942463bf80b6a11b1c9439a862ca11712b414180990575420601784491e9d41fe2fc8c54a0c3032c840505b8b1a415282bc5c5096d41560a9862e9b0b36140024b0d8d362c3280fce07194e0a546cc4fd7844e3cf2260c5cb09820faa7e1c24d1dee017c7244c7f98fe39ca411c44710453ede1bd837920a92f761138bdc9eab146c7e14f53887204fc7974da38ada17826adc637020a415a6aac5730745050e7258141028605e47a94cf7806a41823ccc37502921e6248fc911123e2422525c2a51496096c56a4651817a194265fc695165d312e2ee8ecc988f1d944c44bb585020a0c00c8bb497f3164477b862c97af032446e8e49040e180c3174bc7850202645e34bd584a609546164bcb988e359a25ec4bd085d2f165fc8c4a89f70e3c24f834109f60e3a5dac5470a960bdc5cd4ba7866625fa27dc7ab09f63edc27e8223066e3b740ef835b10ce03dc0628281172f2e440f1c1e316d52e464ba8fed13012dae6538b539b320a4469f4b4190c625d2597c34506352ca665f8da3052235520b7c16f04263f5a57ac107203d2bbe39a8e6106352b862e183ea8a7f084c29f49cd8aaa33da482c32f12092496492832d13992b062a385430b5d2a961f883ca953b0dfc3b185fb0e812a4e1be8157154a29d6348831890eb1d340a58aef0d5d0a3e5a08875172e0a3c82d829b15250a3e43a8b9716820a3c594487596824164594828b15c21ede1bd81f103f20de4828836506c63d947aa46ab8426085c43a46a182961aaa259c93313ce13944f0406b8f6e2f14560800316a6185c39d87290c5a12cc53a806b15ea147475e85410a8641fc3508ba707f22ed23dbcbc51582000c5a986170e761ca4316820503e62a7407b87b689672b042598002958301ac0a28af492ab020c1b943a9878e000a035cbd512aa01ac1d48955965e0a2c5a943cb9ab61fd21d4c3cb07522a721e5c95516a609a41338003079629d24aac095172225545b5834b095a2f524aacac117ae2f2c8458bd5089a00b42b084ad068e25541734ac195822d4c14b908ca11f11044118f391ac5423654e8095155300ec5544bd597aa0a645a94bcb820a040c5e5508b8c7218dc5e5cb6b212e2f2a214c6370851421e3b28626a10b0dfc3018740835f3c9431641ab835e06aa832c03320c941f63ae87570ce50f86373854d07c2133a289d07d0ce5143e28785128c8b19143238772a10719cc2b685670c49143e287849112f53eb62b38672960716b431641ab8356006a375c1b11f5907ae3ac84f103d62c0a373c6e70dd61532840c5f91c8941ee06584048a27144c4bb507983be142a83bc7570c5541ce069801a8ff31fe43f2506f89220eea836c5470bc11fb63fb87eca0d3005c09e5039807640e2832c09700354186087801aa08f11a41ec503983b23df280fc64105c940762da83dea0333e0c2a08f9e930b1034205898493df15b44f7501386fa1a443a0478f842201c43c75011814240e2807c68f0da53fee3b185f90a6207bc2024c918342214a0f1c1e3052e0a2c6484ff986a63fea7ecc5fb1cb23f6415b42f38c9a0bca50aca151cb13fde00a80cd049a39627f6c65d12fd3f9e327864b0e811a4e34987410c9e12327ecc0cd050d3f2e2e085e49f8f16341264fc1882a3ed63fc87d89f63191432187408d1b1b1c4d042ab8aea19ea09cc6e506b104c609881391e55030e06182aa8d171a34345854c8d570cb43554f9b8eba3cc434586690da53dce2fc878d8ec618b2355c07105b6403c7b98e968a7f052c340874d07121f2c3c68803108e14fc80f84450d553e2e3b089888b5716942d54f5d8e9e3d722d5c5ab1d693e163aa87189eff0ed48044f5d843210342944f59843e3d5638b81e09ea317e43ab821f1f35203e3b285f90196214c31587c71c8913b62258e71101e13b274fce8d1d3e09b41308d128b27164c3a0463f8c6e18fa7a6cdbb1b7e1bf46e04f47826604b41bf8f2b040e068c7dc4f4580363cac02d82ba9afb09441328d7c9e7b054c0ca4f3b8c8e10ba799cdc71bda11246754f2f9c76372c700844d19dd3c862248dc88bbb15042ee465188161942746cdbd1d1a34b278aca0307113c4e6e58df5088633ba783c5c10bbd3c1639787230c4d3b8639787230c553b7e0a983448257003400141258eba18b2002c12b000a0492170c98f12d6225417089829d770abc7304d9799460a446ca43ed8ac20fb26c6ca351b2d34160ed8d8c9627174c6824b038dc62c0a460c5c9118113d637384f494f31b8c58945158b2e29e21d6c515075926a64d48ebb138926a6190832f1351))) (q (q (ReplayFast.packedGroup 6 0x4c21885ad078e003447680f1077e2f120dec00d01b606f21dfcbd1157e2e3c5388bc102d2113448b400da24a003400180db224103c628d851911da23c420c88ee801b036c006826304c2297206dc1451dca036c7cb8f1914c22a54001873b040a1ca40f980f11686189c3088a7281b73b9406d42e3820a1f7c3c490d30251036e7cb814502d6000c1df80db14fa291c1718a69215e0a5452a42e38aaa00bc26a806b0a2e14642da847b020a110c17187df0f1204a40da85050de61c548478a8088f713540358a7108ae425c23d8a8116d22994226883c81b7146428e80db0f8a0f942a1823c8f8b146428e801107cd036e26a806b15d605140018e77077e05ac01780db20ea11345de8efd0f8a02147bc40db828a000c0b583bf164e146c28c827501b603f42188b5081b7204c3ef8789005e135403585170a32036a593c02f09aa01ac28b8519020a110c40987df0f12036e06d8128877f0514001816b005e1354035843908c6113c1df8a47151e2a8c54d88130fbe1e2409481b522590efe21c81451f2e000c89787df0f123bd4857814500063e5c26a806b08c6113c21c912f0faa44c473b816b005e09d41df810512aa2c9a898c045150229c453e8a550c6e0b22897c8131dd229f277ac14502d6000c7cb843909aa01ac23183bf0aaa01148978a8114fa29a431b8ee90b6a3bd2897c439005e041409481b509aa01ac231827516c244b640987db1062155426a806b0a2e1464852d0a51ac50efe26a806b089e05141df800294cf157c533512b8a9219e2894ca611a2e2a02893cb431a2e2d8288cc56d223111fe26a806b08c611fa892c4d508c601aa171c55505c5445e26a911700d53fc60078ff0950b07745425123801e092a88bc463222d448688b84d508de01aa5b1d09716c54286081812695932e1c8508ac887431f843fd83a0934b39c43ea80fb02062692850c1691501269631c83270abe39c485087db0656269288fd11f005e0094524511f956e00845304b3f84ce2cfa88ec035027542060df90809b0b00bc6c24611973218445a1511b805e04a476bced7072944662e287130bbd108e2b08422967318dc31c8b3915e12dc628d851916e23b2c5e74b39a12e2b6a459c8b31671287e12e825715ad26be19789ae940b287c5025117840207cc3628f01079a065277ec51b0a3203f4082843117a12da631886370c723bf45b451158316444e368834493cf276c20488ba89ab145c26a897a91673b2c5a844d5a226445426a89e706c2245424d911689ab22cc28c84d5093625fa459d11906c2445226bc8bb09ae22ca88cc9e712d21a7c1a282cf167d445e28c84d493ef29bc12649e78a32127426ac97909aa25d226dc9df13e227f426d89e093bf277c27084d513ed277e4f384d713bd24d626c893b09ae24d226cc4d909ca27da88ac5170a3229ee53d8980a227145c28c8f349337444c271899aa22724d426a8932a223152c2a285e0a21f1c4c2f1510d8ade178273bc04b009a02220c6c011002a027403f818d1ced287e204840b143d3f6e0198fda96472c6c591824aa2170de43b28fe6a2130c7c62388f69ca7074c72951078aee08ea6adc1691ab544160828443084d26de2b18031088226da881c55f088e1bf43b88ee694f729ec4bd4edf9dbe0c72880c1491cc543fe3ae8b028cf7159c33d472180ca1c8287ecfc503c143ee05085cf05093d6e1ac8207055a3d6a22fc56708be191c36386789c6f117c8264001800200240934a7794ee0ec23d6c7ad1099348e39a87270da5116622c8cd2991717342a645938b1e164a63bcc770516322a63bcd23051a31da664ccc91c6d2ab60a58aac99930a5c14c8cc8a1f3365412b8d6092e31d744b850e38ab63b22731c2131cc52f563fb84128c3b0d0c47b8afa83f71cbc31641f983f207ea208c43b082117b62f6861c8fd7156c3f54ad984a22f5231ec0690c79292e56c8b1e8c9f06a487144bd8c9e12f22cdc59b1495208e2af8822939b158c4e650f78eca3a0a7ebc3351fad1aae10d86aa953b145c54e50f5812a3fe2879c2d3128d28761ba8a1c91f723ec83d4b1f8b922c7a51cc331147117be32385ee947f17c451f50f18cb6344c696825f180543be6948d34a1db156c2eb42a9879a30920cfc19f055143ae0658e44a1d301c40734531845214c23f7c7ef0db9439e39381ef1d4d439609c836281d31d4c05e80e892e316b44b8408d893a0232871c2e906b143862c68efe8d831ad43608740a1bf11242218e14a1071d8c27e9082a1bb26342068894a13f00bc84f4bcb8eba1b44316490d8abe0e6219cc75d0672262232dcbd5179514963a285248cb3196c32c890ca1b705cc3e9483d8aaa20f42c08ef4a1b313fc2394877866221da74fc75b13112bee5858afa969b362469682931b7d2bee6c48d2d05223252420c24d057518763a882cb0c3907ee0fd8740882300c42b18afb08211ed62af863915ea1ed44208b4c8fe31a4418b47eb87e242a43f587f0909f1d144274a5194a23a7a86bc34b21794356185824ca187089c86150bd844e0cd40a990bd0631434e0da85069b0f361c64982911a5543462fc83fea19f0cdc348831903da3aa2866c64f085d432e1668796a193087450b50c785a20b3c45150c5844e1d94861c3351d4d139e2738936920f0ccc1978906898b1d0426287bca183) (ReplayFast.packedGroup 6 0x7cc01780031fd21f6c41887df0f121f543fd8555001a01a4171400181e207cc01780031fd21f5c3b787db10621f7c3c487d50ff61554022800d00d21354035805300022eec307859f0d3e0534095836f177a1a9c5bc81931e02113c5d982e3820a18dc73484291ac6308488282091f22052c30f414d80060e64000c003001a00040a6808904ae066e1e18ae4829b014c000814d0e761ca407886250a3a0fe20a6c0f103e600bc0018fe90faa1dac022860f0b3a2bf412b808902560fc45ef83b11a12001c29e83ca8003014c000800d006e03c40f9802f00063fa43ec882f0fae1dbc2aa804516ba183c2da85d70b3e08f42ba865916c1000607881f3005e000c7f487d70fee1f7c3c487d50ed60114006861704ba02240a6836f07e20ec4209800101b2057c7854053801a0b8c7e7819b0006287c51980f103e600bc0018fe90fae1fdc3ed88310faa1f843b58555008a0224095836f07e22c041d88b39000e002402980511a1219941ed911b0b3a213c207419b81e207cc01780031fd21f7c3c487d50fc21dac022826d04d2095c044836f07e20ec4003800900a6014400083db223608240cd800d00d2143451b8fee85c70b8c574800304d22d221ccc25d16910b8e7e7800c82e3192472340f183e6135403581710d3e126c1718bc108ae12ac84b8bc901e22af2171c00d079a000c1718bc908fe04ac1308b7a85c705c434f800d079a07cc22086371a12345c0b5803115d905c60f9800d079a000c2aa83c3173e28f403484d500d6145c28d850d0d522af4017861102be129421c8463089e0e645e48bc10faa1f7c3ed8637020a1dac3fd87891062109c214812910fe358c23c819b041205c43c588090eda3e4402883fb1059081602d8f988403276445c840913f507ce0f983c9001907ce5c6800d07862e240f98b8b07e208045a1851d001a275c30b83cd00050806006873b0e523f8a0f9d0af207e06745958b99052a2a520dec3cd0019007e21c87c4801b007c3f9800c81e32da468440db8c6e26da00fc01f04d600360068a4d003e0c7c26a806b040a08040f9851d01b603c408e8169032a06f41de8461143642745728a8701e62ba44388aec837b1a7c571873700061b145808b391a1103c606d869f001a293455383bf01e2000c36283c716022b8c59c844117f9036e0068a4d09aa01ac0de800307822b9402682e3154e0efc23287ff078e057c5718aed08ba2c0406d855b20462bf206dc8b301b5117601284d500d6145c28c84410abe243445987db150e20c40ed85231ac50b8e0de8003001a293400f831f09aa01ac10085170a3607cc08e8169032a445c2528b0108c2113c5718cf915e106f60068a4d003e0c7c26a806b0402145c28d81f301e2065455384a502d2118439b40f1801a166408e804f01b71c44543401f801a036c00f8ae3078e000c526827515ad007e282800d01b62a1c52680f1003e1a7c36886c9009e2c0459c844d17f9007e282800d01b62a1c52680f109aa01ac23681bd00060f04572804d003e23bc2af868d1601007e00680db149a03c42828a87037a000c1e08ae5009a11b4553801f09aa01ac21c8463089e2c04578890d020a1f544aa8ad1215e2ba40428372837b11b45538391003e1cdc0af86f881b703c43f981bd09d2036c22e846d0ac6008c26a806b07820b8c02688ef0872118c22788350faa1f7c14e82970f122ac4478883d179e029448748f189aa01ac22785190a3a3e4c5a48b51010a243a477cf0102be22cc3088abc9167037c76444e98a0a1fcc1338a8c88bb1b4406d41bd8fe614140de845d09d22a5222ec4d508ba01aa0dec1bd152a0a745cc483d979e39a45ef47f38a0a291c14b8a588f8b13543f9806a8df3135403585170a322b8c2aa87c50872118c227881316022bc43ef87db167204143c488310cca1be409447c589aa01ac28b851b0a321294280869f0d921bcc6bf8b008e231354388806a8e6f13540358ae30aaa30845788457212e2c045338ada88db1354236806a8c2313540358c211782115c84b8bc914ce2d9a282c4d500d608140f980f9127912be16982d1082511ee2a285ae877f13540358af109562a9a1d4c51b0a322d8489386390c6e22ca171c267168906f613783a881e3003456f8b3f14b9036e1378002801b003407884d5089e01aa006c0db037a2df426a806b0a32145c00680db037a2e1c07884390c6e11845ba855f08ca447c48687db1062199437982e3156906f61df847b037a09dc00141bd837a036c39d82010e5207cc39b856b095e3d94753862b11ee3c7418d44af801a03c421c84d500d611842278465095e06f4282847b040a07cc079861101be21a2308ca83152a2a8c54784188a0b2af45e48bc119fa2e32257c0f109aa01ac2328461223e113c23d8439001a036c0b48ac9156e2afc31b83331a2d11ee0068a8101e210e426a806b08c2113c232911f14c229c4524855f020a18dc7888333225110662af8bda877f126c07841bd81e2036c26a806b08ca3c22078c0f11dde1b6a078c0db09aa0814100851703e614740ca81bd0b3215ac78085ad047a00f407980f1131a260c44a898f05be12ba078c00d01b603c4564851b0a3206f42b581f304020654780823d002610c42d683c7178a2fdc1df816908822ada078c51b0a3206f42b581f30402036c0ca8f01047a)) (q (ReplayFast.packedGroup 6 0x149c16b892e94c3110c2268cc094bb0dbc2194a598e1e01121c4c36306da1c341c4813894ab1a6434a854c949b0dfc13f83511c7a007a14dc49b05350b6616c888a919f19dc4678cc885370b6409f829a890b1214796488b96ca222a361cbbf0166057404845d58b96011214dc5d518ca0a6c66a46b78d6e1b0c0224a4988e612920c0c21d0301291e38289fa947b422c15b4a3b8032057251bcd25051a31ea519c71706d9287e2258cac932f3ae444b41b991ea26440dc899691b701141ac83bf0d39233e4678fed11b511fe1bf8e4908fe286e1a8809d0959285e1a8801e85b31e0c16c892e942b1c14386804493f71af4367804493b30cac48149b783e2080c07c49ad8132035a094d0930251265675985e4929f1a2c369491782f2061400f4487890e0f3a487c3cf0902129247ec09f207923c66938bfa91df1bb425648df8a820932469c59521a922ce1268fc51c7e007a43fc0171e8921c62ad8fb51d8921a639687230da5075601f85fb0efe21a20e5c1d50396007a434c0b311aa02da428d0dd131d213e2408f2c8ff31fe4209483f917222bc32e88ba907b057400f48358fae0fc45ea48338ade1792416c68b01e1209638483dc901300fc05947ffa16e2ccc7c347f38a82151c2a4888921451f1624983ba86e308ac07b418f86e21cc20bec17d031e007a3dec09101651e6e2b685e48f273f1400f478b821a006a02ec05700b91e0e44a8869024221ea3bccd3f1c6a381a3b7ca891a0237c23b6cc791ab234e20d5c1ab09991d1e0f8820301ed1d0637384c88e771c9439a862a8647271c19189ac8e6f237c6ed47299a72364c1498dfe8e4306b47404711947643ba263cfa7014631dc69a82911b1d0e261df82f483f3131c0fc427984f20e2237fc6e7099d06ce37181b28df304140df802707421e0c09446db86f21d941e8411b81ee1fa408d90248db30f4c516415782ae046a360c1ef1f651aee1be8153003d1ae671083c918b51aa611280c9003d16ee11985bb04ce09a463046938696215a346c56315951966031805f003d0b9e08c8653178506de226802d121a1f6c41887d501f6040c31c86590846417c17240518abe00ac31c8103089a39c45338ed90faa1f6c1048d17036e03ec418832705ce19940a486d90e861bfc33e883312aa01443cd4663806601f446946598ac63372326c0190281146601a85188c7718ec3268d0b088e33fa326c43b087a340a31dccc71a19189606a8e5a8c3f1c142f2461186f20c2c18484d50bd7027400f45bf8d22253a2ddcd3f1c0a09bc61f459f87d20f9c2e584cc8b270de486783d7077e322a000c0011eb515fe000910a8a730004390452380023f6a28ec0010b250636000818c8a37000436042f380020bca28cc0011329145e0008b56830300040c0450d800216fa262c0010989141600087bc89d3000486444d5800242d2257c0012171050e00081428957000435c447f80023e32237c001178d11b60008bd688bb0004842445780022a4a214c00111f9109e0008692884b00042bf43fb80023d1a1fcc00114290246000809087e700047f343dd80023ec21ebc00120250546000815087a700042f543d180021e4a1e5c00110490efe000864c8753000450b439980023a521b7c0012019081e0008fde83e700047ee4059800201620dec00110a10676000874683370004787416b80023bea0a6c001107d04ae00086ba81e30004767408980023992035c0011cd5014e0008e92809f0004725404580021d0200fc001040d003618f863b0f66360a003c5490c963e7c18e40038a720f72000c001000606f40274003800207cc1c884d500d6001c00f8a830956109455181bd000605ac0958257150d001e02281bd0006001c0f98257025600c4134819d011200341c884d500d6014c1d4408983e6158c00080f1001a0fcc55d83c515722b2c1f887d70fee12bc5584007800207cc003855b0abe02241e98aa68113135403581db01123d947b18bde811313540358afd0b762c02003c19d000203c40f9800d09aa01ac0a6800307e605ac57483930faa1f6c3b587e11062066c044812b07e22c0400380530cc5066e0f980f1029a00040b583930faa1dac0ce8ae9001a14d40cd414d801a0f140ce8033000203c40f9873b029a438410282fb1d7e2b945748aa7077e0e4c1f887d501f61f8457a86dd15b62b4408680951e89053600683c507320dbc0a68ae487330534566436f833a00347bb80f103e62ba41c982e39cf614d20a6cf7700190116000800d150601145438f770db5014e34f86a8808b000407881f3001a146428e8563008a2a847c9877915320f1454b8acb07e21f5c3fb84af151901160f980310ac613540358001150612ac54d85170a323b9c3ed883108de07748528aa2800f14f429d83dd000e0ec2000c1bd03e6000c00083d1215e40fc0ce804504c2095c0a6844d00a50536006814d05c60a545ef903715f90b8e0068a87206e2a8a0a6c00d07ae40dc56840458002067481f83d1025601145ef8aa3052a0f5a022c00306de014c0f9802f00063fa43ed88310d4e21fc31b804480a700040ce903f215e07cc0068053008a05340af819314ce2d8c5be4045800240fc07881f3005e000c7f487d70ede1554022859f1a12183c31c8b70829b1354035869f1e02113c54d8b2d052a2f3a029c00107a2) (ReplayFast.packedGroup 6 0x1cd45bf84a304fd0e261b683630712176452a83ca8b7f1d5c1b641fb8e4607ea0cdc0cd058203d406682c11dca066c1158379019a2e5404885ff06b60d8414085e30b7e251a2ffc19b04560de45ca8091019a02dc01f82d485d30ba481245bf8e22235c30a8617051636920dcc1b912fd148e00c80d6815f003c057865885b3196412342d5879e0aae28a8a6c8537087c0f04245962a0a6452041a18e0e29620cdc0cd057d04ee583842e819b066c09d81a10bf62174122829b1f76033214dc75708da1c140a642458c520682066c1a10bf604ec7c08f6f019a07f40cd8fcf048a0aac1b2812505aa01ec7a2864f03260a6a16ac34515f60b4443c42ab833604ec0d0885d14de3bfa122c13b03423dbc066819b1f02232a0d0c19b027625bc5188f8711ba08ac0b986031d523bfa0cdc1a1154e06840cd82ab048a05cc19b8a48848b04ec12242ab8342066c09d85e3055642f42588fd702e604347248f2b008200ec51a42ab8bc606840cd813b05aa1d8485f90cf0b7e3aa432482210936397c15582d885ab04ec0b982459f0e28c20d0c1a10bf604940d08629027606847b781fd03de066c42e82450bf604dc23682d506ca0db41fd8e9106061bb2236c5fb06fe0d3e2ec87570bb61c1416bca5500890b561a28f970f650a6e396834f063106860cd813b106e3e1c393872f034205cc30185ff17ce0a6c16a90b10e32126c251813b106e3e1c0d08239146a077c79b82d711150b561b282eb0fc50a6e09d87ff106d066e09d829b033612c40b982b71c92017c16a8765210e11b429142d5853604ec16a8a3088db1c1443f419b8536128c14d813b05aa20dc7b7885d00be09342a082390b2a15241bf846d146a066c09d829b05aa20dc42e8f6f00be27da236c29b02760b5441b8f6f019a07f40f78163067a065216ac37f0192237411282d51f550a6e09d829b07a6187c3b0846d108228d451885fb10ba3dbc43f805f0e0a27da43fc37f056e392402f8a94908308e411b85410342003c12682b68cc7017c126446d82760a6c1e9846d0bf6421c42e8f6f00be02d41b089f68c3f04ec14d8173056e39240f7805f157211b4291c9f7210d11b609d829b14620f4e1bf80c911ba08ac74782d5857211b400781c911e10a6e09d829b106e21747b7805f049a15042a382d50eba1a2c30f8f4283371c140cd42d591ee0d0c09d829b106e21747b7805f049a150416a823915f50b5614d8837027621747b7805f049a0d0c2a08ebd0f650a6e09d837f01923e1c46e82b90e6a1c9c0d08173001e018c5f3829b06c60f4c0e488c4853709fc0d288f084ff3bac121c33b0da504ee4208aa1048612c40b9813b210e01f4433827f06c2198c467427f9082090c03e8aa1096205cc7fe813b210e09fc1b5875b17b909fe03e84b106ba233a121c841154204ec14d8243157600060b9887f06fe03241158079057618444c487230eb60004257836a800309141bf834b04fe0d4471f80008537210414d8aa104420d6c29188670276233455e82d490ff005443f48cd9542210414d822106b63b54291c37f012a072425b852300b2151c2e480c9156e0aea14dc84110ce2334550813b14160a6c50588cd02760b545504a0b919a3da455048cd9082025457348419542282c258822702e6210486b83351fae054c09b8ea707f62332420caa10276282c2588173210e21047478a30919f12744674841812a2a8c0b190f51542282c2588173044e0dfc55f835b039212dc2a3854b092a1a7402284d510421b044204abf954602d2121c761219e16fc754824306960884381836a941704ec5508a0b1d1e2aec55ec7611e8628c214dc7611e860a6a16ac173210e0b541a081ac94172a8487a8a0b157a090e3b08ea9066e090c1eb4abd95462a8409d8abb82e62aea308c38b0c212ade05688b294172a8409d8a0b156e0ac455dd08714612ae63ad8baa956f2adc5058095175e2a8254bca97079d282e55b8a0b012a2a841bf80c904560aec810801f02e62bfc516849302b92ade550813b055e421c5188aa39d622a82375c3690a16141c22786ea954325bc09d8628952f124c62a4a698eaa0f5a46fc2370472003c46f4a498c0629a209dc37f0b8a286c551870d0e0a1c5c3898aa106ba0d8477984ad099e004400a8019152e44445d289f3034215bc022908b152a234c86790bd0d360e3c09d843714912a86551870d0e0a286c55b8ab90bb608e42e2837f0bf6011452a868b067a2a8255cc37f174a20dc2a081a10192089435482bb0d7618ba55bcaa30e1a1c144b785db047217141bf85fb008a2954345834515412ad657f8b7695630dfc02282bb14aa16541264aa39546178c553c5fb1f752a8e50d836506da09fc2f18a6f1536431a448c2d111212a86528814d0f652a6e1bf80c9043e3c9c00f8659049a38fc0568a9095330ab418e468b8bf60dfc3ae868b00892a5e1bf85fb0bb62a4c7ec4a9582d60932549c04502d629541264a8f86160112546c4490c752a1e31d844d1c451bb637687e295071704374c6e90a9921fe007887e95033bfc79346979eaa1a5a4ecc54b050d26e620489b8933f267c4ec89ca94fb3fcc7964a61842a21b250fccd10c760a5c5308a1f195d29ce1f9847294e33e1c393898894d305cc2ff8a65a162348a466c75b06d522f645e84071199149e229842085af))))) (q (q (q (ReplayFast.packedGroup 6 0x2440b140af85a221b406680af218a216c5e940af85a221b41bc8173019a188c2b280af17a63dbc42e80d111a63f1c286846d0bc902be168886d015e03340b9862300023a9c0f78f6f11c616b4446888b06662c2a168c173019a21b42b28379084e0c3450d838b07f2026416884ac884f0c340b985c510da0de406686210c46159440581ed03de39642c6854d077e109c23fca550631109e436830d019a05cc2b285c505a22292186c17310da03342b28fbd05a30d7461442cf94aa3ea2095c5650bc902be0b980cd0c42188c2b2800117a61dfc404816302560b3c36180af05a2089c862880b08fe03447e3884114790b461e0893d0f56188c095837f0c42159446289d31ede217440581f703fa034437f8fc711a611b415e806b0a1a164c378412b8b16163409542cf800205cc06685650c4618845e982d1059e1dfc0b1830d1ede21740fb81ad01a23f1c23682bd06c90c360008173019a1594311862117a60b4416785a7079a1dfc0b185c5095a15341868695067a43d40d686151562003c72942d1927a22aa167c0cd00022f4c1bf83c10b4616b40b986210efe058c404893d0c4615944628f6f03fa0b3c286854d0cbe109a167c001019a16b416882cf0b3219fc51c8890918b171487a854d1eaa197c252412b82561172455cfe50169164e2bf8427884e12922bfc3790afe0f74239412ba1ea2172057c3790b26202c754812b015e3f1a361c5c313d105ce0b98001146118560d6819520b60aea1e9c1fd1ca20aea0b9c17307a621b22d3c5fb06fe1dfc0b186d10c2a06b43618f6e85a7027450342d180020b4445541ad879a1b020b9c5a71116000406683cd17c605cc54480e505a622da0b9c1ad21ee05ca452c2871fb216347fb41ad8002033441b85ad068a169c44580cd079a2f8c13881ac9117051406641738002033416085ad02e5169e066888b0da2169a42dcf6f10ba03447e345a790b6222c0668001114a1d847538a310b2707bc3b085a70b4217ec7b78e590b26394c0078fc6914b222c06680010b5a20da42dc88b019a1b4442d488b90da05cc00090f7146105ce000817305821f4c436c001218d0b3e1688001059e21b242dc001058222143b2895e82570dfc09590f5056d18561bf8615056d21061ad80b48cbf0f74539462f8442202a0f8c1f103fe0652000c0cd079a03d40008f4117a516fe2f28aff0a96170432f43d38962436a1c4c26704b6346a0aec6210aca2bfc1c44001819a00045e985bf019221040ae835d0c5e27d485f885b055e43841e9485b86fe3e1c87a812a8b7f03241bf821f0156072405685bf003e408471f833a90832f4c00080cd06da1b44317c1730efe03241bf817306820aec7c3830b09a90f2e1e88ea286a301d442d42bd95060c341838358848b096c66c415d80020d1400086d10199000606682bd188e3e2c56089890e4e08ac1bc815d019229c415d877f050e16341a8801f0c5e0004758415d819a0f3406682bd1f16311c74f8c4b1d7e2b043c8815d04e2091215ec2bd01920dfc06683cb043e02ac0e480ad0b7e3c9c4b743cb819a0f2c2b282bd10823e1c7c0860090830af41e590b7019a15942f083cb21ea0af485b80cd0aca03242fd8623145a2ac21e5c96f07960af22dfc58d0cb222ca1e5c5bf1d050af615e807d058b3e84097c0c7018a1b047dc812f16d90af642088e5057e03341e580ab015a16b42d1895116460af433f86831f5e25241628998857b03342cc8a39057a252a1e5c2bf019a2bfc1e586210aca400c1c4c87906c60dec1c4487995562ec21e5c8e510f2033475f83cd079521e615f81c10b7e18aa420c1d915691ffe3a58743145d1fce2af85631626357a3f1c56707ba19d2377c1790c391ba618683648d8743d404a8d0f0955185687a84aa8b9b1e4438843cb848a05740b4888a86df09f41b7430d86f6011402986e885332a0c32788da851b285c237428b8b9a185213fc6ef14fd09763ab862682bb05746cd828b1a89057614c8a2a819b057406688828337074c361415d82ba18a4186415d833601e403a807d019a3f3c13f828d0e1a1c5c3898705061a176c2ec8493093618b41d18e611a46057454883cb04562c7c12e43cb833603343168e610bee1cd4598833b035e0c7438d82ed114a287a0aec73d0786201407780ed1d56283c00f84cf13620f2c1b090bf15fe05721e5c33b060a1da2186c0cd21e50a3613f85e30eba0f2a13fc17304fe066c386828d06ba01d44c4870506f20114469908b00fa08ac55c830d06c23f3c03c825d0c3b024405b428d819a18b415f427f84fe0a3462385e2851b09fc0cd8fcf00f201f406682bf03f60a34548836d06ca087c1d480c5204a4004327861c851b03340cd8fcf14de2c8c528427f82e61f8c7dd85e284bb09fc636826904ba0a3468847e3833601f41a247b3a0022c7c376c0151475066e066819b1105187e0e480910a2e003c05946178a720eea30ac35305050a5e1f9843284ff28dc14582971919066e0cd862901ea066c13f81c9136e2e5436c80cd1eca1fcc1258a6c8c07126c7f08a968bff193c1b243cb879618b213fc19b0c5203d40cd827f0bfe176c2ec8a2d15fe066c1158fa51f7603e48519025007e2a5a2ffc19b04fe1d947dd83cb99222e0a13fc0cd2006066c1b683630eae176c2ec8bb10fe618b40d790a31646) (q (ReplayFast.packedGroup 6 0x18b205cc163011602e41e78eb1055502e6208816301160f3c1d2804b0ba6000484680f5172a028c59785150b2e02e484c8f810bf60324848820d06d21f9c13d834b0076430414f83190f4a1e9c18f88030f9a0e040b989bf1efe0b42208c4110eca2e12209c22d17f635ec30b4411868644240b1808b0e3d0f165078bfa872700bc632429b899e134422784328297052c43b42058bf639820e0cdb11b6a36ec6d38db9082234b20b1c20501da21e40b181c1040a03b443c8163011618b4395817c83831cf40be41638792081403a8879011607ec07680ef006601a4025829b0e4e1cf42fd85f90382398400f89bf078a056c83f8163095e0db44c4830506b20daa0b1c879003e056c0a3808b0096000430480d90de61c4c38b8865205e129421c84fb13120c7c32f863102c60d441c98dc306de37121c9c3930fb61f5c41887f70826199477c44fb868a245474643c5853617dc393808b170a13ea14dc20500ea022c0768033009600047dd862d0e561d5c53783c5053513ee000829ba2123bfc1a18e8c840b2d1c1e4807900ea012c2df8a910fd217ec73085f50e5e1cd4000860901b217fc2f2856d040a2cbc18e837112ae40946a184c70dba03f4327810d02320dac7b68863036a0a6c27d8501091e41fc88d86d4840b16fc3938b850b7e17dc04582048bff022c2ff834114a117fe548804b165e0c741b8902505da197a2dfc04b011642345488fbb0c5a1d5c5a3807900ea29bc30a8205165e3e7c06483c5895e0db214ccc9d1b8e37cc6758da9103e37b2102ceff068629420aec19314a1022e2d6804b0c4615940ae820506f2262404583351012179424a889100d5022e025860702ba081440789bf0c46262411583790c421594000860901b20f3407c8eb1018e400c7cc8299036a07644048a6f0fc60d04035869b060e3ab41dd83c70002022c1a88843004a095469f8d2b1db233321a8cd6d1ad60a4c6b0408b8116300a14cc04b0c0e08140ae83cd1d62400c5d88623131218842b28a6f06d60af42df420582ba181c02586210c461594102807d17622e544db8f3f0d52400c36d80ad14de1254812829906c908160ae86070096159436d80ab015a087c0e4880914de30a454d8b2306a2006c10285ff07891e464218c2e878b000488483430789081630386db0156057402585650bca29bc0e48a9b0b8630a400082048db70db40aec6070096188431180010e261c5c382815d06f208ac1b086db15fe210455c8fa1204a00fc01d849d08db3cbc4ba415d80961c1430386210c4605740ec846d00fa2e544db8e9107a2210419e446d80961764303815d1ea23aac2368f8110f200041a28205172a26dc36c8f99122a0f166168d2d04aa359a102c345078a081448a87459b1236dc6b38db5011e36ca0aec60708da0574025446d8096415c801835f08da3c9c5168fc68dbb000464b8d2f0522362a36acce919ce0a4c66f404b809618a2342c0011f3a344a2ebcfc12151107e20f8cba8b7b01348714587847208dc2a091228abb15042a48672883f320c1b78cb6809716b402543f78042356a154cfb51da5012e1e0804a85270fc420987ed0db9012e000804b1bb620141e380010096181c75f8d3d1be2182406c8dcf0fea1f5c3fb841307e2379c14982a91c9a3e02154c0010096181c75f8d3d0b46081446b90fb163630f411283f6852700040258df101b218243038ebf1a7a1fd43eb87f708260fc46f38f271aee43ec12a82a88097012c2d1860705263e0459144159c522bd21fbc26b068a19fa1fac0011a510b8e3548b1a8527012c1e68607012a343c3e985a30c561d5c1b680b991aa2c8a045cc3318622334617404b878e15743038ebf05260b8c05c860901b2000468f86f11a262b4c2db855b004a21c4762804b0faa1f5c3ec8ec90fee20bc20a85d70e8a08541e0876b0a1e000439b858707ee0fd4742879f02961a1436a8e67104e022c4018373083e11f22aec2e30553181c75f83cd10c10a4e17188c500020b8c14982a885c70b8c05c8607079a16f41e08f2721f63afc000860901b234bc69888a51a650dbe29a83f10ff10b8e05c82e307823c9c87d80010c12036412a8d691ad622946b642e381720f341e08f2721f6000430480d906de30bc6198c3100620b8c769436f982e306460d8031106a3b4a05cc6071d7e1c443038ebf000234d43038ebf1e4e41243c885b106de000405c436f812a028c000803301de03b41e280751a6a371c6b78dd300361fd42ae858706960dbc3ea879f1b5219046f548d784562c6a2decebf0002300a047c5bd011d233e2ad84470dfa38e2047c08f07e22b0c29a48cd87e23ed43fa48c58526000412a8d608de3000437843bf86fa153452a83bf173522ae4bd847712d122961f888709143248c48148918a96216a446c00115162d6c14e8ad4911725a4470897a90db32ac43682951a4121b6639829319111bc63788dce90c300046a9485b8b161a7230ad0590c2921062ec85db1d6a0b5a404c7051f951bc60008cca8dd7077c51946c38b7a2a9233fc0011699197e3ab85db035d18560008b25200a2a2a2d3cd8b192e0a546e745938aaa15446e74427800221821fcc001203d0c360008eda85a323fc4e29029137905ce00090610dd63cb479788a082c725fc475900b12f502be2ae8c0c800300040578a30819b) (ReplayFast.packedGroup 6 0x1de2394c0010e511cde000873687ef11141fb47f98886427a1fdc21d07f51fb60008ce08fc7000442f47d9800223820c7c621031d1f4e0178ed8800f194c00344dd866221d226dc0011e510bb626e84da84a7094c17647498e921ffa3d3c34b0a8a150c6118286811708fc04546198e92186226ac37909a91e963a48f708d2f10e4497465f88a6418a209c4030a2908366668cdf0522319a102c04b0e56232c1e483cd1c2e3f3c025872b041a3eec2fc85fb040a2f6460083c30002131c34b8e43052243e2106c7d3093e012c39583cd0fa61d7431685f9180217ec44285f717b208142fa869f1c2e3f3c3d2865f216218c420983c3098e1b7438b8697041a00c468e47a580961cac1e687d30eba18b42fc8c010bf6221424d87a7063e07ec1b687a512f51f4e1a287a68f9b228c4dc89c08f4f0f3470b8fcf0f4e1ecc7dd47a7879a385c7e787a70f67081452847a79c2e0f34316875714de1d740258fcf0e560f0c3d3903d122a00046da8db71b660fc44b947a7877218941258a508f4b22ac2698f9513bd042e88e810b03e51a5e6988d130d2e34ca361c8850e89020e6968c951b6236cc6db8d891b6a020c361472b8022395a38fcd2f1b9e1be614e8c968dd700046668cf3053a319a36dc033176e01fa36cc9e1139e102445746d5805e2e841ca46a9992a36dc6d88db31b7e1fac6da469d9a6234cc6898d350d2f023c68f468b935e267419489c88d0f1d94744418d8132063232dc6d11fa10c8674383208c2f38fc18c40bf86e602fa303c24312d1180e21f8a8d1c3d099e62182671a8117fe00a824a8b7f0cbc196891a89f722841968333139513861348e1089a3194c512885688b3134422c86fe88b7116c4cf4115822a007a26ec2a504be096452b44db854a2cf412d8a5a864323fc19088f884a70a94129825915a90bb617682a488ef1d74369441f953e38b2209ce051a7e095c6bc416d93fa24dc0b689e085570aac61c8d7304aa34e2208ce23150e387431d43c58a3e12cc27084e312750ede1338d5687673c9402243a98fce06ba1d2c5ad0c510e2634b804487070df43ab88410c550e061be80f7095e18721b7c3391a5a290c60242e3847e0a941128bb105c50d462fd85908673196c56c826704ca3052176cb3d04a22b72174c65904950b462d4854c85570e2460f825118150a7e1d98a6c85370f7482542838a2a0f3a121c32f12fd0906371804483cb2bfc14d41d58d021d34501838282d743941b64147a04e360413f4143847e0924045c2a502d5014e2a3854b0d3a014a025c04b011615c45d440f3887e1be205cc37d1c7e006c00f81150639022e05c80f304561d744c483790116012c0a18a470bf2079405c80f304563aa402581430bb21c142ed868b01161d744c48379148e16441ae828306c20ce4304849303aa03b443c8aff028d075606c80f71a860f0c263800106a2075468f8d31052634ca0a1c14301e6203c05c80f30456022c0258fbb03cb03e407a80c70c05050e0f2804b14de02e4079822b1d522a043f3880f0672022c7dd81fb111215b42b7849b027e17d40258a6f1f3e1f9c000849f09260f0c28587b31e5e050c7c984b30419050e514814283cb02e424f849b009603cc04580b90fce3eec2fa81fb04563aa41ad8a6f15023ef47cf880f0002182403a807909260f0c7e281e502863e4c26d820d9ae637b46c98de3011e375a0f2c00101b2077c26380f71a860d444ae82411285050e26681e51a863682079c143009603cc3f380b90eba022c00081fb10f218b4444820d093e1a1c37585f9093615b42b7831f1e5e26fc26789e113be058a0a1c0f5011602e40a1804b01e61f9c0c9820d8eba4234444856d0da5050e0a180f483ab095c0ea8291083e32ca0eacd9f06de36720b1c9e108ee26ea0a3c0591079050e02580f314de022c05c875d1ebe3e7c3f3908d152222242b686d300f20db41b2833b043e0ea4174831c81e703cc25180b881e7050c079804b01721d7404589b717622e5431686d90bf2180a0a1c0f300961c5c38980b90eba022c0008069006603bc076908d10f218b424d83c90da61cf40a1831f003e3cbc0a3890b1cc626ea079cb4701ea012c2ed80b90e0a1764345875d02c6087c079837d0d220f5c73087e9152203dc18e8f59018a043410341638096176c05c87050bb21a2c3ae80f30d220f5c730836315222e7418e40f3809602e4389808b0eba423412140b98116058c05c804b01e629bc07a8ac5044a012c10683cf179a031c7c740f3817208940b1808b00961d5c38280f306f20d847d280f5172a187401f81d481e7012c38287570172058c04580f306fa03d41068ac503a9083624e8fe081e7012c05c816301e60cf4106427b933627c44f084dd126d08365ca90471a8d03ce079833d02c6022c1e780a30eae012c38287170bb6176405c820d20c217e41db903920d609f47868bef0a9a192c022420d83aa3edc0f841d5879e08940ea800f078a14e2079c08b0eae012c38280b9044a058c75b80f31c4e031c0eac3cf0a3a2f320b9c00d0e3d02e62088163011605cc0b1841106fa02e4025902f0e2e29bc0458491079e104c0ef8a2d0776203c1b640b98822058c04580b902e7012c2b7837d01ea42345d88b9503aa00fc36c8173063a2cbc3b2822b035e007c176902482e7012c62c8b231afa))) (q (q (ReplayFast.packedGroup 6 0x81424f88d885bb01740038e4d15f50b0e1e188e280f301741e182dd07de081403c90090a421cac48a8db1192a36f46d9802b0aaa0e5c3ea876b00aa359c78582c320022bea16ec205106e081416e849f07b50b7602e891505ba3f3c47242dd80ba1cac003903d0587245474042bf9b6234b46d98d67118a1fd2120c37900b6234c7cf8e610bba03de3ad824080f30f0c80482c280bb01741bc800700f203dc16e83708237171c2ea40f780f2127c139407980ba01e4003837101ee3e0c2a18d4281ef001c1bc8a910fd208ac2bd8371018a0afa03cc079040a28c203cc05d00f203dc085c0cb06e103de1e4805d000e209c07b82730f56124424c805115d62d0207bc827021501e61e4834100ba0de400380f70f561d9c117849109322bac4a6833f00f20dc40628a9107ce130425d830702350cfe02e87ab129a001c102882700a2218c19f40f780ba001c07b8371018a10747c1854307d1107607b805d06e2031400382bf9c9a40f46c640f7840a0f6a02ec05d0786081407b9009057d03de02e8345093e081407b42dd883a350a02ec345093e0f24003834506760df420e827300f201d424d82dd0d920df420e831f00b910762e385cb13f50b767f58d43095d01761be8d43095e11b4269850302c612ec4314051897610c2023c877005e00ac6334007879a0004003805d008e37bc028808584da34d478582611add011e02e8007063e0f0c023838f040a0b747c58ba7123d011e20090e707fd001e02e80071b6e011c028cf6906e20314433876f2002131a023c3c91b8e32740158def0aaa0e5c3ea87e10ed6377c04283c31ba616044138051006e3f3c7c18f0b00fe37c42a28d6f008e16d480e8e85083a129c23a84371bd50146395805d06f2131c58c838d1ff2016c491400787920f0c287805d040a0b745488c531ed21af435485350d2e127c24c84910f560d0442f84d3129a2bac4318d81000e0144217860f03d6275c5c88ef88d7b0b7402e8371018a3da47e786bd093e12643d590230e2e400424c849f17222daa35ec2dd0d2f08141e18c53097b25cc4be840712f50b761e483c30a1e0174102882705ba14d4139849f093212443d5894f10be134c4d088631b0212f4218805103d631f43078b910d2e33d229acdcd194637946ec87eb1c05148624f894687b7261c4c28996867f22544c1840b131d042e1bc911d0442042a16ec05d040a2c24139c205128d05be13982651aa10176000805c81ef307416e897c80bb0f3402e8915063e08141e1849b093e0c841be816f11b237bc13080f704da35bc01a8521027e34d402d9019019212ba07bc3c9040a017448a849f063e0f0c190816f11b237bc24d80f704da40dc69a416f88020ffc80481fd15dd03de48a831f1a460ffc46c8dc71be633ac041c44d12e90176041820500d20f241e186a9068a126c249849f0d9205bc19f80371f06151407b8069104e01fc219805d10c607ca0b7c20500d2047429087a118a6043c0f988f9183a247c0b787530ea227e219fc76f128e03de62981f31c7622aa041c3c907b62574041831f0e26348c4348a690641020e4ae880f07b614d41e18a910e8e3f3c03a849b0f4204fc00c810d043e0d7c07b80c90d7a0cfc04146bd843e1af419d831d1caa285229ac80f0fd225747ac8fcf078614d404187170ffe0d8a29ac80f0786314c1ed849f0926126c4ae820500d21b2429a81f2901f0f6c4ae87130d3e126c29086f3106a127c102880e906b371c6f98d7f19d5203e42885358e2e3cba211c45d1c9e06f21edcfcf040a0d1448a8db11a5a32546da8875010a1fd43ef87db0efa20c44ae86f307b603640548afb036a446438b83631b823d4c1a584231b4d0f6e1a289151a5a36c46db8dbd0fea1f5c3fb87d50fc21dac64a8db5010a2cf41028827078636cc04183f10a6a0f6c6b384a71e363aec1ff880f0a3e12643ac840f0a0a224441a480f868a24546db880f1b79257610285e292af29a419d495187ae2a52270c4e11a8120163b086911009253e24c852092972b0473743298652239a4a4c37d0d2214324a3c97d112610344bd48d591aa43ea014c0310051250e3aa894e927734b406d8dc085af0df416b4925a1964022260cc0109820112491c8d31d760112482c44d134923e66e38df3088237aa43ac03110e923c634c8f9e91c736fc64a8db11b6e36f4354802b0c1e238c15448e587860f241e68dbf192a36c46de86a91b663a040158ed30b0200dc3ea807f0ed6011c1d888e3852a0fbc7268d8891b72414492405196b232946e78ddb1c0e33cc0288dae91b3247c1968c1c91af36fc6db860f1b7923568048e4c872700ac1c94029805200b463448d199d6112c6f948cd9c06232e7198d3c918b39ec02a447b8a9211ea452c1f71c9122866e08ce3089a36c2448cdb119c6110c6dc41f3962e07ca444c615142921e6275840490ef325c0138ce490eb00ac638480f9ffe203c2ce88d913ad21c66e38da91be61f4c675485f93ca16744f1483d8a8241b215cd03500b640cc06482b881e736e464a8db51b7603cc67148358b3a23442058a08905f37646ba8def1b2a023c6f2482780263c0a407c8b70b3a22e2404c5150b2e28fa0f9c9bb13c22774556890a8217042c0e381f2900b0cdc63547ff9b7634b464a8db11b7a338c2ab834b1b4e040c84047799992) (ReplayFast.packedGroup 6 0x107c2d68273071e24542d6827301721d8c28f86090b46076c25d849905da0b1c00085d6858f18841ee8f310a69076e13980b909320f04248867b071e159402580b5177e1e1c27e8fe5086241ac2f281db0b8a2f1442e82c70e8919ee310804b016a13f43f390828baf36c46db8dc1192a157c2eb40b98b5a02e429fc67b122902e6139867b0d0a1aa43b18e83097616640258491017222e4451886f110a14fc45846a99d7e0ce2262c48309891a5e792862a8d0b1264139467b871e09ce139867b1f2e05ca33dc2730c51066e381851a816702d40598015033509ce2d682728ccf00041c245df8a1a04aa1b7c5df1dcd09ce1b7827312290efe61a8d3504de37ba139c3830eca0dbc8468c6b04e50e166798cdf052a319a1c1c5a904720ce21b7c41f0cce0dbc25d85a30706217431185650c42166402583c10cf61b0c2e183bf070919ee33385a307060dbc1e086231d4e07bc72d80010e8a2bec2e183e900223b1a1b7c6671eca0dba1c1c6670aca18842cc804b0cf612ec614908b07060d741c2467b8b8a15940259057016a0d7c2f246678cce18a21c2c8a311720e1444e46678cce051439043858d560e12333cebf06dd19867b28bfe826307bc09881e08cb72e9c475463b88ca142a301c53920fd177e73a90ec8bab19ac338854c8b8f0244058457b8fe20c822adc92111da0ccc4e4453787e610ba29ac3dd1f5914862df890084cb09941388c0880732f9401c8c368817244c437840b1211146649980a7115d13ae04582e88917122c52e44d1880a034c7cc44cf9a6a131e61a84c184d636da19cd0f106de0ce452f44bb92c6323c6db44af87a2153222bc58d1f85107603888b4883734e41358c388827295418b441180121b521f3cb9b1ded0e0661e8c03053a2f921b8c02500e50cb62b385ae865329f428a4305987a09ac69e42b98cce14dc33041f388263cb20d4c4eb21d505b632c8f9882d71afc35980f107ba19ea088c0c9166903be08882f6817327944dd88af121627743a6878e816f05b4488409392a6221a03ac9bb0fb22782034c1d7039a007a003c3cd000d01563428d76800f00041e4832900aa01d47c5800701de3b941bc809300d22014019849b09261b240258379016e0d840ef85e31e5e263c17788cc812703b4077841080eb01d400380691dca294203ac05506761a441be8329000e03b4077807500d200cc25780b901260254048830502d502de05b86ed0c3902ae3078cf280f3074c0e4801e80d30154003803300b601fc07780690ec23aa40d4406980020154003803300b601fc24f80ed01de012c81a80690792126c24983c301560ae48198eff201201e42a48a5d064222440f942b98156001c019805b00fe03b40779035095e115c00d8093012a0244187816a8157001c019805b00fe03b407790350d9e02ac0d4c2b921ea0532055c4af0612024400f801b03520d8a02ac3c906520cb403a805504e602aa19fc5411e9109ce139897e81570d044c48727000e3b940558a510066424481940ab9d3e0de407680ef009600cc055835b0bc60cfc3d8867e80ab00040038ee5065a0d0448a8b3d065203b4077803306e214641b680b7012a015433f4371800e3b9448a8329065a0d046db8dbd167a03b40778075009600cc03480ab06e2183c6df85e306be0cfc5284359893214243d5432d80020f9c0038ee506fa00cc194807501de03b419689891d3e1c8c257836b070202dc507809506b20c3c528432d86fa001c07680ef006612bc28c891500960db419680558de6338c6d88dbd00961c4c6e080551afd0f9e00083e68823076428c43e7865201d4003803301da0df42578aff068a0ca403a8007006603b41be84af01de012c77280a300364194049809501220c2420883c307cd10462f187050e2e1eac267897f12f625e420d892a80f303b4077837f073201e208ac02f1e9d0446088811487cf1a7441788cb04ae1a121f2c04b0bc50dc64d389c32202244a196c32d000e00cc034861d02b60dc448a88d686e327fc4e18913029627b219fc8b3095e151c14382b8865b0df447b8b3c86531b6c00342dd906e396444242bf882218ec225860284e70ccc19442418ada143438085de840b046c1f2410b99ca10ec676408589a22e0203cc2b911b90176475832d12d101562ce897c806f0d2c6c6400787920004139805d000e327401b8f6906e2042c06290fb1b1e40f414a8df0806f017402a8db7040a01e401b8ec7010a37ba102c05d00aa36dc7e782be80ab1cac02e8dc7193a00ac00382051be2156c1cb87d50ed60f0c6e982411f063c2c2a18d6f00aa0fbc1f4424180ba1dbc102c05d040a09cc1e683c31f9e001c2e1872b07d20fac804824116310b0e3aa86d284e7000443383cd00ba34d4139886700ba36dc32d805d1b6e0d1419d8dc700ba32743648df31a6a0bec34f802b09361fd43ea80fb16320c0c6d483270c7233ac68e894d1bd90afe1e68d3504e709b46f740798ede01761e483cd00ba01e415f810b071e09ca15fc07900ba0e3c003820507b6393448f8f8b06e22e9c062903d061901e6000807901b2017416e82bf1f9e3e0c1618575122a348c1e1907a857f01e416e805d057e2a441e1900920f62bbc19042bf80f20b7402e83c307de402483d8e61057d0b7603c80d900ba0b747e7833f05850b7616e833f922a)) (q (ReplayFast.packedGroup 6 0x1c9c39785cb079e00040c38f97068a1c5c1b087ab1ea608bc24783b507aa0efa117c34507160f3c2c781f583ea29b20dcc053129606e40c88495030e3e5c1e7870d0e0a29b428a80671012234c50d84228373061c02983450e1a1c5c382837906c21eac0dc804483eb393c5258808830f178c029c0530e2615b43f3867480cb30bc06f8c9680a71fc47cb80530bf6188416a405380a61d5c38285db0bb20b5c19e862d06f20e2450a885b0c960d741a0838b12020d840aa849d031609fa030c187000d014e3f881f50c42188c2d1856500a60db41b2833d034a30a415e405380c207d42d18191045e062c24a849d078218843118f9702be0de419a8053036a0d6c179908b147a220c1a6806510e1014e311805306d508be31086230aca08bc19a830b0dd108be3108623049a2fe422b8015064a12b20fac061079e12540bf8f9714da165c166851506520cd41b68ec309d10196432859b0f22205c6c282451e5e11341f985d1011d014e029812a80c30184311834506820de4032869b0bbd01960308065068a0d04311812b110e3e5c09585651852170c0fa835b10ba1f9c31085a307820ffc11784990f561e1c21788c304ff09144ba422f98521f9c7cb822f03ba071c22c8a7b055508be0da8f97110621c434e834d012609547b5896483eb0dac13f87330f56136415540658c42188c095823f054a1714286830b08ad01861e78345068207d4110835b1f7617e42fd851500c241fc2438b0d0fce0bdc29188a880c3019403087e7115107d61a283cf03ea3fac7f8848f119507d61a2876506f20d041e7822f0f5607d4252869b0902143415f80b50966179464882b483eb0d141bc8341079e123c1c5836b211a3eec2fc907f1e5a07d429c422f868a0de41e786030a1614241178a291199180e1a28379079e123c24c8507071628a43018fba91b3236470048cd8a72233222ec69908b906e61a0831f0ba61a6c0dc490186fe21fc51e8a1b02a113861318d70899f2f941318c80864b0d04126800f002e0344526867a856b14646504267864a24020c7c2b5031d0996267826504cd09b6251800682df09b40b784e084db37bc69a826d1b6d23e643183d489cb139445d48f58d8e3d2a476c4670b712396251867691c70f3405c48dd89360d1226cc4d9126a24da46bc3430171135e73982cf09490f1626b88b4816f0f1405b89c0919741fc7dd46db8db6203e465880e919b1e34248907e917b37d42208e00911b0ab44d64841879e145405c420d8002083238fc0010e3d137e1be88408647235c19144d989b2137a07bc37901ed185630a888c9133172444c44598dce1162171d05505c521063ab88408aff1d942bf42a180020a821eac3d5119a22f246ccdcb19de1f4c6d548d7866224c2468c3cf059a29b2466c40d1409232e07280e117d91236084848c915738bc70740db81b634d20dcc947037122661588b348d2b152434a8b9a912f01ec03b801a90933c7423d8848903309dc6fe4535800e05ca23cc1731e3a0ce2107cc491882110462241b992fe25ec3a5820f1622206429a88030372264447a902908f201c47ab44df89be27f2443c37d060e1432442c3ed1bd521ee1e38a6c90ef0abc7cc485f89363f8241ac26319ad20be4688dec81a7100c28a80d2811f36646bc8ddd011e37a2413cc25190e037c6c7480f9872037c65044459bea33bc2228e00900b004c5e185491c81155e2ab89cd1a9e154c6a547ff8422084c45147f18326001a3f4c07d000d1f663ac902c8f63128436147a19a7e35e412a8c3e81b737cc6e380db1bd5137645188b909ba22c23b3c0e501c22fa212dc25b04a230223b0c00f1d8d16ee2dd8d5d1fea3042122c863048a2fda107c8990a6a21ec1078896856b3cac15a420f841e14a23a8c27504d2302a36dcded1972037462846d586fa0cea369cdc91ba210f46e546c3893e0d1235ecf13087e3c82359c025005e2fc2345c3031345034e20083ff01a631621a6cbf5185e30ac3e98c3e83eb07d41a6831c8d0b2c141df467b9e563922330cd391bfa09bc61c409b813640f2067c0cf20e5193620280cf15c1186e76f833c8c3305dc00f45eb921a157c80345d7802219322e5c3d11d99155e4e685610aae38922dfc0171c8114fe2ce861a8a6b167430c4521801e41a216ec5cb1d5507c62df89c7066614820d9c1cf0f790556124808b0dca08fc1528249048e0b640458015002e06ca05cc0b9094602e4342815506c219ec2ed85d90a6a26a433d853f03e202e43428e91029e055433d85db0bb214d429f835f05e21c4c0da90a30bad055629f867b02aa07c68288bfe82ab19ec05c8685043a055478681e10a7e19820aac68503ba19ec2f586b301721a140f8821d1e1a1b040aa8f3d009612743f389b314ba0b74431868a8d6702e40f88685043a3c3436081550cf617ac0da853f02be012c16e87e71b7a36c4671849d0aaa1fe452e8db88d0b17ac35e86b301721a142ed85d90a6a26a235fc01509591a1629f85eb0d7a1a1405c46bd8a7e107a359c0b90d0e0db2354c8b5014e24da273c3c509ce27f2342d02b1f4626a233dc53f0c5117ae34380b8845308a479e45d799c636c46e087d31b4d14fe0a283388a6b29547d142ed813217aa146cb3505190b1e0488f8884e7043421240b984e6127c05c41db8d4e154c1fb40b98a7e) (ReplayFast.packedGroup 6 0x1e4458d42038406179a208cfb70821060e7db818287331ce427a41b39f6e06ca113c1ed044d0e4e7db8398829f053c30c42bd87220e4a10cc2bd0a3e0862245c05f11190ece02585c086ab08fc1528757076505ae2b3816a8653131414b428d91123632066cfb70199089e0fe848a842b0854292415182a2089c3144251852a3582113c3c7093a012c25081510eca3974343814506aa18ac2fa858f218a3bdc00083290962089c1bc86770db2429c0bf818b04a21e84146844d102e21821aac15121ed0ca60a8804b028a0d741b087650c563a0c194415182a21a1c3b286d50c5905463108f97214e1d94862822706f229b41a883550e0a0d840aa86cf02a10d563b290c514da089c1bc86d304920b641aa81428da7431453683510d0e012c36d86d28b832e942ef85e30f4a170482b87e91d623d9403e8565145a29b42a086e5055e093453483450a691e963f4900301e917062f185c106be3ef22e0c5e30b820d7c82b45c1843e3b5222bc5651086115c737894b0c021704534894b10b60de43d284a30641216e73785c10aca1804255894a88af1bcc3ab85ad0b4618841e38f3109be0f3405c823f1e3e115c15284af07e60d7400089a91b7224ec6d848438daa20ee368894a906b30ec06f8dee9067087487e47c78ade1f1a1f0ce9d07c120960198a229037000467a41cb847e0a94509805f00c6072a3f9c4571479000e3f0876b009a0fc400183b08fa31f444558e188fa31f4470a84411c191f46717843d1c15104e78e8ac10825166e5af8441169d094e2cd806104a51e960008b3c8f2f3f84029476d80021db4650829d1bfd1e4606485d082f7087403d807702f601a487e45e78132179a3bbc3f114ed10061ff889908011dc603e83448a131fa407a81b98eee06e47b2856f0ee21fa40258ba5107a18044db8f87142a1424536478780fa14d20dcc49b091e1dc43bb807d03721c3438283450fd20f3c28e8ea08eef1dc403e8f650a691dc602586ec8ed3157c33241a9809606a2376c49b1295101e2e1910c83e3101c0f8432f8dda0bb216dc74d065e0b6c78a47618ada1cf428d464d8c9a3e4a3a7c201065e1f3239ec5c11329115e7e386bf08ad1c8e32390ac8d6f1154669442b8ada3c1c5b986b713dd10460c2842a869b1d847cc42c788220d320c1c93f03b2060c0bb82c68ddf1c943b2861a8dd319647e346db8a8e17140c346d580960f1c02946d39066014a367ca1b10fd1a6e022851b1faa3a2a331cbe7184d186609688be81cf085c07346058026005c5df90fc85a712dc16981e08c0717c40cfc895128a262c4c7819f12cd091636982451179179e7fc8899008905d636485e6806b00d403f817507f516fe2a285410b7e2f0a257c7570ace1c042ec8621104a12ba175cff91f09096e02582ea83cf096c75640eb83ce03aa094c639020604a22f6c74f080e3dd43d245e18b86368a2efc07d000e03d22e8c07d000e03e22e6c455208515ee2bd8914872700a41c942cb859620ec2f6458f8b9a1dba2a8c7e91f490bce022830705e50a1671e8287050a3cac27440d78096014a02bc05701ad14e66d68c2b04de34aa291c2491a2a050a284c30b0491141e6388be504de328a27ac65911a5121e6268dce84371e5c3028a8e8427086c479821312d910ee5c88778835317842e181a88437085410d88e8858b1bf46b1429f8e5e43d47c3412f925a0484479407d968e01f4162812f168e012c251829f03be062c24e905d05c61274000846c86d7071c30c42e388f6412a14fc07d01ea3cfc09780ad092a12741b5829f074615041718a6c853f032c14f436b8196031c24e85b906d62ea218ac5ab1f09096e12d8928846b0c544788fa8844b33c441a8bf4825f01f42518235044a03e409780f4846b03d4112817f136e08d401e861c846b08944db817f01ea187401f843b0002089407c80cb018e0314757815f009603647cc8ac10782252c59a83e90de21cdc430804d0d3a08d4764443b81ea08944db817f0c3a00fc11280f90196125414f442b80761bba1bbc7f31a990dae2a08bcc86af383486f8cfa813f027c1f443538a8244aa042c0851ce5027604e835713b203ba1a6c0250eee0dc219ac81b1b7e386c1348d44864b157c3b842418e5a1c8c12040af815e34f42a88d3a84331aac10c42bd8d560af410888a685d70c9422a849b093a014c1a283411ece1d9487b86290c5616a43b48f2505d61f4449f8d8c864b127424d8325068a014c1ae90f70eae18a43158361028a0ca63e880b51b190c9624c849b093a014c314873b1dc2168c2d48345037243dc3b280450bea0ca419a81b506b6051400087d1069a11cc38d8324869b24f46c643358652014c31483cd0932136428380b50db6224a194c0530c5216a424d849d068a1d94770873b037201147928341085613d432a82eb06d50c9653d88d885af098c70242d58c2a11ba15ec6ab0432240a15ac7d11b1909463c88843180e094460b427f9b2e34ea10cc21914c108be0618377115906ce05a803b0365014e02986d100a6128c003822e848b111c21d8dfa845f014c24983cf0d9e06e47cb8a6d1e5a202419480670a2a18141a9895083eb3e5c53641b986f21b520c3cf6f0cc60ada029c0530e26061a029c7f11f2e014c0dc87270e5e1cf42e583cf0b1e08bc24a819103e908be02981b90e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b142d744eb80fa001c10f84ea82ab23d4385815485c70b8c33b40e381c610ba286c21d00fa04b430242db93622c3c2184217842e0b6a17fc2ff0e861e52282c3c1078e032c47144eb81ea012c2f180f9818e03e2270c4af14a50dd65328374895f07d4499444586e60de2171c2e30eae0a6a21ec445095e33b421e881a89a30bb47fc44cf825214e2257c445087e112c6fd44ab90361a9c678446f912a263c4b586511305059e0b385c08333059c0cc432f82ce0cba0bdc16702f50bb60b382ec8857059c30f442982ce1a6a212c167095d107e0b387608803059c37442f382ce0bca10dc16704350dae0b3836a813b059c04e42e982ce0ba21a7c167069d02ce0b380b287e7059c2e343e782ce172a194c167065109ce0b3827287bb059c29b429b82ce0a6a113c167044d0f460b384ea82db059c0b6416b82ce05aa14bc167052d03be0b380ee80d3059c034424182ce09021e5c16714b901e60b380788237059c08d420582ce08121c4c16714290dfe0b383888343059c0d0437d82ce18721bdc167122d05f60b3817c86f3059c54a42d982ce0b621bac16710590dce0b3865886e3059c459436782ce14720c6c16703190d460b3851a8693059c28b418182ce06021a3c1670a190cde0b385048647059c23742fd82ce10a217cc167084902460b3809085bb059c1f942d782ce0f72165c16707a10b260b385ee840f059c103405982ce01620cec167033903c60b380f08113059c044406b82ce01aa027c167009d01160b38044803f059c00f429f8fd23c6a147c16715250a260b38e7d033a1752138c51518b241ea12cc2590b1e2fd212cc27104b22fca13ec535112e05ca12bc1670955066e03888fe82ab059c1e5870311e903161b080b500fa2ad40aa892b11d60314368800119e2126c0cd415586c202d451681670b320d841c5875b12fa00242ce897f066e2a5414f8154818b01f455a8ee500fa0e2c000897f12fa23ac10480c519e2066c24c897b0bda15444b940c580fa001c4a580c501f1094e0b389fa84a3059c10e8792844b06d409f81f5172219dc40d41f591d6066e090897482bb059c2e4819a823f059c24085ee80db059c21540098012001c036815c818318a41ed40a9892a3602037c1670f7901b64338009800229b4004806d1dca328a036c0a3001207d45368f191dda09f47cb8e031dd21f5407d87e314da08dc00882390a863d9c1128fd300121e9c14382530bce0d1c463400994da00247b38224801307d4536826300123b9464040098592095c0fa8a6d051e107c78c8eed04fa204c3ef877d0ef61f541318f971aee0024038806d14ce3594037810505121a4c128406f804a2554054823880133e5c6bb8009047201bc5338d650f4e0942037c02502be01bc06089551aca02a63d38d608013009400580090152047c1b842c99fa629b2152c6470a4d09f621c81f5051e107c53682a5044a1134221825704fa0a22152ca6d03ea0a3c20f80411ec6095c220826705110a3e13b825f1ae90a262708df684fb191c21041f594da07d47e98c3e83eb29b461d8289007a133c0fa8c3d04fa18e431b8c2b186e0a543498c2484fb30ec536827d044a0a2401e84cf18263c64617844d0aaa160c77487d501f60b243cf8c250b6a30cc7798239068e23243d38c2a851308dc536427d9ece29b2133c18b0b99095e61f82d71af1094e6b28c2b04c636b2088c5bf047903b680490fb0801032e2fc900909a103263988d22818f3b94062c04b018e032c08880c911320314144816704a5031e06280c901da031c065903b14d9032e076886104ae1fb413780c904ce145439b81ef098a151c38882570fda000406580c501b234f468f860f05260fa4699426781da095c53640558002015212bc16701da218406481ef03ee05b406580c50096095c1e080010d3a09543d1425782ce0b741f48c0104a712ac5604221843a088419d41ff8646099c48d4167800207fc78c816683ff2b5415281ff04ae2d520ffc3c702cf059c4338615014609f20b3c001054a059c1318a5682cf00041298aaf06a20a9411f837d06ea028c3a3816703fe2cdc1478349167a3ddc17e8a5701720b2c06f888e851f0dd4051861483ff0a3c1bd837905f22e4c5a7859b16be04142af8e710fb620c408a83671ac5059e1ba80a30e8e2abc147837906e62d6c0dd816705f22d3c3ff908882cf0dd40518615166e2abc1ba81bb054a07fc1be8349167a059c17e892711ce3ddc748437386e60dd65458ebf04f90dce05187b70c29094e1298eef06a300045aa434986fa0de4368833c85970df41bf83791282256c1658960854f16341f341e99e4a17ec34a8350833315b4792851a8293120452740e5994a037c6f840dd81ba039465e40c18c7239c468487d50d3e03ec2928340817f013405f40498ab218e401083251ce2342437b86f50faa01243eb4087805e113419240498fa6299c10480fb1192066419386390206113401780c1069216dc3cf80490c3215f450e40498092021c1b940c18d060dd40a48103005e1f043e187bf0f72211c0f4882b10522b1c060857d0c1616cc15385f28387066481881c30cfa21644aa804903d11b3e31c8ed08d0f009c010802f17d118663cc884d158d0c96192890c8bcf381431c8dac8b830c2416c458f84be335a292c2fb064d13d604a8e7e898b) (ReplayFast.packedGroup 6 0x74c25b80ee815f363439080af05a5042e03d809d096a015402d814506be0d8438c81370e7e3634390810b09a20bac10e801905f2146a09bc05b00aa01ec04e87190dc21b7c78b814506be0d840e984b70b5603be33f8129122a06b4077410b8e7e363439084d1015f087448a409d80f6016c0a2805506c2075c0ef81cd0e4202742d68915135206b435d409d815a13f44a3876e80f7016c0a280550e1a1c142b282cb00f602742d784a3000e0ce204ec05b0e1a1c141658717028a000402a80ad09fa1bcc0da8f310c420b7428283c721b210f436c810a80f7016c2b2870d0e2e00041af80ad06c213f404e862100f60944291409d9e3a126c1e38f2f131a25ac42888e080f718841a7405580b60d84889849d00b6051402a807b0e2e0f1c3bc86eb01061c7a03dc055043a016c0a2835f015a07841e381a300a636347fc82eb05a639f45604055843a016c056836103be07243cb80550d760c5419e405580b605141af807b209202b43cb821d039205b402a81fd078e0ddc378809d07de10aa04ec3cd0782218439b88c51d8901ee0ef80ad0f2e12d402d835f06c20f4c03c80d500021e5c25a86d120ee028c56084b7109215a4797846e80b700041af80ad06c213f402d87250e4e1d5c3aa870d0e1e01ec04e80a303a60724057813702520cf41a286bb093a050c06a846f07b620ba0a1c0ad013a016c3aa836106be1c94393870d0e1e01ec057813702520d140e9849d0c3607240b382e9092a15240a186050865050e1b0805b0eaa1c94386835f0e4e1c3c03d80af026e04a41a28757000202b43fe843d093a180a094c1290cfd04de1b0835f00b61c9439387550e1a1c3c03d80af013a028c3ab8001015a215c3fe843d026e050c33f8915093a067a0a1c361015a016c39387570eaa1c341af87250e1e01ec04e80a3015e000442b843d026e1a2c0044137856e17c4180867f08de127448a40af813a07240e9836106be016c39287270eaa1c34387807b00023bcc82484b714f220842a3854b015e03bc1568008815f02bc18f8129922a03f67d489a8815f02540e98009055a09340578079002600fc184815b086e0702057c2ad06e1027602d870d00020d841af87250e4e1d54387807b015e1bcc0da873f051a1de437588730eda29142258721067a0d1410e81e105aa07dc04e813701fa0074094817b0a7101ee0008ee5046e08e400880130a86151414382f70fc60fe45228edb068a186c10e8587114a078202dc00100b63c6411b82390026151403d84f709fe10d45a0407b80b608dc009835f0472151417b80110a860a1c2a0800f1f2e3c640a68143000202b427e873f096a3c5c313831d049617c41ed829880b705340a182fb00020d7c0da8009031a23046c681e3041a1c5c02d8be10cc2112c3678173060614e202dc00700b601ec419418d8002050c004814d06be08840c6872d0d220c2c189897f0a6a05cc10e823506920d7c17682ad095a01a438c418d86be050c0a680090442000405686f3036a06841c48045051a1cfc057876d0ef21bac37082870632112c0c68be1099d088618882f9008a0a3400c8fc8829b050c0e98ee5039200240a683730e6a1cbc62c82b308461aec29a414d89fa02b41af814303a600240e48ee5029a1c1482b834f07120f441cc85f107b605ba0a6c1df0c4e053438c90f51dca1c420a6c0ad09fa251a0a1c1430e5e05340e981c9057505361f48f970e2e050c397800106be0d8437981b5044200240a6837911822f8400b81e304fe08341788553089604a46c342218e7e00040da8cef1a72380465083ed052237d46c988571496230410e82210af636ea1f4c1430e5e12d40eb81cd05771114004414386be18b40a183e90e0e1b84202800885171cb41458203057510161af836111be10146c682d3043a08841908720880b0d7c46f80ad09fa074c0e484b705b217c41ed871087d30d7c0a18719008a075c0e680090b2a0f8e1b9824c82871c141c480090286165412686bf10fd09461a787f2834f103429f410b9a6a33ac4428df281fb054c12840c78d7a042c78940ad8bbe02b41f1851d018d02b60d383e3015a409400083e903b203f42028ef11a6910166758dc7036a158c08a81df1e650fa66e380fd036a0fa40ec8cea87d337cc2af844d02290f8e10f85d0834f13f410f804b0aa212f20c0c0091f3e141a02cc059009616cc41285c30256166c1e1864d0972069c0c083b907c610140f781e119ee409c7dd83648303170c025859b07d216cc41283c30c9a12e40d3805901360604395433189f61f341008331190a21ba25cc5c30256166c25c40598b8604ac2cd805909733eec1b640598b66170c25c812b14de075c02c800702fa026c06a824b001116ce3e385c30bca04ac02580530ae205ca2cdc5c3009617ec31087c70bca014c2b888410c42012c02987b28b2317ec34a859101710d2657d827f0d4e2d4c6544125824a0d2433481998e0206621a4c1250ada1d7435a83470bc9059e0b383730691049642f812486d301e41b441258b36012c09280531a45168618181428b37188412b85a10aca1cf22c7c56705ae1532066c07d02f20614066414988a605222c1c03f0afb119c6aa453780761f22293c10f0f5d1496737812b0b461d5c798862105b914760dc8fe08a370c8453a891485df0bbc4be45178ace)) (q (ReplayFast.packedGroup 6 0x57634f8609129616740b3807105be05720b3c59d05be03640038c3b02ce126441a8ca31eca1e5c31e41678ba6244416f81a710723d720aec0071875053e6f7814384ee30d209bc5310f560d12094cf610ace1d5c212869681e7249412340f184d630d2075c23107e503960118d0681c32fac62780e11865037606e80e481ab0ca414b83370dfe120c0fc40af8dce0f143b9887d09ca22d2056c1830edd0266000838081170b7c206874b00e20ccc075900a80ff3e8c00340378e061c2c04c807f006e426c025808b07ae032418386990fd20cb40b9408b8e161c5403f902d0e06026405680372136160c03e8e5f009619242bc87e90116150c2b3866d0ce20f3c48784a515662fbc7588975068a245413d835681171fa403e864917ce022c3648175091e02bc1e7834506ce3a82057c04b05960cb2045c7e9172a1cd4025831b05061b1423c403780fe00dc82080f4806f000403f807d015a397c32485790e2a1c4c045803717de031c8088385095e19c48088ba31b1900de38988571fa600da045c6490af21c547bd808b08a6226a045c6490af21c547bd807f00fa02b472f8713015e19bc045801302e227cc48a83451db5022e389808b1de200da045c71500fe02b403e8e5f0c9215e47bd80af0cde0264385808b060e0352045c07d1312022a06ac6490ce2032417b80190cc61c4c7788d8c815f031c270408b80022454079407f9fa600cc04c870b01160d8c03f831f1d121c4c32482f70032015438587031b1a0a1c2e483d70cb501fe38a87130066022c1b187ab0c920bdc00b80190026015404c870b0e06430c6c68ef305020a1c22e840321ee150c2e4807f07b610a406482f318863a941888d1881171c4c04540998e26192417a80131de20264057864905ea004c8298ef106ba0d2c389807d209e21b4829835d00fa0c82057c64905ea004c8298ef106ba0d2c389805500fa0c8403e904f0cfd0266829808b869601546c640898ae6119c33c407b837e33aa02ac033016900d6045824a806700cc09b803506c20154535853480ab0d8401a8167006629ac38a87030e160d7c00381370ace1b1416583c70b5e02e439d862b0a0a230414480991b1900ce24e8001011200d4056803306be2efc8554033811200d41af803300aa12dc2a385430b9203c47ea40558066022410e8167026e00d41b0870b0e06072402a831f094604a202ac67f094605fc0574033811200d402a80330ae638aa019c08903be00d4321803302ee087405680c7044e050c0ca4055811207240ef80350c8600cc0bb821d06c2128c1cc833d0cf22c342b980c70a1a293a019c35f0112087401a83610066191c03d805509460cf482581530e161c0c0e480af06160022057c0af0c3501ee01a86471de612dc53c85470a8617247ea842f0d1e03c202ac167026e0d8402a83fd0cfd015601a80330c8e05dc10e8167026e02b427e84a31f5239cc79e8f230d32412c39a83cb1f3e097406a807a80670d841af808902ee08740b38137006a1ff40a7805502ba0ff42518fa91e7a3c8c34c8fd50e6a00cc7cf84b70cf505766dc81df131636ec33f84a91de636d202ac0350d920d84044821d006a0cf40a9807903ee05741cc87250e5a1cd402a800882bb07dc1a9861b05d20acc0644089806a1c540bb8089043a05ec2748167026e3634169815d1fa905ee0fb871503c105de0bc821d03b205dc0b38137006a03245258d8c82ef04cc01a8179025a0874392872d0e6a01540e3801f1e560f4400441678e2600d20a6c7010e1210941f34143806601ba09bcfd30069042e2878af28093143c02440ef8a1e070a074c50f1ccd0346287877481931c2c3818044813b07646c6409983b2028c0008035015a0d8427e8bbf175a29e485980c70db2273c4dd89e101d222ba044c7150e7d01ee1ea871080b70874176828480ab022414d404f8f16185a01ac05b00aa3d9c1b0807b006a0d7c0ec81d1038e1c34382838904e6013c00f848906f60264256908b06260cba04ccafb1c920f442bd404f86be00d402a805b0e1a09cc0ec807b1ece0d840fe809915f6146c096804e81330264256404f83fa0d7c01a805500b61c341398705038e07740e8807b00020d8428d8133026a3cac1e88f2307fa26a424b829707b2091201ac05b00f6000402a8f67015a0d84379835f03b207440ee81c7013a013c00f803502a6001c84a80d115f6078c36e891510ea1a7c06486310bd6111c20d40d1800e3d9c4608338806b1cbc3938f67088a034457d84ad1f7a005401a833881a30dec190409d80aa071c0e881d90e5e1c9c39a807b00b63d9c1b081fd113202bc57d831b064226a409681330586033c0c7407b80aa0d8403d87350e4e1cbc1af81d903a207740e3809d03fa02bc0c5889903fa1cd47b3833b068a0c7408683ab10ae18c434f81e300021bcc84a86dd048a21d42f540af837a0f4204ec05503a20dac027805b00aa02b484a805280f70d8403d83450676016c348838880f7062c02a405b80aa3d9c1b081d900b60d7c0e881dd096a363403d836b025a04cc0bb8f2b05a901ee19d834514d21d5426883090515016e02a81dd1e2e071c0e8835f03b23d9c1b08d8d0e42016c3aa820306f6017202dc9151352054c35d8bb501a20fea02ac36106be016c0a2805500f6027478b810b0eae1d54560847b015e) (ReplayFast.packedGroup 6 0x16641e780510286371c61a88130faa1fec0878ceb026200f4084cec1001100f66f6865719d6371c6d482990c7200f408480868263371c6f9813108c6426c0528114826337cc1528deb0aaa1084318910508ea2bac1528deb0262057c3fc909b014904c636484a50f5629aa087c143021e3b8c6f9410f9b8e30d402881430aaa204c3ed88310082099c6f58637150a37b4084866480a316641e78dc7087204c467580411ec637cc22384411bda37ac1338481021e10c425f80510b3236dc1308d6f109e033c1bd8e45027a348c27984a4826316641e78c351b8e11342218df31bd60a940a48db7023204c20a1c1431b6d05066db826d1489045605f8f191f2e37cc6f68c9d1b8e208c3ed8811023a0a644178df1052a1bf44958d8f09da13bc0198693094e11cc4ef40bf993a009c36482a51bd604145758ded087e23b46f68575193a371c7cb8df11dce0a5449587d51b1e00cc1d086751bbe191480840a5823a01ec5758dec805f374c1e680810d8a159c6e38deb0886041461a802f1a6a158c05f8f11022a057c0da80a503ce327478e804b0daa284c7cc90f714d502066e38deb088604141e68c350b3200bc6f9855f0c6e051469a81410a8615941e08dd317fa02fc1fa8255036e0204143834b1b5105066f98deb079a30d46e3855f0282056c0a28d35063e18dc22181050b32036c5fe8f1104aa01c40f381b71e3a36a417f804b04b60c0c44f415b9b8e37ac2218105186a10646db41418d3e1b441fb8db6826336a40818dc7110210e408e8f3302d2299c6f984430e4637aa084c6fd1f9a37c2083c7e903520ed462e40a1827e06fa035c76f20361c42031c92b03ea1baa00dc03702c9000e0a2858d00c6006c126830f02b60bec00080031ca207f40f6823f0b3234b46d385ad078e36c403582c90fea10546dc406b9b4e34b40df8dc1036e25fa00dc01b0aca0f342c683c1000639440fe81ed172a444485d8879058201aa00dc3cd1ca2006c2b58ec71d7e3c7400080111db6018c43b81748037006c1e080ed172a000c72881fd03da0004035cdb7037e16641ed838f078e124424c8db105c2224422682c91b81006e728867e80073bbc0318f9920b6394400d83c103fa07b47b78393078e0a7c001858d00c63e6472881fd1ede0934189872111de01aa001c081014200046da8c2d1a5a36c46d980230ac60e5c3ea800304c9006e00d803b0082394408385650e41041e00d803b008239440318109078e1634126830f02b60bec209869f0d8a126c0008da71b6237043da8db915f621dc098401b9ca2018c82d8109078e1634126830f02b60a7c00d83c1020e104c24d8140820f02042a785450ace15ac35b8001185a34b46d38db31b6237046dc8023020e110405f414b8b1a05ac17141318d6e0a5c365847a81ef071c0e8801e81d700c4359402d805e00b4506407b80f63272073c69f107e1b6432e89db081227f2070c1c908c211441de83c7073e0e740708e5b21a217e40fb80e70c9a18a2073c3b903562fbc1f08a6f1e0903861de845108c207241e380f703920f1c31483bd00de119c2288461000207241e483c70932123c24d849d03ae0e7409880e10eae3c640d78009211a07ec29a85a10ca903867c985d3009608043f38a6f0bca3c942d88f1901c23eec3e640e18d561d340738181078a038407540e796520e1c6a487cf13d61e0445a89530176052c15080e7198a32c46618cb50ac218dc02685810eed052e06f814b1221038606f8835186230fc07085530b0218fa098cf930c1242647b7813109b2203c6eb8d930526378a0ebc39d0c5230a43ab909920023ef400a86e5006a00220e9c6a113a107261de815709320f6c0bf806f01da3c646c6417f880e2c741ff415780de0f2407a40f78c5207ec26484cd03ee396c47e40b7896a41ea037c3c900dd02ce6758db71bde30d46f981db1bd501be3dd803f078e05ca01fc06f016e08b40bf803f078e2ec436685d101ee002426282d9204a150471880b281ef174401f83bd204a043c54281d2816f02dc2309079016e11840378bb1172a00fc736817f00fa00cc3718157068a124c7be81e4816f05fc037803f0afa02dc371851d1e2e12d47c280f70ee102de0e4817f007e01bc78c807d063e0f1c1de83911762074c2288e310a820024262822b016e19843a883b70d71074e26684cb0e5e025c83d859e839313ac037417f80de01f40bf849f068a00fc3d58b9503be055c1ac417f877a01bc47d806f1e32012c1e384bd0d09055e115803306f903ae6fb8deb1bc2375461b81a71b2102ce181815680df02cc01f81c902fe127424c80eb03a601ba0e4c38b00dd05fe1e38fe10c5238ac2a0803f016605fc2be80a3077a075c0ec81c903a61ec400482e9201203042378837105d075e01f80b307e60644361823082ff077c1f9852d071631ba059c3c7016638ac2a08e4f001102ce0bf83c7091e00fc05983090011073607b8f348387255c1a241c18066178a098c1f7026106fe0008ce2835b1c6c23f41a795ee0fc43f787e4834718b436a862a833f18e4684419981723c6419c4195889a37320c7c763075218a20c6c40903fd05ee0bb8629063e05ec3ae862f02ee00cc190869112921e6c23b417b863e18bc48a4177863e18bc2d6891482eb3fe412b41718daa14120b3cf9b0bb2176c2a481991285))) (q (q (ReplayFast.packedGroup 6 0xf2424e8495000a01fc77f8a5080ff001c03e838f02a201fc85e8f9f1b02402447c4013800e15b4251849d002502b62a58649059d02962b68a6f0bca107c4ac408f99523252043c0a71125020607c80f480f700041174073878e0004035c00501c20f24034c5b902e5018e27384b28073012c25e4019878e004431440138e26144a008c06b0022000400280e114c500460098063078e01ac0008005079201bc1de80e10b72004400c85f907fe18b43ab87c68033036400082010a0e029c06f892b187e00cc07340118ade000400280e1074600441de806f07920f1c0fd908d00c603643c684911ee62a740c7806917b207ac41380190072037c64d8ca3034e3262009c06301b20004002856f0bc6444401980b507920ef40e4817f07460f6c0098491094210cc2058071007101ae000800500d601cc2b7883d0c021cf412940738ade2f2c2fb85fb079203841d185b9001e092c43d406b8ade01ac887875d0d8a06bc0b387e680d70004002806b0ade178c07083a30b720044009845704f901ae3ae83c71a462c0a034c5c30f8e40f41f584f11ff5018e0318001000a15bc2f1883d0c022e940198157016a03842b7800107b20e8c45785b900260a3439287170e26035421e40638096224a02bc3cd0705013601983628087012c0e040418ace1d0462b85a5067d00fe0fe8a988053168c1684027805231d40138cce807b17ec2fb85f90bfe3002017c04b0b3216b43a782a3040100ae0008c2c803310bc2a48431002e0eec00c864b0226045c86680e31e7641c401783db000200f436c802b0a023cba015ce7d0a0601a401581a0807b192c2a5852500a61f9c1e7909908ee015c0be84a4805f10c42178549002e0eec2a5801907d6192c2a28113219a038c765802f0a4a014c88887e70632127c4c984a1153a093c851900111ee1d12017c431177e10bc3258117219a41c401780450eb2128401e402f8e4e128401f84fd093e00ba01fc42f08622efc2a2801320e208f4031403d8ebe0894495852b0a5e0782017c431003210bc2a5800107d60f742a480170776192c0898117219a3cec1128b911256088c17e82db037a0ac4047402b8bf617e45874023848211c43898b7306a1008631c802b103e040c0438e710fa6067c53387d503761d0c0b080fb01de2322005c001000b008c0028021078e371c005803d1bda111c0178df2807b002c01185370042002c01e8eef021e0f1c07a805304c900f601180050872002c293800b021e30d40118d350ede34140c584c0805f1b1471b400b80420f1c6e380050872008c6758f33089a26d46f94005805e002c78c8d35000a36dc08780f0800b0014675802f0016010c1338022801737bc087800a805f00bc0028ceb1dde050a017c00519d6008c22f86d11be6062c0118455027e00cc5c84005804205140878c35000a05a46db80210da2008c1e38dc703ce00bc6f9806b021e079c0118c351be201241738da8805f163422986471f5a0cb42b3907d1e621a5a010c10f186a37bc010826f1a69008678c803c801700f41df40058046043c61a8021005e1e140028127020636a40f382e704c90016011800508a6191c15285751e3219e43628140800b043c61a80211be6047478c803f0fbe1dec3ea87e10ed600f46f7856b0fba371c01183c114ce374c6d4804d0232194c039800517863afc6b780ad1d0a113c23a8d80800b008c6f98dc714ce36a4329810f186a0f046e9804d0abe00bc3c288310042105c5a58db70832097c002800b020203fc6b7820b0b1a15342d880410ed2345c3ce87430d3e1a8c2c28f1d0a0a01ec1d780bd01d20eb436b83de80f7105c23a847d074e360424c8801093a205429489188083013429d8633208a0ec423e80bd10060342017c02f0fb6043c61a8d35008209bc09840418d1a371a017c7db021e30d4010802f1be63c6401fc90d1b8d00be3ed810f186a008401783951b8d00be01184530b71008e0878c351bd6010421c80231be611ac233846319d6371c6f68021020a00bc2ba803f1b6e05a476b8ceb02463af403d403f804637cc052802f821e1a1402080231be611ac233810f1a6a131c0178cea8047043c01f8023078e1a12011c03f1bd618dc32b8041021e008c6758081077d008e08783bf08ca008c6f640b38b7e3c72011c10f186a34d41358db70da2371c011910303ce37c4035c0d719b500fe32b810f00d60f1c087804108d2118432b80b3007e02b66f68ceb00f60452035c03d1bde02047778cea808301ac6758041017e043c0a5868480d7043c0208685021e01040f3810f017e01041e382651ca202b401d80db0de6210c03584eb036502b61e3810f01ea099402980ac8083043c0a48ceb0082053c01e8ec71bdd053e0a4910719d5052605f814902970f1c0404149821e37bc2dc803c8287043c13240bf821e050c7718ceb014a1a141e3802f878200ba052cee319d615d475e80a5017d050e0878c351b6e09940a7825f0d8a35bc0a186492095050e2ba8f1d03d2052a0a0c10f1bde00f40b74131878e37ba087c7f1079a05bc08790371be5043e1e681411bdd04260c4800680a300cc0bd85e2807b371c61a80250b322d2c1e780511026050c3ea80fb0ff6043c67581310cae00f426981091b5221c40818639033e299c464808700921a940b0820901dd04262cc8108807b) (ReplayFast.packedGroup 6 0x2bc3b1838f0942124424c8fbf10a60044052873312ea245422c88a0815f07bc0fb804b0c12066417482ad10161d3c6d98d891b6a258c1494059815a17e486881710c5a1d5c02c40ad815e02b402980131f2e02fc1e083bd14de02e40338f2d059a2f3473980bb0bae043413e40bb815e014c00980bb017e0ef405c80ad14de019c837884f0002012c07b40bf802602bc02983bd017d02ee0578053002602ec23380bf964202e205dc0ad0fce2b3a057c3c3015a014c1de80b900b2034a056c0530bb61d5c2ec83bd015a17e41e180b900ce14cc14740ad877a014c05683c3017102b61de85d90eae176c029859700ce121429983551e5a213c3e2906f06fe123c24a85fb00662ee426b8717027e192405f40a380260f3a046c72509060a5a03dc00111150106097898c807b033c62f402f827a318c24684a4805b162c2c483890bb900a60738316804f00b4667401b8d8a0104017801b007a245200dc0290d8a009c017814d079a0f1c2b380a3017243dc00d8ef70d2a023432d402f80521b142b3802f009601ea017c029004e0f341e386c50ace053401780a3017243dc00d873b054d028e362856700f7145c5b7858b019100be01383cd005600bc02086c50cae166401e8001042601ec0cd82a312fd01ee00088b90546228a017c0410052009c1e686c50b32124424c84a10fb21eac27e802f12e9010638a8028805f23ac48a892b0056048403884dc8053009c362802f1dba00a2017c3cd078e1b142b3849901f219cc26187630b220b5a014c5670d8a197c013800b079a0f041e380410096168c28280b9040208fc01788eb093a25640568028805f159c32b8599066600ac356841d00e2212c406881d113a2e0401740418d8a3d2a017c8b1116a00bc34080af143100be45d88b5078a0852013c0fd1dc6014c18f800b00020f341e083c70d8a195c2cc81550096009c05181290c8e2bac0638975093a12643358a6b11d600bc87b857f21a201042f4820101261ab442588450f021ea403d823f05560f1410880ba81fb00041e385991d7e009c0aa40f7800a218c36c40f58b1a41540bb800281cf000c18c40e381c603d205dc0bb21d1031600f8e90817f0afc4ba40a98a16018c61c409f82a20ccc475406d93da22c420689ea807b125424e84a109460f1c000800500da00f404f8f2f0c8e031a04fc4a30942127424a8001000a01b401e85450a9601f41e083c7079a062c0bc80a9015a027c4d4815101b502b622b85e4815315142a58549015a06b4122403d8002125424e84a3078e00f4669904b048901b603e8599115e27944ee88510d02054410b89ba807b000424e84a3078e412c7974029893a12840a8873b0b5a16a4025800107820f1c1e6874f0db2027c0368f2f007a197c0ce8028813f057c000801f0822062c6d98db1185a36fc25d85bc807b01b43238f2e805f16b42d483c7079a01d401787630f563efc31581ed1e4a00f465f88d680eb1cec2d683c10a0a189472d80751cba07f43b28b2f068500be39d8ee10b5a16a4017862b02360814792809f1d3a10b4266402f91d616b40258201066600041e383cd0eca1d5c10c87cd005e195c073825b185a3d344f3841c80eb1454065406d800a031c36c402780a601b40a286f30c12159c363871500363b8c0138075015202fc2d8836f0df234ba05fc6c70e2a3b8c03a87570e060b2c025858f0baa17e400281370db102a66e78ca51b5e33cc69e8dff0206158c840407588724134063406d8d8e19dc025897f091e224c4c089770e8612743c788ea80a700440218052809b127405440438096443c02585e30a120134021804b00ea21a488885e30e2e1d5480780bf0b8604ec2a181a90fb23a7c3c390510b720afc03640bf8096178c41e8075009a010c1ba85710f0d01d6021804b0bc63a7c88887170fb201f4252804d020e1fa448a8011121e1f44036cb1700e9010e2ef83e50086012c062404387ca1424021807d027e0f9438b870507660d1419d83630386193c2498147086201b41f287d90086000418f804b163a09ec15f816280db1c4c025806c809b0134025883a809b177c1f2804d0e2e1c4c28480f70fd20ecc0258e9b0a3a1c745d88139113602fa026c3e5009a3a7c1f240f98d8a157428b40f78bbe01f40dc89aa81e703dc7f840f18222003c4024087810e24aa077cf1901720d3442040e998ce329c2268c9681cb38140ca8cf081c701bc1e740cf9c2609d41348c0e813b0494314405b80de02e200fc12d0266087403e8f6702f2016c0c5801f034a13a4067809d05da122c1038338803f016c0bc8f67025a04cc10e81c7003e3cac191809c80b704d402d8033094619dc0ec8f67172d016e0bc812d0266171402d40db928e001206ccebf0a2101560258054806300940188c0281af233c29e9102815b15140564027857a009a06ac03101c903462b58f1c817b06dc0cf407f8bf6061a032c76700c901de435818d08b5004e068807f002600047e783cd0fd20f243f88007000a42340c484a30942127403b8495017a218c4508d8101f902f6004815f017a3ea407986d8817b155c6c0896b048602f2068c3c90002004c00380050312128424e87e910a239e479740bf857e11cc4ba40bd99c636c46108db880ff3f3c00080130fe2001c0a884b117ba1c3462585dd000e06245ee87250786)) (q (ReplayFast.packedGroup 6 0x17ec3bf801f00aa1b047728e590bf61dfc0a8868906ca0db4274850d01ea09f200fc01f0175034e01d84a481973c646e640c58f4e08e2034c0690cce11341fc40c18096319a05ac001000a013c06d402f802e00ba016c017005902be00b8ecc8157005c39d40a7802e43da047c49f002501f600b8ee0804715b400b8022802701f400980170dd9004e7cb8053002605ca03ec05100660004029804b0e2e023c057897509c6136c65080a7002201f43ad8e89015502be019892a811f1c5c019804b002e4444000805301a6328413d86e3015e128c24a8b070bc23a6c04780b4815f1c5c019804b00021c4c0088f53027e010407f8c66815700cc3898f528123005c73c4085944e02ac67840778da21b242dd404f802e0e9201dc057078e00ec0274075878e013e248848f0036005c01780390016039c00088a080770f1c1e680b909220f0400b84950b52168c2498039001600ec7398b810e3617d4315876501f900ee0058017049243dc03b403980ae141400d803b000200e400b89710bf212741e383c10196068c377804d168100ee00b807500ad00e600b8629005f00bc88a83cd078e02e401d80390e76024201cc3cd078e02e411f8505005e16b404285990016013c24c82130071013e042803b0a0a00bc2d6800b015e124402740af82ee16b41e683c7023a006c2cc84a50ec6201c475897520e20384038820e80770f341e380b90b46021401d84990ec61484741824a80730474247800111d60314064803901c21d3403882788077021401d8505005e16b4005804f9dde00e4390403b879a0f1c05c85a3007602bc3928727145a092c126877f009d02be1e683c701723a0c02fca2d1f3100be2d18085079a0f1c87b802f017209247cc805f02b203ca017c01b015e16b41e38eef04b610ec54287ab00360f1c12d83c10b5a02140ec803b0e7600ba048c03b0b1a073c0e280f507c602441b9804e810b062c282849d1dde033425183cd078e062c05c858d030a007c00d8855049a0f0440580d5018202140d890710c0e25d43e884a10df503060c583cd078e02e477780cd018203561bd80e31b1903061e683c7031602e42c6801f10aa09341e08c7f030a092c4058001094604742cc800b032e181c4ba892b01823efc2958e82818303240628e9903aa27aa055c0ab000902d649c8a20804f03ac06a802680db00cc0254043800201bc02581df03b2010c24d86c908d9010e037804b0066077c0ec80430cee11b2021c49900da012c0ef8053000a010c060406d80de012c01981df03b20c7c2cc801b1e5e040c368800512ea1264247849d08e602d403688eb082e1d2435841038096076403781df00363cbc12d8974807300e4198406d807201b203bc03900ed021e01c8086820300e420e40c18072030207fc0390a3103f601c874e81f300e40e540f780722842077c0390305039e01c86d881c700e424540e18072137206dc039128d034e01c86a8812700e404940c980720802062c0390f9902fe01c8782817700e47c440b7807224f205ac0391ffd02c601c80b0813700e44564097807222c2046c0391125020601c88b680fb00e4451404380a6012c03e87ab06b60e347f98e5d00720b04021407d893a2372025c0390169010e06d80398072087c0404039808601f40258345008601f4025833b0bbe0d8c1b686e50eaa28b401c821b04e21b44004404b8fd208ac0254039811a00e2040c04300a61fa4040408d8fd208b4025c04300a60202021c09b011a026c1e08043016e03b433f809b078202dc2ef8c53012e41ec39385fd01da006c02183c700960004394898920ce2aa405f849b168102de05d80388097010c04d85df1d7e1fa400d800101760f1c1e08377010208ac06280b7018e0c14018804a818f34bc1358c2e80970e5c79c804a816f34fc1358c3e8097134c03e84470dfa0ae434f8907016e012a062c09b1d7e1fa400d837709a61664000800b167636c46df8f4d185a37040188ec5088e1f6c19280d7106218cc31a86130c1a042c15c404b801601f402584fb03e2236a04dc09b0f0d02fe03e89148177026c05d822d0fd22ec43c8851502da1fa407140bb8fd20ce2057c057015e1d5c00b8e82815f0d740a280550eae005c15a862a815b34f47e98e06814b054c02c80c48147026c05a40398072002a04dcee50bbd02362b58ba880d300042d34049889a012202cc3cd00af005c31440518bc6005e034800b00b2015c0008053002e127402880ad1b66012c24c862f0f9a123c01986090bca30a42e18d891b6a0fc4475829303a62752034c057093a014c2d485710a69015e00880ad00ae16a40514057811a005c01987e700a6012c79290ff000201a41e6805701ea031402888eb185a3704038883e80d30044034408d802e00cc3f3856d1e4a029200bc011002e1884034c0ad0145005e00580ad00a6004c00b80a301c201a200bc0af14de1f9c009800b00b2000487f809b009602d402985650c460f1c0958057185242ec1a3824b01de005c24e849911d608041998afa802f005c00d808d12ea2d041228521094218ea057c75708ae18b204dc05303ee07bc04d8757015e18b42d1805709be1002057c0ad0c420044051409b815a014c3f3809b0c423c942b8856f0f660f3a04dca6f0fce016404d81ef03ee012c05a800b015a014c87f80010026) (ReplayFast.packedGroup 6 0x3093a002c0038005000225d4008800d0ef2005c1e3800900d50036251867700220014005801b000e1bac00089750e2a1db4224871f208200240b9400b801612744ba400b80de001c0008439009602dc01988e51e5d00260c9800e800f03dc0088189001600140c4818b001a1c82002cf67000a000e001800100a20062002cfd310ce3c64002814500020022002c0010022001c0af8005037e37046d8855914ce369c0268db90ff206d4051801c802312840094005800a004c2508010800b3b940a28015000a000418f8fd300d6008c072886300d21a4c13b8029185d00567c18867000a15ac2ba85770042000401180e5148a09dc61f40058042001400a80250ad608ec12c40159ece00040028cf104ee2fd2002c0210002001c7bb90370786005400281890942199c255801e8047009c0008023084e031401440238046000418f806b0d0e009c003802100563ba43ef8789214209dc3f180c51b5900ae6518a45194d00a66158905187d009e000831f00d600846e68a451ba1008e0af80228043008425180028047000400a80068043000400c401f81da032200bc6eb089a1c7a00ac00300510046028800391d6000c24c801f12ea00cc09f8011024224aa008c03300020302001c0b512fe00cc008813f003e00040368c67017e01040458002802300cc05a80150cd6397c0448453009625fc21c801f000200440038c67008e325c64f8ee7020a1f5407d80371926190417282fb06560d0464a4015803e005c000806d1942004425a8f17006600540e6807a803f00cc0434017802e000400a8004802f13e44ba88eb006624ac09080170096000438a8a01010e03a200bc033009600442dc813f0dd500460118017000200440098053071e00cc0488f530026014c04784990ab6028200bc033002e02fc001808f02ba25fa00bc001002e001200ec0c50619006601480068013014c00380050032183c004800f1e323b94032802080330024065800e8013014c003800f0012006476987d501f6007c0788053000a3824003860f1ece237c7e9808505f60c9c7024019803a08da007c02b001e00140298007003234bc6018d3b0c1e098c689859700623b4c3eb87f70faa03ec4688ec10a2a0bec29c8af51a6e120442781f310123b0c1f785cf0552103c06f851f18e2419c69c80d71a7e01dc229811f03221292007c02b0032014c003800f004e00bc14e80351da61f54004826f11a2141c07d8ec10b2e14547278bf51856218417d830b007e0abc04a90f5064e011426a8079005a30fa01ac0530032010c38f402f803200ac61d8dcd001e33c40298007202e1fb4004809521ea3b0403385970a2a0b346878dad11a6393c15686110092011403c8e05005b1c2c1b6402b879e0066029806f0132014c0378507000a037c0158d3b00320082015c29d000d000e001892e8053000c177402580060342010c0030101007e001897c803300443078006802f000c24c80da802b000c06d400b9dde000407b8015000e0f041e3800b18e20a5468f800518e234bc0038d310fd623546994015811e00b4057400f80c2014c077800b801e08cc00d83c700161de2007c233000e0a74283400b800e002c07b86f8801703dc0058007046602641358a852029002e005897501ee08cc223876c801708cc21c846908ca1154084800b006203dc11980070ab20e6c3ed829d0eda20c41628c9e801708cc0638db101de1c7a003c0070016042461e400b800e03dc06e808c800f000c0038c3d001e002c00a8e030036381c6e78cf3028a34f412a8d77017a1b440598dae802b005400380ce802b00547728ca4802b002c0038c3d001e00540788daf1b9e33cc1198b59004202b200ac5990011003e78c8007078e00f2005c00319e6001c61e8dbf02d2002c13b825f1c0635dc00d80d10936128c24f83c71b9e121c00282c7131e103448e400b9b7e34f4003826b1879001e00383c91b9e33cc0c983cd1c060cd42c9800b206e381a005c00702be299c6d78c21009a37e2001c01900ae006c0a2802f002e000c00587790e3e1bac12d8082801700e40058015071e003c027809f0191003e0398015014e003c2d680591081003e01d8073001600541c78039014e024c00080c900b221040cc802b0b3208fc00788eb020201c43a5809b012e030c3d686ae802b015c1e680730002005402e8057003600bc00f8499114225d200fc0730332005402e80570b32007c01588eb12d2000401c800b020203240388e970ea61f2c42380750d5e025a00fc0390b5a2be200ac0390016128425180fd001f12840cc8073000200e40058495093a3cb407383cf003600bc450400380ae0f3402180030b5a0274001c015093a01bc05c8057000605ec5168f99014e2452001c0d900de02e402b858d000236c4015801f0006092c00780250036005c6df86091b82035c6dd84f50cfd000e01c800300aa005c05580a700523afc33f80e306960da200fc0171b7e36c40158025017216343048ef71f8e01fc007801b1b82035c27a8dba802b01bc05c801f00fa02ac0698763153a00d40078015016203e47f2401f803e0334786805b00de02e402f801f019a01bc05c8f0d00b6000402a8a2d048e08a42858063015220646dd405b814a087416c805a803f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29107 : (runProg 6 (evenMask 217) (s29107,get4 s29107 0) p29107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h38 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5226 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u22 := (R (R (R (R (R Z5331 u26 26) u38 38) u86 86) u90 90) u102 102)
  have good : Claims4 f s29107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z5817,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2025 u104 104),Z6749,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7563 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,Z4763,Z194,Z194⟩,⟨(R (R Z1070 u81 81) u86 86),Z6028,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 Z2217 108),(R Z6918 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u1 Z411 1),Z5004,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,Z6232,Z1366,Z1366⟩,⟨(R Z2395 u102 102),Z7133,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3208⟩,⟨⟨Z602,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z602,Z602⟩,⟨(R Z1627 u30 30),Z6482,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2597 49),Z7361,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z5848,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2102,Z6776,Z2102,Z2102⟩,⟨Z2886,Z7763,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z239 65),Z4836,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u22 Z1102 22) u30 30),Z6096,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6955 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3073⟩,⟨⟨Z472,Z5040,Z472,Z472⟩,⟨(R u20 Z1399 20),Z6290,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2468,Z7190,Z2468,Z2468⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5617 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1754 100),Z6578,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2678,(R Z7472 u104 104),Z2678,Z2678⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3849,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z922 20),Z5938,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2144,Z6819,Z2144,Z2144⟩,(R u49 Z2932 49)⟩,⟨⟨(R u15 Z318 15),Z4878,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1185 22),Z6156,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2329,Z7026,Z2329,Z2329⟩,(R u108 Z3109 108)⟩,⟨⟨(R Z509 u90 90),(R (R Z5418 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6362 u88 88),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2525 113),(R Z7231 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z694 u30 30),(R (R Z5721 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6632 u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2731 113),(R Z7511 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z979 20),Z5992,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 Z2173 108),Z6882,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R Z2988 u26 26)⟩,⟨⟨Z369,Z4917,Z369,Z369⟩,⟨Z1202,Z6194,Z1202,Z1202⟩,⟨Z2360,Z7080,Z2360,Z2360⟩,(R u127 Z3152 127)⟩,⟨⟨Z567,(R (R Z5518 u26 26) u90 90),Z567,Z567⟩,⟨(R u94 Z1542 94),(R Z6400 u88 88),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2550 49),(R Z7293 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z719,(R (R Z5798 u38 38) u102 102),Z719,Z719⟩,⟨Z1911,Z6713,Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7540 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z5821,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,(R Z6757 u104 104),Z2039,Z2039⟩,⟨Z2859,Z7630,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z207 1),Z4806,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1075 u81 81),Z6040,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2225 108),Z6934,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5021 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z6244,Z1375,Z1375⟩,⟨(R Z2399 u102 102),Z7159,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3214⟩,⟨⟨(R u108 Z606 108),(R (R Z5566 u26 26) u90 90),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1631,Z6536,Z1631,Z1631⟩,⟨(R u113 Z2621 113),(R Z7399 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z791 79),Z5863,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2108 u33 33),Z6792,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7839,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z269 u38 38),Z4856,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1153,Z6106,Z1153,Z1153⟩,⟨Z2300,(R Z6975 u104 104),Z2300,Z2300⟩,(R Z3092 u44 44)⟩,⟨⟨(R Z484 u26 26),(R (R Z5104 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u20 Z1403 20),Z6310,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2479 u44 44),Z7201,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5623 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,Z6592,Z1783,Z1783⟩,⟨(R u100 Z2685 100),(R (R Z7494 u88 88) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5960,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2154,Z6828,Z2154,Z2154⟩,(R u113 Z2947 113)⟩,⟨⟨(R u79 Z334 79),Z4883,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1190,Z6168,Z1190,Z1190⟩,⟨Z2342,Z7036,Z2342,Z2342⟩,(R u108 Z3113 108)⟩,⟨⟨(R u15 Z518 15),(R (R Z5434 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R Z6372 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),Z7253,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u94 Z705 94),Z5736,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6652 u104 104),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2739 113),(R Z7525 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3614⟩⟩,⟨⟨⟨Z141,(R (R Z4737 u26 26) u90 90),Z141,Z141⟩,⟨(R u20 Z983 20),Z6000,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u108 Z2177 108),Z6891,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2992⟩,⟨⟨Z377,(R (R Z4968 u26 26) u90 90),Z377,Z377⟩,⟨Z1273,Z6204,Z1273,Z1273⟩,⟨(R Z2369 u38 38),(R Z7087 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3163 127)⟩,⟨⟨Z579,(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),Z579,Z579⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6428,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2570 113),(R Z7310 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3317⟩,⟨⟨(R u15 Z741 15),(R (R Z5802 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6721,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2806,(R Z7545 u88 88),Z2806,Z2806⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z5829,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6763,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2872,(R Z7670 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4815 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),Z6056,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6945,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5025 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z6260,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7173,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3220⟩,⟨⟨(R u108 Z610 108),(R (R Z5574 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1712,Z6556,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z7405 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z810,Z5882,Z810,Z810⟩,⟨(R Z2131 u97 97),(R Z6797 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z2912⟩,⟨⟨(R Z295 u102 102),(R (R Z4870 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1171,(R Z6116 u88 88),Z1171,Z1171⟩,⟨Z2304,Z7005,Z2304,Z2304⟩,(R Z3097 u44 44)⟩,⟨⟨Z492,Z5144,Z492,Z492⟩,⟨Z1413,Z6340,Z1413,Z1413⟩,⟨(R Z2504 u104 104),(R Z7206 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z660 79),Z5648,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6604 u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2700,(R Z7502 u88 88),Z2700,Z2700⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z971 20),Z5968,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u108 Z2164 108),(R Z6865 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u79 Z343 79),Z4887,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 (R u20 Z1194 20) 22),Z6176,(R u22 (R u20 Z1194 20) 22),(R u22 (R u20 Z1194 20) 22)⟩,⟨Z2347,Z7047,Z2347,Z2347⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z543 79),Z5462,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1481 94),(R Z6380 u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2542 49),(R Z7275 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u94 Z709 94),(R (R Z5790 u38 38) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,⟨Z2750,(R Z7530 u88 88),Z2750,Z2750⟩,Z3619⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4743,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z987 20),Z6008,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2182,(R Z6903 u88 88),Z2182,Z2182⟩,Z3008⟩,⟨⟨(R Z400 u88 88),(R (R Z4974 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6212,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2377,(R Z7092 u88 88),Z2377,Z2377⟩,Z3175⟩,⟨⟨(R Z590 u44 44),(R (R Z5540 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6444,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),(R Z7314 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3324⟩,⟨⟨(R u79 Z745 79),(R (R Z5807 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1978,Z6731,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R (R Z7550 u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z5843,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,Z6770,Z2084,Z2084⟩,⟨Z2880,Z7684,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4823 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1089 22),Z6072,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6950 u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z452 65),Z5032,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,Z6280,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7181 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3224⟩,⟨⟨(R u15 Z621 15),(R (R Z5599 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6564,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2647,(R Z7410 u88 88),Z2647,Z2647⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90),Z5918,(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90),(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90)⟩,⟨Z2136,(R Z6802 u88 88),Z2136,Z2136⟩,(R u49 Z2921 49)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4874 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),Z6136,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,(R Z7018 u104 104),Z2319,Z2319⟩,(R u108 Z3105 108)⟩,⟨⟨Z503,(R (R Z5163 u38 38) u102 102),Z503,Z503⟩,⟨Z1439,(R Z6352 u88 88),Z1439,Z1439⟩,⟨(R u49 Z2514 49),(R Z7211 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3259 127)⟩,⟨⟨Z678,(R (R Z5717 u38 38) u102 102),Z678,Z678⟩,⟨(R u100 Z1798 100),Z6620,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2712 49),(R Z7506 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z975 20),(R Z5976 u88 88),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2169,Z6873,Z2169,Z2169⟩,Z2966⟩,⟨⟨Z353,Z4901,Z353,Z353⟩,⟨(R u22 Z1198 22),Z6182,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2352,Z7058,Z2352,Z2352⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z555 79),Z5489,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z6393 u88 88),Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z7288,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u94 Z714 94),(R (R Z5794 u38 38) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6704,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2781,(R Z7536 u88 88),Z2781,Z2781⟩,Z3635⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4749,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z995 20),Z6020,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2204,Z6913,Z2204,Z2204⟩,(R Z3015 u90 90)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4982 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1287 u81 81),Z6224,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2386,Z7112,Z2386,Z2386⟩,Z3189⟩,⟨⟨(R u108 Z595 108),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6464,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2593,(R Z7319 u88 88),Z2593,Z2593⟩,Z3357⟩,⟨⟨(R u79 Z749 79),(R (R Z5811 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,Z6742,Z1989,Z1989⟩,⟨(R u127 Z2840 127),(R Z7555 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z5818,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),(R Z6750 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7564 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4799 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6032,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 Z2218 108),Z6929,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u1 Z414 1),Z5008,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z6236,Z1369,Z1369⟩,⟨(R Z2396 u102 102),Z7136,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u94 Z3210 94)⟩,⟨⟨Z603,(R (R Z5559 u26 26) u90 90),Z603,Z603⟩,⟨(R Z1628 u30 30),Z6484,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 Z2598 49),(R Z7380 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z5849,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2104 u33 33),Z6777,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2896,Z7765,Z2896,Z2896⟩⟩,⟨⟨Z247,(R (R Z4850 u38 38) u102 102),Z247,Z247⟩,⟨Z1130,Z6100,Z1130,Z1130⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6956 u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3075⟩,⟨⟨Z481,Z5052,Z481,Z481⟩,⟨Z1400,Z6292,Z1400,Z1400⟩,⟨Z2469,(R Z7195 u104 104),Z2469,Z2469⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5619 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6580,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u100 Z2679 100),Z7475,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z5942,Z960,Z960⟩,⟨Z2145,(R Z6822 u104 104),Z2145,Z2145⟩,(R u113 Z2940 113)⟩,⟨⟨(R u15 Z320 15),Z4879,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1186 22),Z6158,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2330,Z7031,Z2330,Z2330⟩,Z3110⟩,⟨⟨(R Z510 u90 90),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1445 u84 84),(R Z6364 u88 88),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2526 113),Z7235,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z695 u30 30),(R (R Z5722 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6638 u104 104),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2732 113),(R Z7522 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z980 20),Z5994,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u108 Z2174 108),Z6883,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z2989 u26 26)⟩,⟨⟨Z371,(R (R Z4952 u26 26) u90 90),Z371,Z371⟩,⟨Z1235,Z6196,Z1235,Z1235⟩,⟨Z2361,(R Z7083 u88 88),Z2361,Z2361⟩,(R u127 Z3153 127)⟩,⟨⟨Z568,(R (R Z5519 u26 26) u90 90),Z568,Z568⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6404,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2551 49),Z7305,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z5799 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z6714,Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7542 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z5822,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,Z6760,Z2040,Z2040⟩,⟨Z2860,Z7646,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z211 1),Z4810,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u22 Z1077 22),(R Z6046 u88 88),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2231,(R Z6939 u104 104),Z2231,Z2231⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5022 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,Z6246,Z1376,Z1376⟩,⟨(R Z2400 u102 102),Z7162,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u94 Z3216 94)⟩,⟨⟨(R u108 Z607 108),(R (R Z5567 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1644 94),Z6540,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2622 113),(R Z7401 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z5866,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2115,(R Z6793 u88 88),Z2115,Z2115⟩,(R (R Z2909 u88 88) u104 104)⟩,⟨⟨Z275,Z4857,Z275,Z275⟩,⟨Z1154,Z6108,Z1154,Z1154⟩,⟨Z2301,Z6980,Z2301,Z2301⟩,(R Z3094 u44 44)⟩,⟨⟨(R Z485 u26 26),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1404,Z6312,Z1404,Z1404⟩,⟨(R u108 Z2492 108),(R Z7202 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z657 79),Z5625,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1785,Z6596,Z1785,Z1785⟩,⟨(R u100 Z2687 100),(R Z7497 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5962,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2155,Z6842,Z2155,Z2155⟩,(R u113 Z2952 113)⟩,⟨⟨(R u79 Z335 79),Z4884,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1191,Z6170,Z1191,Z1191⟩,⟨Z2343,Z7038,Z2343,Z2343⟩,(R u108 Z3114 108)⟩,⟨⟨(R u15 Z519 15),(R (R Z5455 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R (R Z6373 u88 88) u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2534 113),Z7254,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z706,Z5748,Z706,Z706⟩,⟨(R u100 Z1860 100),Z6660,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2743 113),(R Z7527 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩⟩,⟨⟨⟨Z146,Z4738,Z146,Z146⟩,⟨(R u20 Z984 20),(R Z6002 u104 104),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u108 Z2178 108),Z6899,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2997⟩,⟨⟨Z378,(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),Z378,Z378⟩,⟨Z1274,(R Z6206 u104 104),Z1274,Z1274⟩,⟨(R Z2370 u38 38),(R (R Z7088 u88 88) u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z587 u44 44),(R (R Z5535 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6436,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2571 113),(R Z7311 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3318⟩,⟨⟨(R u79 Z742 79),(R (R Z5803 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6723,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z7546 u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z5830,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6765 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2873,(R Z7671 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),Z6062,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6946 u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5026 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,Z6264,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7174 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u108 Z611 108),(R (R Z5577 u26 26) u90 90),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6558,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z7407 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z5886,Z864,Z864⟩,⟨(R Z2133 u97 97),(R Z6798 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u49 Z2914 49)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4871 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1174,Z6120,Z1174,Z1174⟩,⟨Z2312,Z7006,Z2312,Z2312⟩,Z3099⟩,⟨⟨Z496,(R (R Z5158 u38 38) u102 102),Z496,Z496⟩,⟨(R u20 Z1414 20),Z6344,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2509 49),(R Z7207 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z669,(R (R Z5672 u38 38) u102 102),Z669,Z669⟩,⟨(R (R Z1789 u33 33) u36 36),Z6608,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2701 49),(R Z7503 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z972 20),Z5970,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u108 Z2165 108),(R Z6866 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u79 Z344 79),Z4891,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z6177 u88 88),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨Z2348,Z7049,Z2348,Z2348⟩,Z3119⟩,⟨⟨(R u79 Z544 79),(R (R Z5473 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1482 94),(R Z6388 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2543 49),(R Z7276 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u94 Z711 94),(R (R Z5791 u38 38) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1885,Z6692,Z1885,Z1885⟩,⟨Z2753,(R (R Z7532 u88 88) u104 104),Z2753,Z2753⟩,Z3620⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4744,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z988 20),Z6014,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2187,Z6905,Z2187,Z2187⟩,Z3012⟩,⟨⟨(R Z401 u104 104),(R (R Z4975 u26 26) u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6218,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2378,(R Z7093 u88 88),Z2378,Z2378⟩,Z3177⟩,⟨⟨(R Z591 u44 44),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6448,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7316 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3326⟩,⟨⟨(R u79 Z746 79),(R (R Z5808 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1980,Z6732,Z1980,Z1980⟩,⟨Z2829,(R (R Z7551 u88 88) u104 104),Z2829,Z2829⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3761,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z768 15),Z5844,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2095,Z6771,Z2095,Z2095⟩,⟨Z2882,Z7685,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z233 65),Z4827,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1092 22),Z6080,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6951 u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u127 Z3063 127)⟩,⟨⟨Z455,Z5034,Z455,Z455⟩,⟨Z1392,Z6282,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7184,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z622 15),Z5600,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6568,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u20 Z2656 20),Z7432,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z914 u81 81) u84 84) u90 90),Z5922,(R (R (R Z914 u81 81) u84 84) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90)⟩,⟨Z2141,(R Z6803 u88 88),Z2141,Z2141⟩,(R u49 Z2926 49)⟩,⟨⟨(R u15 Z308 15),(R (R Z4875 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z6140,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2326,(R Z7019 u104 104),Z2326,Z2326⟩,Z3106⟩,⟨⟨(R Z506 u90 90),(R (R Z5164 u38 38) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6353 u88 88),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2515 49),(R Z7212 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3260 127)⟩,⟨⟨Z682,(R (R Z5718 u38 38) u102 102),Z682,Z682⟩,⟨(R Z1817 u97 97),Z6624,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2713 49),(R Z7508 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z976 20),Z5982,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2170,Z6878,Z2170,Z2170⟩,Z2976⟩,⟨⟨Z360,Z4902,Z360,Z360⟩,⟨(R u20 Z1199 20),Z6184,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2354,Z7062,Z2354,Z2354⟩,(R u63 Z3138 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5510 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1529 94),(R Z6394 u88 88),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2547 49),Z7290,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z715,(R (R Z5795 u38 38) u102 102),Z715,Z715⟩,⟨(R (R Z1893 u33 33) u38 38),Z6706,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2790,(R Z7537 u88 88),Z2790,Z2790⟩,Z3637⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4754 u26 26) u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1023,Z6022,Z1023,Z1023⟩,⟨(R Z2210 u44 44),Z6914,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3016 u90 90)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4983,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1341,Z6226,Z1341,Z1341⟩,⟨Z2387,Z7114,Z2387,Z2387⟩,Z3191⟩,⟨⟨Z599,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z599,Z599⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6468 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z7336 u104 104),Z2594,Z2594⟩,Z3359⟩,⟨⟨(R u79 Z750 79),(R (R Z5812 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,Z6745,Z1990,Z1990⟩,⟨(R u127 Z2841 127),(R Z7556 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z5819,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2028 u104 104),Z6752,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R Z7565 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4802,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6034,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 Z2223 108),Z6930,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3030 63)⟩,⟨⟨(R u1 Z415 1),Z5009,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z6238 u88 88),Z1370,Z1370⟩,⟨Z2397,(R Z7155 u104 104),Z2397,Z2397⟩,(R u94 Z3212 94)⟩,⟨⟨(R u108 Z604 108),(R (R Z5562 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1629 u30 30),Z6488,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2606 49),Z7387,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z5851,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2105 u33 33),(R Z6779 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2906 u104 104),Z7767,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u22 Z255 22),Z4852,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1139,Z6102,Z1139,Z1139⟩,⟨(R u108 Z2291 108),(R Z6957 u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3082⟩,⟨⟨(R Z482 u26 26),Z5054,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1401,(R Z6294 u88 88),Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z7199,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5620 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z6586,Z1765,Z1765⟩,⟨(R u100 Z2681 100),Z7486,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,Z5954,Z961,Z961⟩,⟨Z2146,Z6823,Z2146,Z2146⟩,(R u113 Z2943 113)⟩,⟨⟨(R u79 Z328 79),Z4880,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u20 Z1187 20),Z6160,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2338,Z7033,Z2338,Z2338⟩,(R u108 Z3111 108)⟩,⟨⟨(R Z511 u90 90),(R (R Z5424 u26 26) u90 90),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6368 u88 88),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2527 113),Z7236,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z702,(R (R Z5723 u38 38) u102 102),Z702,Z702⟩,⟨(R u100 Z1854 100),(R Z6640 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2733 113),(R Z7523 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z981 20),Z5996,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u108 Z2175 108),Z6884,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z2990 u26 26)⟩,⟨⟨Z372,Z4955,Z372,Z372⟩,⟨(R (R Z1259 u17 17) u26 26),Z6200,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2364,(R Z7085 u88 88),Z2364,Z2364⟩,(R u127 Z3154 127)⟩,⟨⟨Z576,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z576,Z576⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6416,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2568 113),(R Z7307 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5800 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6717 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7543 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3741,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z761 15),Z5824,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2050,Z6761,Z2050,Z2050⟩,⟨Z2862,Z7648,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z212 1),Z4811,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u22 Z1079 22),(R Z6048 u88 88),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2241,Z6943,Z2241,Z2241⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5023 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,Z6248,Z1377,Z1377⟩,⟨Z2401,Z7169,Z2401,Z2401⟩,(R u94 Z3218 94)⟩,⟨⟨Z608,(R (R Z5568 u26 26) u90 90),Z608,Z608⟩,⟨(R u94 Z1645 94),(R Z6544 u104 104),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2624 113),(R Z7402 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z5869,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2121,(R Z6794 u88 88),Z2121,Z2121⟩,(R (R Z2910 u88 88) u104 104)⟩,⟨⟨Z284,(R (R Z4868 u38 38) u102 102),Z284,Z284⟩,⟨Z1167,Z6112,Z1167,Z1167⟩,⟨Z2302,Z6997,Z2302,Z2302⟩,(R Z3095 u44 44)⟩,⟨⟨Z486,(R (R Z5111 u26 26) u90 90),Z486,Z486⟩,⟨(R u20 Z1411 20),Z6328,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u108 Z2493 108),(R Z7203 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z658 79),Z5630,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6600,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u100 Z2690 100),(R Z7498 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5964,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2156,Z6847,Z2156,Z2156⟩,(R u113 Z2953 113)⟩,⟨⟨(R u79 Z340 79),Z4885,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,Z6172,Z1192,Z1192⟩,⟨Z2344,(R Z7039 u88 88),Z2344,Z2344⟩,Z3115⟩,⟨⟨(R u15 Z531 15),Z5457,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1479 94),(R (R Z6374 u88 88) u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7255,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u94 Z707 94),Z5750,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6664,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2744 113),(R Z7528 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4740,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z985 20),(R Z6004 u104 104),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2179,Z6901,Z2179,Z2179⟩,Z3002⟩,⟨⟨Z380,(R (R Z4972 u26 26) u90 90),Z380,Z380⟩,⟨Z1277,(R Z6208 u104 104),Z1277,Z1277⟩,⟨(R Z2373 u38 38),(R Z7089 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z5538 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6438,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2572 113),(R Z7312 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3319⟩,⟨⟨(R u79 Z743 79),(R (R Z5804 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1923 u97 97),Z6727,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2815 63),(R (R Z7548 u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z5833,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6767,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2875,Z7674,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4819 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1086 22),Z6064,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6947 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5027 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R Z6268 u104 104),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7176,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u94 Z3222 94)⟩,⟨⟨Z612,(R (R Z5578 u26 26) u90 90),Z612,Z612⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6560,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2635 113),(R Z7408 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 (R u20 Z877 20) 22),Z5890,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R Z2134 u97 97),(R (R Z6799 u88 88) u104 104),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u49 Z2917 49)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4872 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z6124,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2313,Z7012,Z2313,Z2313⟩,(R u108 Z3100 108)⟩,⟨⟨Z498,(R (R Z5160 u38 38) u102 102),Z498,Z498⟩,⟨Z1426,Z6348,Z1426,Z1426⟩,⟨(R u49 Z2510 49),(R (R Z7208 u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3257 127)⟩,⟨⟨Z671,(R (R Z5674 u38 38) u102 102),Z671,Z671⟩,⟨(R u100 Z1796 100),Z6616,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),(R Z7504 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z973 20),Z5972,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z2166 108),(R Z6868 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2961⟩,⟨⟨(R u79 Z346 79),Z4895,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1196 22),(R Z6178 u88 88),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2349,Z7051,Z2349,Z2349⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z5475 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1483 94),(R Z6390 u88 88),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2544 49),Z7279,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z712,(R (R Z5792 u38 38) u102 102),Z712,Z712⟩,⟨Z1886,Z6696,Z1886,Z1886⟩,⟨(R u22 Z2768 22),(R Z7533 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3632⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4747,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z989 20),Z6016,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2189,Z6907,Z2189,Z2189⟩,(R Z3013 u90 90)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4976 u26 26) u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6220,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2381,(R Z7094 u88 88),Z2381,Z2381⟩,Z3182⟩,⟨⟨Z593,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z593,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6456,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),(R Z7317 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3327⟩,⟨⟨(R u79 Z747 79),(R (R Z5809 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1983,(R Z6734 u88 88),Z1983,Z1983⟩,⟨(R u127 Z2834 127),(R Z7553 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R u79 Z785 79),Z5846,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2096,(R Z6772 u104 104),Z2096,Z2096⟩,⟨Z2884,Z7755,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4829 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1095 22),Z6088,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6952 u88 88) u104 104),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3068⟩,⟨⟨Z459,Z5038,Z459,Z459⟩,⟨Z1393,Z6284,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7185,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z633 15),Z5601,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1752 100),Z6572,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u20 Z2665 20),Z7458,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R Z5926 u104 104),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨Z2142,(R Z6804 u88 88),Z2142,Z2142⟩,(R u49 Z2929 49)⟩,⟨⟨(R u15 Z309 15),Z4876,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R Z6144 u104 104),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨Z2327,(R Z7020 u104 104),Z2327,Z2327⟩,(R u108 Z3107 108)⟩,⟨⟨Z507,Z5166,Z507,Z507⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6354 u88 88),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2518 49),(R Z7213 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3261 127)⟩,⟨⟨Z684,(R (R Z5719 u38 38) u102 102),Z684,Z684⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6628,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2719 49),(R Z7509 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z977 20),Z5984,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2171,Z6880,Z2171,Z2171⟩,Z2977⟩,⟨⟨Z365,(R (R Z4907 u26 26) u90 90),Z365,Z365⟩,⟨(R u20 Z1200 20),Z6186,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2355,Z7067,Z2355,Z2355⟩,(R u63 Z3140 63)⟩,⟨⟨Z562,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z562,Z562⟩,⟨(R u94 Z1530 94),(R Z6396 u88 88),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2548 49),Z7291,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u94 Z716 94),(R (R Z5796 u38 38) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6708,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2800 u102 102),(R Z7538 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4759 u38 38) u102 102),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u22 Z1025 22),Z6024,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2212 u44 44),Z6915,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3017 u90 90)⟩,⟨⟨Z406,Z4987,Z406,Z406⟩,⟨Z1343,Z6228,Z1343,Z1343⟩,⟨Z2390,Z7117,Z2390,Z2390⟩,Z3194⟩,⟨⟨(R u108 Z600 108),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6472,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),Z7340,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3380⟩,⟨⟨(R u79 Z751 79),(R (R Z5813 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2001,Z6747,Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R Z7561 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z5820,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2038,Z6754,Z2038,Z2038⟩,⟨Z2855,(R Z7566 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4804 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6036,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 Z2224 108),(R Z6932 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3035 63)⟩,⟨⟨(R u1 Z426 1),Z5011,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z6240 u88 88),Z1371,Z1371⟩,⟨(R Z2398 u102 102),(R Z7156 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u94 Z3213 94)⟩,⟨⟨Z605,(R (R Z5563 u26 26) u90 90),Z605,Z605⟩,⟨(R Z1630 u30 30),Z6492,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2610 49),(R Z7398 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z5853,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2107 u33 33),Z6791,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2907 u88 88),Z7768,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u22 Z261 22),Z4855,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1148,Z6104,Z1148,Z1148⟩,⟨Z2295,(R Z6958 u88 88),Z2295,Z2295⟩,Z3086⟩,⟨⟨(R Z483 u26 26),(R (R Z5102 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u20 Z1402 20),(R Z6296 u88 88),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2478,Z7200,Z2478,Z2478⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5622 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,Z6588,Z1782,Z1782⟩,⟨Z2684,(R Z7489 u88 88),Z2684,Z2684⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R (R Z964 u81 81) u84 84),Z5956,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2153,Z6826,Z2153,Z2153⟩,(R u113 Z2946 113)⟩,⟨⟨(R u79 Z331 79),Z4881,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1188 20),Z6164,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2340,Z7034,Z2340,Z2340⟩,Z3112⟩,⟨⟨Z512,(R (R Z5428 u26 26) u90 90),Z512,Z512⟩,⟨Z1447,(R Z6370 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z7251,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u94 Z703 94),Z5730,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6644 u104 104),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2738 113),(R (R Z7524 u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z982 20),Z5998,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u108 Z2176 108),(R Z6887 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z2991 u26 26)⟩,⟨⟨Z374,(R (R Z4966 u26 26) u90 90),Z374,Z374⟩,⟨(R (R Z1260 u17 17) u26 26),Z6202,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2367,(R Z7086 u88 88),Z2367,Z2367⟩,(R u127 Z3162 127)⟩,⟨⟨Z577,(R (R Z5525 u26 26) u90 90),Z577,Z577⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6424 u104 104),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2569 113),(R Z7308 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z5801 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6719,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7544 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z5828,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6762,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2871,Z7651,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4813 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1080 22),Z6052,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6944,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5024 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z6256,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7170,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u94 Z3219 94)⟩,⟨⟨(R u108 Z609 108),(R (R Z5569 u26 26) u90 90),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1657 u88 88),Z6548,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z5870,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2130 u97 97),(R Z6796 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R Z2911 u88 88) u104 104)⟩,⟨⟨(R Z294 u86 86),(R (R Z4869 u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1168,(R Z6114 u88 88),Z1168,Z1168⟩,⟨Z2303,Z7000,Z2303,Z2303⟩,(R Z3096 u44 44)⟩,⟨⟨Z489,(R (R Z5112 u26 26) u90 90),Z489,Z489⟩,⟨(R u20 Z1412 20),Z6336,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u108 Z2499 108),(R Z7205 u88 88),(R u108 Z2499 108),(R u108 Z2499 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z659 79),Z5636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6602 u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2695 u84 84),(R Z7499 u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z969 u81 81),Z5966,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2163 108),(R Z6856 u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u79 Z341 79),Z4886,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 (R u20 Z1193 20) 22),Z6174,(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨Z2345,Z7043,Z2345,Z2345⟩,(R u108 Z3116 108)⟩,⟨⟨(R u79 Z539 79),Z5461,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1480 94),(R Z6378 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2541,Z7256,Z2541,Z2541⟩,(R u63 Z3272 63)⟩,⟨⟨Z708,(R (R Z5789 u38 38) u102 102),Z708,Z708⟩,⟨(R (R u100 Z1867 100) u104 104),Z6668,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2745 113),(R Z7529 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4742 u38 38) u102 102),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z986 20),Z6006,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2181,Z6902,Z2181,Z2181⟩,Z3003⟩,⟨⟨Z390,(R (R Z4973 u26 26) u90 90),Z390,Z390⟩,⟨Z1280,Z6210,Z1280,Z1280⟩,⟨(R Z2374 u38 38),(R Z7091 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z589 u44 44),(R (R Z5539 u26 26) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1553,Z6440,Z1553,Z1553⟩,⟨(R u113 Z2573 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3320⟩,⟨⟨(R u79 Z744 79),(R (R Z5805 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z6729,Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R (R Z7549 u88 88) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),Z5835,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,Z6769,Z2083,Z2083⟩,⟨Z2878,Z7677,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4822 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1088 22),Z6068,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 Z2278 108),(R Z6949 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z450 65),Z5029,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,Z6272,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7178,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u94 Z3223 94)⟩,⟨⟨Z618,(R (R Z5581 u26 26) u90 90),Z618,Z618⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6562,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R Z7409 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z911 u81 81) u84 84) u86 86) u90 90),(R Z5898 u88 88),(R (R (R (R Z911 u81 81) u84 84) u86 86) u90 90),(R (R (R (R Z911 u81 81) u84 84) u86 86) u90 90)⟩,⟨(R Z2135 u97 97),(R Z6800 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u49 Z2920 49)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4873 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),Z6132,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,Z7013,Z2318,Z2318⟩,Z3101⟩,⟨⟨Z500,(R (R Z5161 u38 38) u102 102),Z500,Z500⟩,⟨Z1427,(R Z6350 u88 88),Z1427,Z1427⟩,⟨(R u49 Z2511 49),(R Z7209 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3258 127)⟩,⟨⟨Z676,Z5688,Z676,Z676⟩,⟨(R u100 Z1797 100),Z6618,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),(R (R Z7505 u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z974 20),(R Z5974 u88 88),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2168,Z6870,Z2168,Z2168⟩,Z2965⟩,⟨⟨Z349,Z4899,Z349,Z349⟩,⟨(R u22 Z1197 22),(R Z6180 u88 88),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2351,(R Z7054 u88 88),Z2351,Z2351⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5477 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R Z6392 u88 88),Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z7287,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u94 Z713 94),(R (R Z5793 u38 38) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1891,Z6700,Z1891,Z1891⟩,⟨(R Z2774 u38 38),(R Z7535 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4748,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z990 20),Z6018,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2203,(R Z6910 u104 104),Z2203,Z2203⟩,(R Z3014 u90 90)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4977 u26 26) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6222,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2384,Z7108,Z2384,Z2384⟩,Z3188⟩,⟨⟨Z594,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z594,Z594⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6460,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),(R Z7318 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3352⟩,⟨⟨(R u79 Z748 79),(R (R Z5810 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1984,Z6738,Z1984,Z1984⟩,⟨(R u127 Z2837 127),(R Z7554 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z5847,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2099,Z6775,Z2099,Z2099⟩,⟨Z2885,Z7758,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z238 65),Z4831,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u22 Z1100 22) u30 30),Z6092,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6953 u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3071⟩,⟨⟨Z460,Z5039,Z460,Z460⟩,⟨Z1394,Z6288,Z1394,Z1394⟩,⟨Z2454,(R Z7188 u88 88),Z2454,Z2454⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z634 15),Z5604,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1753 100),(R Z6576 u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2668 u36 36),Z7465,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5930,Z917,Z917⟩,⟨Z2143,(R Z6805 u88 88),Z2143,Z2143⟩,(R u49 Z2930 49)⟩,⟨⟨(R u15 Z315 15),Z4877,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1184 22),Z6148,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2328,Z7023,Z2328,Z2328⟩,Z3108⟩,⟨⟨(R Z508 u90 90),Z5173,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R Z1443 u90 90),(R Z6356 u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7214 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3262 127)⟩,⟨⟨Z689,(R (R Z5720 u38 38) u102 102),Z689,Z689⟩,⟨(R u100 Z1848 100),(R Z6630 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2727 113),(R Z7510 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z978 20),Z5990,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2172,Z6881,Z2172,Z2172⟩,Z2986⟩,⟨⟨Z366,Z4910,Z366,Z366⟩,⟨(R u20 Z1201 20),Z6188,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2358,(R Z7068 u88 88),Z2358,Z2358⟩,(R u127 Z3151 127)⟩,⟨⟨Z565,(R (R Z5514 u26 26) u90 90),Z565,Z565⟩,⟨(R u94 Z1536 94),(R Z6398 u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2549 49),Z7292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u94 Z717 94),(R (R Z5797 u38 38) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6712,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2801 u86 86),(R (R Z7539 u88 88) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3641⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4761,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1063,Z6026,Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z6916,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3018⟩,⟨⟨(R u1 Z408 1),(R (R Z5003 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,Z6230,Z1363,Z1363⟩,⟨Z2393,Z7131,Z2393,Z2393⟩,(R Z3201 u30 30)⟩,⟨⟨(R u108 Z601 108),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6480,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z7356,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3395⟩,⟨⟨(R u79 Z752 79),(R (R Z5814 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2024 u104 104),Z6748,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7562 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29107 ok29107)
