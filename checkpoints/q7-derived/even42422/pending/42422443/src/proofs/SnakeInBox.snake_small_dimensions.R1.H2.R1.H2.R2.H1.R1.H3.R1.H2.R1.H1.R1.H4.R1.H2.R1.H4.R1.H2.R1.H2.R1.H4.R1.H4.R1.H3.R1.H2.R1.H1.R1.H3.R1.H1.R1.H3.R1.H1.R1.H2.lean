import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150666019036560490540) (lf 57349) (lf 57349)) (node (lf 8781505959233624260750) (lf 945864786217418822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450695248) (lf 1098976173398310960) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3293453)) (node (node (lf 95118293049477) (lf 138552693194836) (lf 95118293049477) (lf 95118293049477)) (node (lf 8389107741) (lf 76969572433932) (lf 8389107741) (lf 8389107741)) (node (lf 1117024664621465828) (lf 990899676335603768) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359063)) (node (node (lf 51129237020685) (lf 122609505796116) (lf 51129237020685) (lf 51129237020685)) (node (lf 8781650092566125297862) (lf 909830483788398612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846315731) (lf 8855220860888101011472)) (node (node (lf 57727649128485) (lf 105015306240048) (lf 57727649128485) (lf 57727649128485)) (node (lf 12618104422856248573974) (lf 882808885621522468) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072701) (lf 7895990182247599030312))) (node (node (node (lf 4630618117) (lf 8855392014166615818286) (lf 4630618117) (lf 4630618117)) (node (lf 1378164161762451474) (lf 1044957723055947856) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1925349) (lf 1044938474622779440) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 13892706443) (lf 8265123246295321624660) (lf 13892706443) (lf 13892706443)) (node (lf 1441222253529727008) (lf 846753703007846412) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1126030764498567338) (lf 1098999263142838328) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342691)) (node (node (lf 221199) (lf 14965669924) (lf 221199) (lf 221199)) (node (lf 12396716473473078771728) (lf 1098989367538040852) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 9298276040563618513108) (lf 116557896908816)) (node (node (lf 129205167038635) (lf 105015306289202) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794139) (lf 990906273405468708) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124) (lf 113260972589096))) (node (node (node (lf 1384583) (lf 1835104) (lf 1384583) (lf 1384583)) (node (lf 135252682399922) (lf 127558314983528) (lf 135252682399922) (lf 135252682399922)) (node (lf 6778560549) (lf 1098989367538040880) (lf 6778560549) (lf 6778560549)) (lf 3211577)) (node (node (lf 114358941237388) (lf 105012756152332) (lf 114358941237388) (lf 114358941237388)) (node (lf 117661570228358) (lf 134148203511828) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040943823) (lf 9002947964452679057476) (lf 16040943823) (lf 16040943823)) (lf 3375481)) (node (node (lf 1315106069726691365) (lf 12818677796) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 12470512453668972421138) (lf 936839987327189028) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16577650871) (lf 8043555121041219354652)) (node (node (lf 33538124898317) (lf 1099000916571226162) (lf 33538124898317) (lf 33538124898317)) (node (lf 53332555817045) (lf 891803990382542886) (lf 53332555817045) (lf 53332555817045)) (lf 2056383) (lf 8855220876281263800364))) (node (node (node (lf 13624270987) (lf 113261912113206) (lf 13624270987) (lf 13624270987)) (node (lf 138001394393243) (lf 882782497342259212) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577781927) (lf 9002893911361545863218) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 1269787) (lf 1099000914021089292) (lf 1269787) (lf 1269787)) (node (lf 129207314800843) (lf 120952453464084) (lf 129207314800843) (lf 129207314800843)) (lf 132507124957392) (lf 92368640737296)) (node (node (lf 100617059360903) (lf 1098983323579875366) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158341) (lf 111055640854564) (lf 64327135158341) (lf 64327135158341)) (lf 16712114409) (lf 94569274638376)) (node (node (lf 103365704237196) (lf 1098983325056270396) (lf 103365704237196) (lf 103365704237196)) (node (lf 139103322218653) (lf 93465736511530) (lf 139103322218653) (lf 139103322218653)) (lf 1056881) (lf 113261241024556)))) (node (node (node (node (lf 155659) (lf 113261375242286) (lf 155659) (lf 155659)) (node (lf 7583703087) (lf 1044957722384859206) (lf 7583703087) (lf 7583703087)) (node (lf 12987084341976450596896) (lf 111055640920112) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522833)) (node (node (lf 774704907479523466) (lf 123159932829786) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 139100906021021) (lf 936825693676109836) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117024664621449384) (lf 936857579513495608) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3391835)) (node (node (lf 103914386186381) (lf 122610311200788) (lf 103914386186381) (lf 103914386186381)) (node (lf 8781650092016033906830) (lf 1044938474622779412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157) (lf 113259361976336)) (node (node (lf 15570641062) (lf 122608700391472) (lf 15570641062) (lf 15570641062)) (node (lf 1108007568553951430) (lf 1044938474622779428) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 68727329235005) (lf 102265856147496))) (node (node (node (lf 1155205) (lf 117659958689846) (lf 1155205) (lf 1155205)) (node (lf 133603213598867) (lf 1044950575089516626) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990891) (lf 909834881834975280) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 7600842263877932630150) (lf 107764958093380) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 5704818693) (lf 891789699281633292) (lf 5704818693) (lf 5704818693)) (node (lf 13429734148749317144620) (lf 7748515319844572790844) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309933)) (node (node (lf 1564827) (lf 107764957872164) (lf 1564827) (lf 1564827)) (node (lf 132506252353681) (lf 990907372917112852) (lf 132506252353681) (lf 132506252353681)) (lf 1135041812513980628) (lf 131951059927056)) (node (node (lf 837765199746654346) (lf 1004411580500721714) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510733439179) (lf 1098993765584617508) (lf 121510733439179) (lf 121510733439179)) (lf 1056887) (lf 123156577386536))) (node (node (node (lf 92368641507460) (lf 116562057658446) (lf 92368641507460) (lf 92368641507460)) (node (lf 8120639543) (lf 134155384815724) (lf 8120639543) (lf 8120639543)) (node (lf 134155989721284) (lf 114356457701424) (lf 134155989721284) (lf 134155989721284)) (lf 3391803)) (node (node (lf 5570453523) (lf 1004411577950584844) (lf 5570453523) (lf 5570453523)) (node (lf 5436399685) (lf 945847186716147732) (lf 5436399685) (lf 5436399685)) (node (lf 16040714415) (lf 9003002007648207601732) (lf 16040714415) (lf 16040714415)) (lf 3539321)) (node (node (lf 1368103) (lf 105014500917286) (lf 1368103) (lf 1368103)) (node (lf 120410819158163) (lf 93462246801444) (lf 120410819158163) (lf 120410819158163)) (lf 66528306077753) (lf 102265050841116)) (node (node (lf 26941055082509) (lf 111063492804664) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133398294557) (lf 7748515307749944885286) (lf 51133398294557) (lf 51133398294557)) (lf 1958111) (lf 113261241024556))) (node (node (node (lf 1155085) (lf 116560715481146) (lf 1155085) (lf 1155085)) (node (lf 138001260044443) (lf 1044912086343516172) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274537) (lf 9002956961756329164850) (lf 7047274537) (lf 7047274537)) (lf 3375433)) (node (node (lf 10537361547) (lf 105014769303572) (lf 10537361547) (lf 10537361547)) (node (lf 128656686538890) (lf 846774590507466772) (lf 128656686538890) (lf 128656686538890)) (lf 1990771) (lf 9150341744470226436112)) (node (node (lf 1035927981531660455) (lf 105014769418282) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132995510293) (lf 127550328537124) (lf 51132995510293) (lf 51132995510293)) (lf 8389615675) (lf 7600833269868454576168)) (node (node (lf 25841409253391) (lf 1004417079266902084) (lf 25841409253391) (lf 25841409253391)) (node (lf 1135030266232520860) (lf 882798990016839722) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050849) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 131953073193006) (lf 1204357) (lf 1204357)) (node (lf 7583703085) (lf 1099000917913403462) (lf 7583703085) (lf 7583703085)) (node (lf 843877) (lf 127550328602672) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 3154255887) (lf 136354475212896) (lf 3154255887) (lf 3154255887)) (node (lf 138551150198940) (lf 1098955282677366796) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 990906273405468728) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 103364630364300) (lf 14966161428) (lf 103364630364300) (lf 103364630364300)) (node (lf 5436465169) (lf 945863679390810132) (lf 5436465169) (lf 5436465169)) (lf 13724936101522781798484) (lf 123154966773776)) (node (node (lf 58827831894059) (lf 115461539381296) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711950551) (lf 945863679390810148) (lf 16711950551) (lf 16711950551)) (lf 139105067245757) (lf 117659019165736))) (node (node (node (lf 4765048839) (lf 116560715481146) (lf 4765048839) (lf 4765048839)) (node (lf 133053390676114) (lf 1099000918718709842) (lf 133053390676114) (lf 133053390676114)) (node (lf 7852597349) (lf 1044942872669356080) (lf 7852597349) (lf 7852597349)) (lf 3211569)) (node (node (lf 44533509398541) (lf 122604942032908) (lf 44533509398541) (lf 44533509398541)) (node (lf 15302434948) (lf 1044912086612508684) (lf 15302434948) (lf 15302434948)) (node (lf 1957999) (lf 909830486070214716) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 122058542629006) (lf 122609103093796) (lf 122058542629006) (lf 122058542629006)) (node (lf 1080987069898670224) (lf 1098999263142838292) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986667575) (lf 8855391997673941401616)) (node (node (lf 1053944579064422538) (lf 1004418177570586674) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003407855771) (lf 801731996492890150) (lf 138003407855771) (lf 138003407855771)) (lf 2105595) (lf 8265069178910537269288))) (node (node (node (lf 5033271307) (lf 138552290541646) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 882782497342128140) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 115455969345584) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 115460667555987) (lf 1004418175020449804) (lf 115460667555987) (lf 115460667555987)) (node (lf 1477237857751449668) (lf 1098971775351734292) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 62129722695729) (lf 8117513257211776352326) (lf 62129722695729) (lf 62129722695729)) (lf 3416479)) (node (node (lf 10847144912193109426215) (lf 1004410480183771174) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 981902380739747986) (lf 936842186350477348) (lf 981902380739747986) (lf 981902380739747986)) (lf 13872496543863466164280) (lf 117658213859356)) (node (node (lf 59926672416781) (lf 12818677816) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725987057693) (lf 8560226090190170095654) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577) (lf 123156845821996))) (node (node (node (lf 9887652997285959254020) (lf 131955220676686) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9224227823600260169882) (lf 765688906225369100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487820840) (lf 891816085010481208) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244363)) (node (node (lf 14698111123) (lf 12818251796) (lf 14698111123) (lf 14698111123)) (node (lf 44535523139655) (lf 107756703383572) (lf 44535523139655) (lf 44535523139655)) (lf 8255332403) (lf 94567664025616)) (node (node (lf 1384489) (lf 1004411579963850794) (lf 1384489) (lf 1384489)) (node (lf 14295916741) (lf 103358120001572) (lf 14295916741) (lf 14295916741)) (lf 16980599003) (lf 8264916056523206393896)) (node (node (lf 96218744414351) (lf 1044942878508122180) (lf 96218744414351) (lf 96218744414351)) (node (lf 778327) (lf 882798992701292586) (lf 778327) (lf 778327)) (lf 3195139) (lf 8265069181109560524844)))) (node (node (node (node (lf 80273610948740) (lf 116559910174766) (lf 80273610948740) (lf 80273610948740)) (node (lf 91882494582086001678942224) (lf 1099000918181838922) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 942183) (lf 891816085010481200) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 9731956871) (lf 138555109113976) (lf 9731956871) (lf 9731956871)) (node (lf 1564855) (lf 990868890009927692) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 1044950569250865208) (lf 16040943787) (lf 16040943787)) (lf 3162467)) (node (node (lf 120958896808076) (lf 122606686879780) (lf 120958896808076) (lf 120958896808076)) (node (lf 7584096337) (lf 1098986069003108372) (lf 7584096337) (lf 7584096337)) (lf 139104933028069) (lf 7822239221555506102288)) (node (node (lf 102816082665643) (lf 12818677808) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843413) (lf 1098986069003108388) (lf 1843413) (lf 1843413)) (lf 141304224522429) (lf 138549740404776))) (node (node (node (lf 11208351879) (lf 1687630) (lf 11208351879) (lf 11208351879)) (node (lf 30239992635415) (lf 122610311331932) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693637) (lf 990900775847247920) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 9731956877) (lf 105012756086796) (lf 9731956877) (lf 9731956877)) (node (lf 127008023109831) (lf 103358119837716) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 9002956967253887303740) (lf 16175194347) (lf 16175194347)) (lf 3277173)) (node (node (lf 270353) (lf 122609640030244) (lf 270353) (lf 270353)) (node (lf 63228026216531) (lf 801731996492808228) (lf 63228026216531) (lf 63228026216531)) (lf 16577880279) (lf 92369446043676)) (node (node (lf 59926672416811) (lf 1044957721042681906) (lf 59926672416811) (lf 59926672416811)) (node (lf 9224371956933029675162) (lf 1044926379994775590) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105535) (lf 8855446054063609479208))) (node (node (node (lf 10403029131) (lf 123159664394326) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648923) (lf 765688905285795852) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257831) (lf 1098999263142838320) (lf 15638257831) (lf 15638257831)) (lf 3506497)) (node (node (lf 1243039678052057092) (lf 1044957718492545036) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 50033081278475) (lf 108856349163540) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507192074449) (lf 9003056057440805912656) (lf 132507192074449) (lf 132507192074449)) (lf 85771570872336)) (node (node (lf 96218610196615) (lf 945860936248999974) (lf 96218610196615) (lf 96218610196615)) (node (lf 1744981) (lf 3758489636) (lf 1744981) (lf 1744981)) (lf 16712130805) (lf 119857237147676)) (node (node (lf 59927477723149) (lf 945860937725395004) (lf 59927477723149) (lf 59927477723149)) (node (lf 139103053766869) (lf 882798990016774186) (lf 139103053766869) (lf 139103053766869)) (lf 8658034801) (lf 7600878308063751618604))) (node (node (node (lf 95118293049483) (lf 119860995244116) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389107771) (lf 7674611223571009454092) (lf 8389107771) (lf 8389107771)) (node (lf 136905372803301) (lf 1098981670956531768) (lf 136905372803301) (lf 136905372803301)) (lf 3490127)) (node (node (lf 8043618171440365453450) (lf 108864469516308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114912858267791) (lf 127550328602644) (lf 114912858267791) (lf 114912858267791)) (lf 16443662547) (lf 8855211853688846254096)) (node (node (lf 31339370061863) (lf 1044940128319766570) (lf 31339370061863) (lf 31339370061863)) (node (lf 16443416773) (lf 114354578456612) (lf 16443416773) (lf 16443416773)) (lf 16846250203) (lf 95668786282536)) (node (node (lf 855780147877691534) (lf 1099000917779185732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827031) (lf 97860293378096) (lf 1827031) (lf 1827031)) (lf 3293443) (lf 8265123224305089069100))))) (node (node (node (node (node (lf 90117) (lf 100067235512366) (lf 90117) (lf 90117)) (node (lf 3288719405) (lf 1004418178912763974) (lf 3288719405) (lf 3288719405)) (node (lf 12986944728738600452128) (lf 103358120001584) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326221)) (node (node (lf 6346382602072256233604) (lf 123159664394326) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11658900734477227884572) (lf 846753699786522636) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1080992019110461608) (lf 1044942872669356088) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408215)) (node (node (lf 51131384569877) (lf 115461539381268) (lf 51131384569877) (lf 51131384569877)) (node (lf 8191291231262545068174) (lf 936852081955274772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315699) (lf 100065222246416)) (node (node (lf 57728185999397) (lf 12818251824) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134471) (lf 891816085010481188) (lf 14430134471) (lf 14430134471)) (lf 70926889492573) (lf 8264925063722461151272))) (node (node (node (lf 2483200005) (lf 102266795671606) (lf 2483200005) (lf 2483200005)) (node (lf 1378164162030886930) (lf 1099000918584492112) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1990885) (lf 103361341259824) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 11745222791) (lf 8855419056655101018196) (lf 11745222791) (lf 11745222791)) (node (lf 1441222253529661472) (lf 7748515293456293724172) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 68727060930605) (lf 127550597431352) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)) (node (node (lf 188431) (lf 105015306240036) (lf 188431) (lf 188431)) (node (lf 132506252353743) (lf 990906273405468692) (lf 132506252353743) (lf 132506252353743)) (lf 1135043461982863588) (lf 117657408552976)) (node (node (lf 102816082649227) (lf 860290894866645042) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133398278219) (lf 1044949469739221028) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606779068) (lf 116559507521576))) (node (node (node (lf 1187973) (lf 1966192) (lf 1187973) (lf 1187973)) (node (lf 135252682399910) (lf 1099005865245966440) (lf 135252682399910) (lf 135252682399910)) (node (lf 16443580645) (lf 945870276460675120) (lf 16443580645) (lf 16443580645)) (lf 3277113)) (node (node (lf 1204243) (lf 860290892316508172) (lf 1204243) (lf 1204243)) (node (lf 126457663250566) (lf 91262686642196) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040943791) (lf 8117513256112264724548) (lf 16040943791) (lf 16040943791)) (lf 3424633)) (node (node (lf 10773348923201055662084) (lf 14966161444) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 120410953392339) (lf 1044926379994693668) (lf 120410953392339) (lf 120410953392339)) (lf 9150697582724241866934) (lf 8264916049926136627228)) (node (node (lf 59927477723179) (lf 105015977410616) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725987057755) (lf 936839987327336486) (lf 68725987057755) (lf 68725987057755)) (lf 2023663) (lf 100067101294636))) (node (node (node (lf 11476885643) (lf 123157516910646) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 891789696731217932) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 9002902918560800620594) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 3959660571) (lf 12818087956) (lf 3959660571) (lf 3959660571)) (node (lf 120410416439435) (lf 127550328537108) (lf 120410416439435) (lf 120410416439435)) (lf 140753663541456) (lf 7600815242275805528080)) (node (node (lf 127005875364007) (lf 1099000915765919782) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 114354578391076) (lf 46734814781461) (lf 46734814781461)) (lf 17249018089) (lf 6715389554328785485864)) (node (node (lf 12617883788) (lf 891820491177246788) (lf 12617883788) (lf 12617883788)) (node (lf 139103053717661) (lf 1098971775351783466) (lf 139103053717661) (lf 139103053717661)) (lf 1056865) (lf 116559775957036)))) (node (node (node (node (lf 1161938600137375748) (lf 116559910174766) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 62125695688721) (lf 108864469827654) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101305041) (lf 114354578456624) (lf 15101305041) (lf 15101305041)) (lf 3178773)) (node (node (lf 774704907278172292) (lf 131956025983066) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 139100905906333) (lf 990868890009862156) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925227) (lf 1044943972181000248) (lf 1925227) (lf 1925227)) (lf 3318163)) (node (node (lf 121506572230797) (lf 127556167467028) (lf 121506572230797) (lf 121506572230797)) (node (lf 1712209) (lf 103361341259796) (lf 1712209) (lf 1712209)) (lf 68727597867093) (lf 116557896908816)) (node (node (lf 1400875) (lf 108864469516336) (lf 1400875) (lf 1400875)) (node (lf 15101255893) (lf 103361341259812) (lf 15101255893) (lf 15101255893)) (lf 68726792364093) (lf 1376296))) (node (node (node (lf 1613957) (lf 123157516910646) (lf 1613957) (lf 1613957)) (node (lf 102266796662930) (lf 1044957723190165586) (lf 102266796662930) (lf 102266796662930)) (node (lf 133056612319460) (lf 936856480001851440) (lf 133056612319460) (lf 133056612319460)) (lf 3359023)) (node (node (lf 1187857) (lf 105012755857420) (lf 1187857) (lf 1187857)) (node (lf 1459221260487139332) (lf 8117504218126684389388) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13429788193594314407980) (lf 882808888305942588) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342701)) (node (node (lf 1826971) (lf 122608700391460) (lf 1826971) (lf 1826971)) (node (lf 131956429430990) (lf 1044950569250865172) (lf 131956429430990) (lf 131956429430990)) (lf 1135043461982748884) (lf 136349106503696)) (node (node (lf 1053944579064430763) (lf 936853737799548978) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 138003542139091) (lf 120953527566372) (lf 138003542139091) (lf 138003542139091)) (lf 1007727) (lf 131952670539816))) (node (node (node (lf 1138699) (lf 117661569302606) (lf 1138699) (lf 1138699)) (node (lf 66524279136297) (lf 76969035333644) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 1098992666072973360) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 12013756563) (lf 909832137485139980) (lf 12013756563) (lf 12013756563)) (node (lf 7047012421) (lf 1098969576328445972) (lf 7047012421) (lf 7047012421)) (node (lf 8855513644349823500462) (lf 9003056050843736145988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075)) (node (node (lf 30239724216359) (lf 860285396503117862) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410953375891) (lf 846770192460890148) (lf 120410953375891) (lf 120410953375891)) (lf 70926621024313) (lf 1277980)) (node (node (lf 59926672416805) (lf 122609505796152) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725718605853) (lf 8560172046994641551398) (lf 68725718605853) (lf 68725718605853)) (lf 1958079) (lf 116559775957036))) (node (node (node (lf 24740957921293) (lf 138550948364346) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227824150620029098) (lf 76973061996556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8121098345) (lf 9003056040948131495986) (lf 8121098345) (lf 8121098345)) (lf 3457353)) (node (node (lf 12550643867) (lf 12818186260) (lf 12550643867) (lf 12550643867)) (node (lf 128657491845258) (lf 945853783786012692) (lf 128657491845258) (lf 128657491845258)) (lf 7852679251) (lf 6420241635954756255760)) (node (node (lf 1035923583082487942) (lf 860290894329774122) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327672045589) (lf 7248150564) (lf 64327672045589) (lf 64327672045589)) (lf 8255135803) (lf 7822194198753371848744)) (node (node (lf 61026049810471) (lf 945863686705791044) (lf 61026049810471) (lf 61026049810471)) (node (lf 1135030266232471708) (lf 909820588183715882) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249018097) (lf 131952938975276)))) (node (node (node (node (lf 1138823) (lf 138550143057966) (lf 1138823) (lf 1138823)) (node (lf 3288670225) (lf 1004417079669555274) (lf 3288670225) (lf 3288670225)) (node (lf 876645) (lf 7248216112) (lf 876645) (lf 876645)) (lf 3326229)) (node (node (lf 5301739535) (lf 138553498501216) (lf 5301739535) (lf 5301739535)) (node (lf 1135011022429847708) (lf 9002812825677532119052) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315742763) (lf 1044949469739221048) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 120956816408716) (lf 134153237331988) (lf 120956816408716) (lf 120956816408716)) (node (lf 62128917192783) (lf 990899676335603732) (lf 62128917192783) (lf 62128917192783)) (lf 139104933028083) (lf 131951059927056)) (node (node (lf 10994736881380318609451) (lf 120959097602096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1843415) (lf 990899676335603748) (lf 1843415) (lf 1843415)) (lf 139105067049149) (lf 119858042454056))) (node (node (node (lf 1171591) (lf 117660227125306) (lf 1171591) (lf 1171591)) (node (lf 1089973376620322962) (lf 1044956072647655516) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7047258181) (lf 107759387836464) (lf 7047258181) (lf 7047258181)) (lf 3244337)) (node (node (lf 10035389081661512728588) (lf 1004393985764278284) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 125358554259588) (lf 1098955282677858316) (lf 125358554259588) (lf 125358554259588)) (node (lf 7584211023) (lf 7748569363040101335100) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 2214830097) (lf 114362027737124) (lf 2214830097) (lf 2214830097)) (node (lf 1080987069898670224) (lf 1099005860212703252) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130803) (lf 9150666003643397701648)) (node (node (lf 1417261) (lf 990896933328093234) (lf 1417261) (lf 1417261)) (node (lf 138003407790235) (lf 91263223595046) (lf 138003407790235) (lf 138003407790235)) (lf 2105591) (lf 8855364989270316662824))) (node (node (node (lf 2885902347) (lf 119860995244116) (lf 2885902347) (lf 2885902347)) (node (lf 33539064487979) (lf 936825693675880460) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 1098993765584617520) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 1243008891726479364) (lf 990896930777956364) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 180326886932550) (lf 3758489620) (lf 180326886932550) (lf 180326886932550)) (node (lf 62129722499121) (lf 8560235114981610897478) (lf 62129722499121) (lf 62129722499121)) (lf 3383707)) (node (node (lf 10847144907794660253702) (lf 891817740720455718) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1089988771796639890) (lf 1044928579017981988) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 13872528070710259417144) (lf 123155772080156)) (node (node (lf 33538124849165) (lf 134153237332024) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718556701) (lf 9002956955159259398182) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569) (lf 131952938975276))) (node (node (node (lf 9887652997286160605188) (lf 136353267253326) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1548349) (lf 6936741460621285212172) (lf 1548349) (lf 1548349)) (node (lf 136905372803303) (lf 990895278289027128) (lf 136905372803303) (lf 136905372803303)) (lf 3359055)) (node (node (lf 12550627467) (lf 14965735444) (lf 12550627467) (lf 12550627467)) (node (lf 100949364644900102929432590) (lf 114354578456596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7718199347) (lf 7600833256674315042832)) (node (node (lf 26940786663461) (lf 936853737262678058) (lf 26940786663461) (lf 26940786663461)) (node (lf 16443416787) (lf 107756703383588) (lf 16443416787) (lf 16443416787)) (lf 16980598971) (lf 8855211866882985787432)) (node (node (lf 131403384971431) (lf 1044957722250641476) (lf 131403384971431) (lf 131403384971431)) (node (lf 778319) (lf 891806191956049962) (lf 778319) (lf 778319)) (lf 3219847) (lf 9150512896649229615148)))) (node (node (node (node (lf 1089541) (lf 123156980039726) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 1004418179583852624) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 936852081955274800) (lf 942187) (lf 942187)) (lf 3195173)) (node (node (lf 11745239183) (lf 8043735292514105196622) (lf 11745239183) (lf 11745239183)) (node (lf 1564847) (lf 1044912086343680012) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 1098993765584617528) (lf 16846250187) (lf 16846250187)) (lf 3228003)) (node (node (lf 270363) (lf 105014769303588) (lf 270363) (lf 270363)) (node (lf 6510223377) (lf 936857579513495572) (lf 6510223377) (lf 6510223377)) (lf 139104933028053) (lf 7896026197850478526480)) (node (node (lf 96218878664843) (lf 14966161456) (lf 96218878664843) (lf 96218878664843)) (node (lf 2040021) (lf 936857579513495588) (lf 2040021) (lf 2040021)) (lf 139104664395965) (lf 100066832859176))) (node (node (node (lf 13355835527) (lf 1736788) (lf 13355835527) (lf 13355835527)) (node (lf 11437512781245968597014) (lf 1098999268176199772) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7315693605) (lf 1044943972181000240) (lf 7315693605) (lf 7315693605)) (lf 3309875)) (node (node (lf 114908697059469) (lf 122604942131212) (lf 114908697059469) (lf 114908697059469)) (node (lf 118211393151111) (lf 107756703219732) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 1044938474891575356) (lf 16175194343) (lf 16175194343)) (lf 3309941)) (node (node (lf 6509830161) (lf 120959097602084) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 91263223513124) (lf 50033618214931) (lf 50033618214931)) (lf 16577880247) (lf 94568469331996)) (node (node (lf 33538124898341) (lf 105015306715186) (lf 33538124898341) (lf 33538124898341)) (node (lf 9224371956933029609626) (lf 1098969576328527910) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056439) (lf 9150666016837537234984))) (node (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (node (lf 138001394393267) (lf 76969035464716) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911047) (lf 127550597431344) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 10182981046450943836164) (lf 105012756578316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1486246156383641610) (lf 111055640854548) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 141303419314385) (lf 9003002015344788996178) (lf 141303419314385) (lf 141303419314385)) (lf 6346436645261274316816)) (node (node (lf 127005338443943) (lf 990896932522786854) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995625029) (lf 103358119936036) (lf 51132995625029) (lf 51132995625029)) (lf 16712130793) (lf 123155772080156)) (node (node (lf 103915460059277) (lf 1044940129527726140) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510733455517) (lf 891806189405732906) (lf 121510733455517) (lf 121510733455517)) (lf 8658034785) (lf 8264961094718503436332))) (node (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (node (lf 68723570860061) (lf 8560054939110678544396) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789388457) (lf 891820483057057848) (lf 132506789388457) (lf 132506789388457)) (lf 3293521)) (node (node (lf 1286173) (lf 122608834625556) (lf 1286173) (lf 1286173)) (node (lf 131405666967695) (lf 134148203675668) (lf 131405666967695) (lf 131405666967695)) (lf 16443662515) (lf 9150359758868735950864)) (node (node (lf 57727649128487) (lf 1044957720505810986) (lf 57727649128487) (lf 57727649128487)) (node (lf 1098999269653364932) (lf 120952453529636) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846250171) (lf 95668786282536)) (node (node (lf 1071961176664260774) (lf 909835989198389318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827023) (lf 882803388063301680) (lf 1827023) (lf 1827023)) (lf 3326211) (lf 9298140892434703007788))))) (node (node (node (node (node (lf 155653) (lf 102266258800686) (lf 155653) (lf 155653)) (node (lf 3288719401) (lf 1004423676470984774) (lf 3288719401) (lf 3288719401)) (node (lf 12987084341976450695200) (lf 107756703383600) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297)) (node (node (lf 702640716170477700) (lf 131955757547606) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399599773) (lf 882782497342357516) (lf 103916399599773) (lf 103916399599773)) (node (lf 1117020816129425576) (lf 107759387836472) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424599)) (node (node (lf 51131384569869) (lf 122609640030228) (lf 51131384569869) (lf 51131384569869)) (node (lf 8781650092566125297806) (lf 945859281344233492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16309182643) (lf 102264245534736)) (node (node (lf 57728186064937) (lf 105015977410608) (lf 57728186064937) (lf 57728186064937)) (node (lf 16577650899) (lf 909830483788398628) (lf 16577650899) (lf 16577650899)) (lf 68727329366109) (lf 8855220874082240544808))) (node (node (node (lf 4630683653) (lf 1490998) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 990907379560972370) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925351) (lf 1098981670956531760) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 13892706439) (lf 8855446078252865290324) (lf 13892706439) (lf 13892706439)) (node (lf 1441222253261226016) (lf 882782500026875916) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 13429788193594314408036) (lf 134148204101688) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178861)) (node (node (lf 10551960966120767406094) (lf 12818251812) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 123709085573265) (lf 1044949469739221012) (lf 123709085573265) (lf 123709085573265)) (lf 1135043461982863572) (lf 119856431841296)) (node (node (lf 129204361715851) (lf 882810542271004722) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133398278171) (lf 114356457701412) (lf 51133398278171) (lf 51133398278171)) (lf 1139548161054572732) (lf 117659019165736))) (node (node (node (lf 1384581) (lf 2031736) (lf 1384581) (lf 1384581)) (node (lf 1107989974220161190) (lf 1099005867393450088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15638241477) (lf 990906273405468720) (lf 15638241477) (lf 15638241477)) (lf 3326265)) (node (node (lf 3422724115) (lf 882810539720867852) (lf 3422724115) (lf 3422724115)) (node (lf 126458200121478) (lf 846767993437601812) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911055) (lf 8560235113882099269700) (lf 16040911055) (lf 16040911055)) (lf 3449251)) (node (node (lf 1315106069458231300) (lf 134153237332004) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 118211795902611) (lf 1098969576328445988) (lf 118211795902611) (lf 118211795902611)) (lf 2039929) (lf 9297933718055750565916)) (node (node (lf 59926403964941) (lf 107764957872184) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555816989) (lf 990883183661088806) (lf 53332555816989) (lf 53332555816989)) (lf 2023647) (lf 102266124582956))) (node (node (node (lf 13624369291) (lf 131953610063926) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109995) (lf 936825693676011532) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076870068535266164902) (lf 9002920932959310135346) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)) (node (node (lf 6107389979) (lf 105014500835348) (lf 6107389979) (lf 6107389979)) (node (lf 128657491869899) (lf 7248150548) (lf 128657491869899) (lf 128657491869899)) (lf 1153054011731804368) (lf 8264898028930557345808)) (node (node (lf 127005338427527) (lf 105014769352746) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327135158293) (lf 115454224236580) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315284712) (lf 6862963506918730334248)) (node (node (lf 1433647) (lf 1004411581708681284) (lf 1433647) (lf 1433647)) (node (lf 1135030266232520916) (lf 9002812842170206535722) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249050873) (lf 117659287601196)))) (node (node (node (node (lf 1106053) (lf 117659421818926) (lf 1106053) (lf 1106053)) (node (lf 3288703017) (lf 122608834936902) (lf 3288703017) (lf 3288703017)) (node (lf 17248821457) (lf 115454224302128) (lf 17248821457) (lf 17248821457)) (lf 3195157)) (node (node (lf 774704907479523460) (lf 138553095848026) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103916332482716) (lf 1044912086343614476) (lf 103916332482716) (lf 103916332482716)) (node (lf 7449976939) (lf 1098987168514752568) (lf 7449976939) (lf 7449976939)) (lf 3375457)) (node (node (lf 121508719730843) (lf 127558314950676) (lf 121508719730843) (lf 121508719730843)) (node (lf 6510223439) (lf 1098981670956531732) (lf 6510223439) (lf 6510223439)) (lf 112434676557187077582389332) (lf 117657408552976)) (node (node (lf 32438747504683) (lf 122608834625584) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711868629) (lf 891820483057057828) (lf 16711868629) (lf 16711868629)) (lf 114852675792889672658288700) (lf 113260972589096))) (node (node (node (lf 13221601413) (lf 1523770) (lf 13221601413) (lf 13221601413)) (node (lf 133053390700723) (lf 122609640243282) (lf 133053390700723) (lf 133053390700723)) (node (lf 1876069) (lf 945863679390810160) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 44531361898509) (lf 122604941901836) (lf 44531361898509) (lf 44531361898509)) (node (lf 15302557893) (lf 936825695555420172) (lf 15302557893) (lf 15302557893)) (node (lf 13429788191944845590572) (lf 9002893916859104002108) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3285391)) (node (node (lf 1564815) (lf 108864469516324) (lf 1564815) (lf 1564815)) (node (lf 123159329751184) (lf 1098993765584617492) (lf 123159329751184) (lf 123159329751184)) (lf 8121147479) (lf 138548129792016)) (node (node (lf 1053937981860438154) (lf 1004417078058942514) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510733373595) (lf 127550597431332) (lf 121510733373595) (lf 121510733373595)) (lf 974959) (lf 136350717116456))) (node (node (node (lf 1006739467) (lf 123159127523406) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 76969572204556) (lf 8120639529) (lf 8120639529)) (node (lf 7047274567) (lf 990907372917112880) (lf 7047274567) (lf 7047274567)) (lf 3277117)) (node (node (lf 14161240211) (lf 1004413776973873164) (lf 14161240211) (lf 14161240211)) (node (lf 7047094343) (lf 93461709930516) (lf 7047094343) (lf 7047094343)) (node (lf 1974385) (lf 1098986069003436100) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 30239724199943) (lf 105014500982822) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605092909203) (lf 882798990016725028) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710259515496) (lf 113260167282716)) (node (node (lf 33538393350157) (lf 115461539381304) (lf 33538393350157) (lf 33538393350157)) (node (lf 68725987057749) (lf 9002893904764476096550) (lf 68725987057749) (lf 68725987057749)) (lf 9445859000902036996286) (lf 117659287601196))) (node (node (node (lf 9887652990688889487364) (lf 116562057658446) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9224227824150620029082) (lf 1098955282677268492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7584161833) (lf 1098976173398786098) (lf 7584161833) (lf 7584161833)) (lf 3490121)) (node (node (lf 14698127515) (lf 105015306240020) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173398212746) (lf 1098976173398310932) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 7852679219) (lf 94567664025616)) (node (node (lf 1035927981128999046) (lf 882810541734133802) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135043605) (lf 134148203610148) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027) (lf 7895981175048344272936)) (node (node (lf 11142328842871013457934) (lf 1004418178778546244) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 794719) (lf 93465736577066) (lf 794719) (lf 794719)) (lf 17248952545) (lf 136350985551916)))) (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 1044957722653294666) (lf 7583703081) (lf 7583703081)) (node (lf 942181) (lf 134148203675696) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 5301985295) (lf 136355548954736) (lf 5301985295) (lf 5301985295)) (node (lf 138551150084252) (lf 846753699786588172) (lf 138551150084252) (lf 138551150084252)) (node (lf 7181262891) (lf 1098992666072973368) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 120958896808090) (lf 134155384815636) (lf 120958896808090) (lf 120958896808090)) (node (lf 53331750412305) (lf 1044942872669356052) (lf 53331750412305) (lf 53331750412305)) (lf 136905641320661) (lf 138548129792016)) (node (node (lf 10994736874783114616842) (lf 122610311200816) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 2040023) (lf 1044942872669356068) (lf 2040023) (lf 2040023)) (lf 141304224719069) (lf 123156577386536))) (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 1044957723861254236) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 1098986069003108400) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 82209907429036952849072140) (lf 860280996711710732) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1630279) (lf 91262015537172) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 8117504244514963456060) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 270365) (lf 122609505796132) (lf 270365) (lf 270365)) (node (lf 131956429430928) (lf 134148204101652) (lf 131956429430928) (lf 131956429430928)) (lf 16712130791) (lf 6346436651858344083484)) (node (node (lf 26941055131685) (lf 1004423675128807474) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956933029675210) (lf 882796790993518630) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105583) (lf 8265096200508301541416))) (node (node (node (lf 5033517067) (lf 123159530176596) (lf 5033517067) (lf 5033517067)) (node (lf 11585104750433446215706) (lf 945832893064839180) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16577798375) (lf 1044956066809086000) (lf 16577798375) (lf 16577798375)) (lf 3440961)) (node (node (lf 10182981046450943836164) (lf 1004423672578670604) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 180326886932548) (lf 103358119936020) (lf 180326886932548) (lf 180326886932548)) (node (lf 62129454063665) (lf 9003056051943247773766) (lf 62129454063665) (lf 62129454063665)) (lf 3473791)) (node (node (lf 10847144912192706764806) (lf 1004411579695415334) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1089990970819895442) (lf 93465736462372) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 13872528070710125199416) (lf 138548935098396)) (node (node (lf 59927477723173) (lf 134155384815672) (lf 59927477723173) (lf 59927477723173)) (node (lf 139103322218715) (lf 93462246850602) (lf 139103322218715) (lf 139103322218715)) (lf 8658067553) (lf 138550008840236))) (node (node (node (lf 86321394720907) (lf 138552290541646) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094124077) (lf 7231889365801174908940) (lf 4094124077) (lf 4094124077)) (node (lf 132506789404841) (lf 1044938474622779448) (lf 132506789404841) (lf 132506789404841)) (lf 3440975)) (node (node (lf 14698111115) (lf 105015977410580) (lf 14698111115) (lf 14698111115)) (node (lf 114912858300615) (lf 115454224302100) (lf 114912858300615) (lf 114912858300615)) (lf 16577896691) (lf 7822194185559232315408)) (node (node (lf 31338833174565) (lf 945860936517435434) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832804037) (lf 108856349229092) (lf 14832804037) (lf 14832804037)) (lf 16846315739) (lf 9150359772062875484200)) (node (node (lf 131403384971407) (lf 107764958199876) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843423) (lf 936842188229836842) (lf 1843423) (lf 1843423)) (lf 3260675) (lf 8265096202707324796972)))) (node (node (node (node (lf 1409392645) (lf 131953073193006) (lf 1409392645) (lf 1409392645)) (node (lf 63225878470707) (lf 1004423677142073424) (lf 63225878470707) (lf 63225878470707)) (node (lf 1594336947366314084) (lf 945859281344233520) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3227941)) (node (node (lf 13892722831) (lf 8265096221399022469198) (lf 13892722831) (lf 13892722831)) (node (lf 4094107697) (lf 76973062160396) (lf 4094107697) (lf 4094107697)) (node (lf 16846250155) (lf 1044956066809086008) (lf 16846250155) (lf 16846250155)) (lf 3260771)) (node (node (lf 270359) (lf 122606955348004) (lf 270359) (lf 270359)) (node (lf 7583965201) (lf 1044943972181000212) (lf 7583965201) (lf 7583965201)) (lf 136905641205973) (lf 102264245534736)) (node (node (lf 129204361732267) (lf 134153237332016) (lf 129204361732267) (lf 129204361732267)) (node (lf 2040033) (lf 1044943972181000228) (lf 2040033) (lf 2040033)) (lf 1153060609606975708) (lf 102265856147496))) (node (node (node (lf 13356032135) (lf 1753174) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 1099000919389798492) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 108858899480624) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 14026940559) (lf 860285394758287372) (lf 14026940559) (lf 14026940559)) (node (lf 127007486173319) (lf 115454224138260) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194319) (lf 9002902928456405270596) (lf 16175194319) (lf 16175194319)) (lf 3342709)) (node (node (lf 794657) (lf 122610311200804) (lf 794657) (lf 794657)) (node (lf 12470512451469814947858) (lf 846767993437601828) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577781975) (lf 94568469331996)) (node (node (lf 24741897609229) (lf 1098983324385181746) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956382669815962) (lf 9002812839971183280166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431) (lf 95669054717996))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (node (lf 103916399583387) (lf 76969572335628) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 134148204101680) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 1243039678521843716) (lf 122604942622732) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1486246157188947978) (lf 114354578391060) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1153054011731804368) (lf 9003056058540317540434) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 6420223621556246741008)) (node (node (lf 100616656707719) (lf 1044940128051331110) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045651) (lf 107756703318052) (lf 64327672045651) (lf 64327672045651)) (lf 141303956283625) (lf 138548935098396)) (node (node (lf 12617883818) (lf 1044957721713770556) (lf 12617883818) (lf 12617883818)) (node (lf 139103053766813) (lf 936842186350526506) (lf 139103053766813) (lf 139103053766813)) (lf 1056889) (lf 9150404810258172526636))) (node (node (node (lf 95117487743109) (lf 131955623329876) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094009373) (lf 765688909715030028) (lf 4094009373) (lf 4094009373)) (node (lf 136904835899561) (lf 936856480001851448) (lf 136904835899561) (lf 136904835899561)) (lf 3162451)) (node (node (lf 33537319477269) (lf 111063492804628) (lf 33537319477269) (lf 33537319477269)) (node (lf 113813078204559) (lf 882808885621522452) (lf 113813078204559) (lf 113813078204559)) (lf 16577880275) (lf 95667175669776)) (node (node (lf 57728185999399) (lf 122606955888682) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 127550328602660) (lf 1761367) (lf 1761367)) (lf 16846119099) (lf 7600842277067709333544)) (node (node (lf 1071961176664260750) (lf 1004413780866187334) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843297) (lf 936846584397054000) (lf 1843297) (lf 1843297)) (lf 3350935) (lf 9150593961442522431532))))) (node (node (node (node (node (lf 90119) (lf 1425454) (lf 90119) (lf 90119)) (node (lf 3288719377) (lf 1044943978019749958) (lf 3288719377) (lf 3288719377)) (node (lf 106390194929471084095471648) (lf 108856349229104) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490065)) (node (node (lf 774698310208405636) (lf 136353804124246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 139100906021037) (lf 891789696731316236) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117024664621465768) (lf 1098986069003108408) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490135)) (node (node (lf 85837127663781805736280084) (lf 120959097602068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8781650092566125265038) (lf 990895278289027092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9224480056519836713138) (lf 1179664)) (node (node (lf 15637749927) (lf 107764957872176) (lf 15637749927) (lf 15637749927)) (node (lf 16577650887) (lf 936852081955274788) (lf 16577650887) (lf 16577650887)) (lf 68727329366077) (lf 100066832859176))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (node (lf 133603213631667) (lf 1004423677276291154) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990887) (lf 891820483057057840) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 13892968591) (lf 9150666041026793046100) (lf 13892968591) (lf 13892968591)) (node (lf 1613893) (lf 9002893890470824935436) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 7674728343549600366652) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244397)) (node (node (lf 1269903) (lf 105015977410596) (lf 1269903) (lf 1269903)) (node (lf 132505178595473) (lf 1098992666072973332) (lf 132505178595473) (lf 132505178595473)) (lf 1117027414004498644) (lf 123154966773776)) (node (node (lf 129205167022219) (lf 891817741525762098) (lf 129205167022219) (lf 129205167022219)) (node (lf 104576584825608357357961242) (lf 990907372917112868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609204125884) (lf 119858042454056))) (node (node (node (lf 1384593) (lf 2064508) (lf 1384593) (lf 1384593)) (node (lf 3825655849) (lf 134153237332076) (lf 3825655849) (lf 3825655849)) (node (lf 16443547845) (lf 1044949469739221040) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 5570207763) (lf 891817738975625228) (lf 5570207763) (lf 5570207763)) (node (lf 1035945575865442438) (lf 882796790993436692) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911023) (lf 9002956971651933814852) (lf 16040911023) (lf 16040911023)) (lf 3506553)) (node (node (lf 1315106069726666756) (lf 134155384815652) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 133605361361107) (lf 93461709930532) (lf 133605361361107) (lf 133605361361107)) (lf 66528440295481) (lf 95667980976156)) (node (node (lf 33538393350181) (lf 122608700391480) (lf 33538393350181) (lf 33538393350181)) (node (lf 68725718605909) (lf 1044926379994841126) (lf 68725718605909) (lf 68725718605909)) (lf 2023615) (lf 1409068))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (node (lf 138001260109979) (lf 990868890009763852) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908841) (lf 9002947954557074407474) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 10537361555) (lf 122606686879764) (lf 10537361555) (lf 10537361555)) (node (lf 119860593516682) (lf 134148203610132) (lf 119860593516682) (lf 119860593516682)) (lf 140753663492304) (lf 8855193839290336739344)) (node (node (lf 819750800968704134) (lf 860285396771553322) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327672045637) (lf 120952453464100) (lf 64327672045637) (lf 64327672045637)) (lf 2056315) (lf 94569274638376)) (node (node (lf 26941189349415) (lf 909834889686761540) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008927827197329564) (lf 846770192461004842) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17249050865) (lf 119858310889516)))) (node (node (node (node (lf 1138821) (lf 123156980039726) (lf 1138821) (lf 1138821)) (node (lf 3288702993) (lf 1098987173548294214) (lf 3288702993) (lf 3288702993)) (node (lf 1153045214564942032) (lf 120952453529648) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277077)) (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (node (lf 138551150198956) (lf 76973062094860) (lf 138551150198956) (lf 138551150198956)) (node (lf 8255283307) (lf 1044946171204288568) (lf 8255283307) (lf 8255283307)) (lf 3408225)) (node (node (lf 121508719730829) (lf 12818677780) (lf 121508719730829) (lf 121508719730829)) (node (lf 7583965263) (lf 936856480001851412) (lf 7583965263) (lf 7583965263)) (lf 13724918087124272316500) (lf 119856431841296)) (node (node (lf 32438747488267) (lf 122609505796144) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761493) (lf 936856480001851428) (lf 1761493) (lf 1761493)) (lf 139105067245789) (lf 116559507521576))) (node (node (node (lf 1105927) (lf 113262180548666) (lf 1105927) (lf 1105927)) (node (lf 133053122240658) (lf 1098993770618060882) (lf 133053122240658) (lf 133053122240658)) (node (lf 7315726437) (lf 990899676335603760) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 44532435656717) (lf 105012755988492) (lf 44532435656717) (lf 44532435656717)) (node (lf 14228693124) (lf 9002956940865608237068) (lf 14228693124) (lf 14228693124)) (node (lf 13429788193594314358828) (lf 891816087560699964) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3441009)) (node (node (lf 1826959) (lf 122608834625572) (lf 1826959) (lf 1826959)) (node (lf 131955422773392) (lf 1044956066809085972) (lf 131955422773392) (lf 131955422773392)) (lf 8121147447) (lf 8265096187314162008080)) (node (node (lf 1053944578930204810) (lf 945860937054306354) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 138003542139035) (lf 134148204101668) (lf 138003542139035) (lf 138003542139035)) (lf 14093889000144529899614) (lf 138549740404776))) (node (node (node (lf 2885787659) (lf 131955220676686) (lf 2885787659) (lf 2885787659)) (node (lf 1405189058262908968) (lf 846753699786293260) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7047274535) (lf 1044950569250865200) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 14161436819) (lf 945860934504169484) (lf 14161436819) (lf 14161436819)) (node (lf 7047094341) (lf 846770192460890132) (lf 7047094341) (lf 7047094341)) (node (lf 62129722695761) (lf 9002947965552190685254) (lf 62129722695761) (lf 62129722695761)) (lf 3391869)) (node (node (lf 56628540203047) (lf 882810541465698342) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970954121427) (lf 891806189405683748) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 13872528070710259515448) (lf 116558702215196)) (node (node (lf 59927477755949) (lf 127556167467064) (lf 59927477755949) (lf 59927477755949)) (node (lf 53332555767837) (lf 8560181054193896308774) (lf 53332555767837) (lf 53332555767837)) (lf 2105473) (lf 119858310889516))) (node (node (node (lf 9887652997286160605194) (lf 123159127523406) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 9224227824150619963546) (lf 765688905688498188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032745) (lf 882808885621522488) (lf 8121032745) (lf 8121032745)) (lf 3162443)) (node (node (lf 12550627475) (lf 122607492284436) (lf 12550627475) (lf 12550627475)) (node (lf 1695823) (lf 103358120001556) (lf 1695823) (lf 1695823)) (lf 7986896947) (lf 6715389541134645952528)) (node (node (lf 1035927981531652230) (lf 891817740988891178) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832804051) (lf 1098976173398310948) (lf 14832804051) (lf 14832804051)) (lf 16980599019) (lf 8043555127638289121320)) (node (node (lf 11142328842320922066958) (lf 1004423676336767044) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 778331) (lf 846770195682263082) (lf 778331) (lf 778331)) (lf 3162371) (lf 138550008840236)))) (node (node (node (node (lf 1204363) (lf 113261375242286) (lf 1204363) (lf 1204363)) (node (lf 7583703057) (lf 122609103372362) (lf 7583703057) (lf 7583703057)) (node (lf 876647) (lf 882808885621522480) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 9731956875) (lf 138554572243056) (lf 9731956875) (lf 9731956875)) (node (lf 1564859) (lf 882782497342423052) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 990907372917112888) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 990895282651873420) (lf 105014500835364) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 62127843434513) (lf 107759387836436) (lf 62127843434513) (lf 62127843434513)) (lf 139104664576213) (lf 100065222246416)) (node (node (lf 10994736881380184383498) (lf 127556167467056) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16711950549) (lf 107759387836452) (lf 16711950549) (lf 16711950549)) (lf 141304224719037) (lf 131952670539816))) (node (node (node (lf 1630343) (lf 138550948364346) (lf 1630343) (lf 1630343)) (node (lf 31339772796967) (lf 120959097733212) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852630117) (lf 936857579513495600) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 10035389090458612408334) (lf 1004396184787566604) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 5839118407) (lf 3221520404) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 936852083834486844) (lf 7449731119) (lf 7449731119)) (lf 3539313)) (node (node (lf 6509830173) (lf 115461539381284) (lf 6509830173) (lf 6509830173)) (node (lf 50033618231379) (lf 91262686642212) (lf 50033618231379) (lf 50033618231379)) (lf 16712130743) (lf 92369446043676)) (node (node (lf 26941055131661) (lf 1044940128856637490) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191345281055680184474) (lf 936839987327270950) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105567) (lf 8855392010868080934952))) (node (node (node (lf 9597722763) (lf 131955623329876) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648939) (lf 1098955282677137420) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257863) (lf 120953527566384) (lf 15638257863) (lf 15638257863)) (lf 3473729)) (node (node (lf 1243039678521843730) (lf 1044940126306500620) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1663051) (lf 107756703318036) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991730552880) (lf 8117513262709334491216) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506559)) (node (node (lf 100617059377319) (lf 1004417077253636134) (lf 100617059377319) (lf 100617059377319)) (node (lf 1089990970954113170) (lf 97859890708516) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 136905775554793) (lf 116558702215196)) (node (node (lf 59926403915789) (lf 882810542942093372) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709890977949) (lf 846770192460939306) (lf 123709890977949) (lf 123709890977949)) (lf 1056893) (lf 100067101294636))) (node (node (node (lf 95117487743115) (lf 117661971955796) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094124061) (lf 7305676342096147333132) (lf 4094124061) (lf 4094124061)) (node (lf 136904835915945) (lf 103361341259832) (lf 136904835915945) (lf 136904835915945)) (lf 3457359)) (node (node (lf 14698373275) (lf 107764957872148) (lf 14698373275) (lf 14698373275)) (node (lf 114912858300559) (lf 120952453529620) (lf 114912858300559) (lf 114912858300559)) (lf 16846332147) (lf 8264916043329066860560)) (node (node (lf 57727112241189) (lf 990896932791222314) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443482325) (lf 111055640920100) (lf 16443482325) (lf 16443482325)) (lf 16846315707) (lf 9297933724652820332584)) (node (node (lf 131403384938639) (lf 1098986074036666436) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827035) (lf 1044928579286925354) (lf 1827035) (lf 1827035)) (lf 3285391) (lf 8855392013067104190508)))) (node (node (node (node (lf 2483134469) (lf 136351119769646) (lf 2483134469) (lf 2483134469)) (node (lf 1378133375436873746) (lf 1044949475577888848) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1892581) (lf 990895278289027120) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 11745222795) (lf 8855392031758801862734) (lf 11745222795) (lf 11745222795)) (node (lf 3825606689) (lf 7674692288364302270476) (lf 3825606689) (lf 3825606689)) (node (lf 15772246187) (lf 120953527566392) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 270351) (lf 12818186276) (lf 270351) (lf 270351)) (node (lf 62128917192721) (lf 1098987168514752532) (lf 62128917192721) (lf 62128917192721)) (lf 139104664461525) (lf 113259361976336)) (node (node (lf 102815948431499) (lf 134155384815664) (lf 102815948431499) (lf 102815948431499)) (node (lf 136354475983060) (lf 108858899480612) (lf 136354475983060) (lf 136354475983060)) (lf 1153060609606975676) (lf 7822257249148155150376))) (node (node (node (lf 1187975) (lf 1785946) (lf 1187975) (lf 1187975)) (node (lf 104465887019174) (lf 127556167499880) (lf 104465887019174) (lf 104465887019174)) (node (lf 7852564517) (lf 936859778536783920) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 14026940557) (lf 1004400582834143244) (lf 14026940557) (lf 14026940557)) (node (lf 126458200178887) (lf 120952453365780) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175194287) (lf 8560226106682844512324) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 1315075283132653572) (lf 127556167467044) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12470512453668838203410) (lf 882796790993436708) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16577781943) (lf 7822194192156302082076)) (node (node (lf 59926403964965) (lf 1098976173398679602) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810525) (lf 882796790993584166) (lf 1810525) (lf 1810525)) (lf 2056415) (lf 95669054717996))) (node (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (node (lf 138001394393259) (lf 846753699786424332) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 1098976173398360114) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 5838921751) (lf 1098983321835044876) (lf 5838921751) (lf 5838921751)) (node (lf 12175328519692063694858) (lf 115454224236564) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 140753663541480) (lf 92368640737296)) (node (node (lf 127005875314855) (lf 122606687453222) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995624981) (lf 108856349163556) (lf 51132995624981) (lf 51132995624981)) (lf 17249018101) (lf 6420241649148895789096)) (node (node (lf 11611226252) (lf 105015977803836) (lf 11611226252) (lf 11611226252)) (node (lf 123709890928797) (lf 1044928579018031146) (lf 123709890928797) (lf 123709890928797)) (lf 8657969249) (lf 7822257251347178405932))) (node (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389107757) (lf 801717702841729036) (lf 8389107757) (lf 8389107757)) (node (lf 136905372803241) (lf 945863679390810168) (lf 136905372803241) (lf 136905372803241)) (lf 3277139)) (node (node (lf 33537050976269) (lf 122609103093780) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405532717199) (lf 891816085010481172) (lf 131405532717199) (lf 131405532717199)) (lf 16577880243) (lf 7822203192758487072784)) (node (node (lf 31339370061861) (lf 1098983323848310826) (lf 31339370061861) (lf 31339370061861)) (node (lf 12618104422856248672278) (lf 7248216100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298289549712696230074) (lf 7822203205952626606120)) (node (node (lf 1071961176664227982) (lf 1004417079401119814) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555735073) (lf 97863783039024) (lf 53332555735073) (lf 53332555735073)) (lf 3244301) (lf 9298167914032467279916))))))
set_option maxRecDepth 524288 in
private def p23516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c34746d19ade1b3e30280b68d9b196434a8bc88d3700cc09845f58bea17e2092c1250d35182630486b68d970d8456b46c5897e07ea35fc0cf0a0a08c235cc29b1b711ace14d8d84880b176c20243ef87ee367a1d3c3ef074d1ac62b78d448d5b07546ca4697804a34f2345c4951ac919e60118d148cbb04e467d440787da101a32dc65d0cb5182632e8608824b1a5c092466d8d2e19e2303c6970c0d193e34b866c8017193c00546238c9e188a301c64f0c0517d634585f48cf71a2c33d46018d161802350c6b30d6119de35986768cd71acc335462f8d6618ba342c6c50d091a7e36886ce8d131b4434446498da21922340c6d30d0119ce36986728c8f1b4c323463d8da618f234ec6ad0d711936356864c8c871ab432146718d7e19c2319c6bf0c6517fe35f85fe8c831b3432046318d9a18c230bc6cb0c2d0fce36583f28cfb1b2c33e45af8daa16ba34dc6d70b5d107634e841c8d331a6c20e46178d3210722fdc6a1083917e634f841c824b185c092400b8bf6002a2fac5f9001517c62fa800a8bdf17c400543f38bde002a1bfc3f106fd0e061f8838085e70fcc1794dc587da1012200c3ed0801100e1f68402979304f45e4426b852e09aa257c3f7095d2e9e14b8ba69adf04ec6b74d498bc635226b0c5051ac134b621d8d2c9a5f00dc6974d5187ee3542273c29b09cd370e01682b099fb0f7467e41fb853607ea100c29b04010c261fd8308876b0fdc1da430387f60c0a180c3fb06010c1e1fd830684870a64121424585320912138c29704e133ce02f8cf287130fe41c4424185320902295c09f0a550ef61fb83bc87730fdc1dc43b787ee0eda1ddc3f70775103e1fa840e9a3f0a6468f4cff805a33fa6e0c4bf09c936fe01c816a83fb059c0b6845d03f91a1e34b86868c7f1b1431f4dbd897e137a5e6c0eb02212b1e5638bcc9b77184435d4db98b9a07dc0984db7807a118c1634db58146027c00c4db3853214dc1204bc987da178c2024b9395c2307c07f8a8a959309dc5c94ac7958e2b241b68bc8958f0d941b08ac697270f3c5c94db18536026c273410781c6041a661c365198536be1b683651989367e07a809702612e4e09e8d9e874f03942b58337074d09ae2b9826a957f2afc5c88abb06be2e4a204c3ed081136b601582b29b570fe41fa839e9b5311642424da7897612e4215423f853208fa66dc6910d871b143614cc9966233241b18cda9b4b16cc2dd859c9b4314146d04da381d201e40884bd38bce167a5e6cacb17a60d8c5e64cb9922a28c41b189f8995b2c3465c83631959314e61a8ae706c6314a6d0c0cf06a5367e1f685e3080a352c1514d9d893e10aa136c29704d9366e01a816c9b330fdc1fc834e9b2f118422e85cc9b2b073c0ec8a5a974f15cc1364abf974e2af41ad8abe974f0da41b18ba69a8b179c6a24d9388ae0b0a6c8c45902d109be14b826e9b1f0a5c2b9826e822f03ac08b4d8d893e019c0d74d8b87c20cd26c4c07f018107fe14d81fe9b0f070c5474d8583f6360e26384c30855225e02781969117222c44b83c3111d36060108d7f88720aaa332c68b0cc935f6063802306ca34546bdcd1101b1184634586109af3166c1bb85249a7b040468c8d3d1aef199c309c64f0c2535d621284270afd33e62318cf89ae712d4105809103d935c604d80c09adf0fb42ef831f080d35b621b8587095935ae31a860a9ad302342f285cc9acf0fec1fc82c69acb01540ca46358d9618d26b1c7e90946224a666cd63087e10ec6664d63972e10dc5cc4d61819e0d5a6afc05d05cd357607680e905cd356e1fc8d598032039c098462b8da618aa046c56f0ada10aa044c089001e02326abc05d05d135562b883dd0b450c161fd80a70609354e02e82ea9aa315d41a383b89a9f0f7414585a49a9b0fb409e8d49080e352e32c86958d2e1a526a4c13d0549351e14b857b1a8b12e42e64d4387ee0a5c2be85cc9a831414067822e9a7f13d421585350a4d34f61b680c501b534ee21a81449a7312fc2714d37817e021269ac5730b9934ce2f3859c9a631a9c30e4d2f883e0b0a696c01f03ae051a695c491095134a624981c50951349e12e81309a4b18943524d23895a348633086a78d7e1a9a2fbc5f70d72144268fc54104813476266832e8cdf19bc36586189a37003c1584d19887a00941b682aa9a2f0d9406380da9a2b10fc0a34d1381b6344630f860f8d5a183a2abc5570aba1732687c4bd09c5139e25f81fe895f15c41dc44ab8ab6158c2e64413895e104c25544e189c216d42734d0d892212b2685c49f00ce0ba2182c4c90609342614d81fc8b4f0fec26483088b4b16942d885a69a0f000c6814d0587f60c12351c6cb0cdd18a636586288c8b124c0ca45fd8bfa191233fc5f70cfd17ce2f986a28c7317dc31c4d0389220b6a313c6270d9a18da680c6cd0c4d33fe22282b083f30a6c0fc46258d961892302c6930d66181267ec57101da0ee267dc091040e02da67cc03d02d914ae2dc85b5033607f2292c52b0846149267bca7d14de075c5f04a7d839607240da8a7c99eb296c5b581c5168d33ce0f881a894db2ebc5b681d114d933c60eb81cb152133be27d822e99db03a407682ea99d333a4675c319061e21ba674c88f06361ca2673c5b90b6e339601c813099c707640e781c314dd33860e181cf03aa2d1a66fc13d0541) (q (ReplayFast.packedGroup 6 0x5bc0e584d1083e109c0a0861b0be611c42a2852706b223dc01188e493173aa44c582cb1415262e75482d713f63aec4c58493059625ba4c5cec109d213cc4c549fb9d520b2c4fd498b931605c473e498b804e3ad47548299053600d40b7841f084a3afc0a1861d0c361a9c2f9898b08e2129c16585450b02283c50083730a413b060138eb50bf6188c73e81711a750b5e16b8ec31d813ad614c829b08963ad2761c5c1052e172c14c829b03663afc21284a102de004c0d44ec18922009c75481470c3a1a9c254898b8596262a75fc297053606cc0e581bf0356259275ecea912520b2c496498b89a2262a75dc29705363ae624f806703613ade36a8e7f05360a6420f8eb5806a05ba759c01105650fce1f9861902893ac637e82090e513abe21282e89d5b109c11948e5818a239268ec2ef01563472755c5c102520dc41ba83b89d530a6414d8ea788c600f40b74ea5884a004c0b74ea380260212750c0510c4218040384e9f85ea342a74ec3a91aa53a6e1c18e99806e0b1274bc4d1094d3a566bd81469d27158427c85209d230a5c14c80cf0a0a08ca747c4451cfd3a3614b829b1295092e27680c50c76092c48bc0d91b76143a36ac6d5122d3a16087859c9023081c408442f885e1344254496189f608b241bc277106d2576027807092b7160429445ff8bfe18724a7c4430a4d25363a482790ea9252e02d81a891cb03646888d3a8dab1b540b8894d1296253c4ad884511ca33ec4ae854912c225662238dac91cb0d641b8837912b2258447280c71d093a2e0118e8292b7256c1cd8cfa92b716e42e389539d0e15924a5c6d502e2172c0968441004e0514310861b0c2217cc472894b008e010406c835906da0da41b1896112b6256427c8e8b0a8a0e741ca8561069e25741d48e8d099a0b2c4a982c1066a3412746c4710596112c16289529d17239401386d502e211040a286210c22252c06c836d12c20d8c4ac84f906b2149c22181889d130e0c22b82c49d0f111c1bc8dac9d0b008c21f8e839af60512740c1470a1e252634e861e8dab0a6436a87870536252231dc2210c76184406c49499292200a73fc02b0561252e14b829901860314115894a8dab39fc2dc85c70daa15941cd8e8119f6253a740c94d1cfe1b541cd8e6712c20db44724e67848e1e3a36ac94d122e39fc4728561072a0e6c1ce895d03061e443c787950a62037c73386d51c0a253a36ac36906c61b545e44e678bc60a6c3bc802b0086253c36f82cf0cba18147334e7f908a09244a64949840a252273ec299053639ee01a81669cf337dc0a1434d884e0b0c1a683889cef17ac23f84de89ff140c27f4e35803236d471a413f804604fa73ac4471b8539ce296854c9ce312d418e820b09ad39be2d985c309bd1b4e07b857d077117562ea86d28133025c04c80189cdb03a40738e6b808600fc00c4e698bc6399a673c5b519ce07fa733c13b06361022732c53101be08ea731ce63030a05fc5d64e6396d6060c62d46158d421852730ce6103ae07445b44e61951a072c5344e5f9cbe2a040e58a5c9cbf075c0e88b589ac72a740e48b7e8ff72eb462d81c915611d166b1888e8e831d043fd83c50e891d061e183d10e8139760668130975707445d54e5b801a004c0454e59852e03ac0984e5787ae103a72ac0eb04dd394e1cc82b29ca316c42714e4f8992029c1834e4d84aa0a8c32486529c430a247104e4b81d62e9a08bc3e1022d12262b58d72890f121c20f84888c7303ac31c4161814605840ff4e498052020a721ce4301e208aa71bc4c91c6d390e6a08e430459391e24e81ae9c8b0cd460d4e438a060ee233bc6770d25390611f853b0461371607381128da73714369858c9c7f0d5c1bd4e3d9b6a07fa71bc0a703fd35ce0c68d731c6e09526fec3051b1a345233acdfd0ce938ee06f8531024938e607881309c6f19243164e3583363422719c15703f6170c1214e3182ae090a717c1991a2b029c68a4e2d8c06199a715c5c10b4538a601582ae9b8f04f46e34e27812e03026c7c4210852149a0cfc19f1b1d38962b781ae8d1f1a243474ddf8bd2377a704c5e71a71363e11280188c7306646c745f18c7217c2071c0e31c11388e07380e90031382613d8e089c4303ac6c74e1f81ce045270ec5b30b76168a70dc0711c3312b470bc6030d5538562f485730b45384e29c85cc89ff13fc2e64e118be6186a707cced0611383601080709c1715c41ea85a28baf0a042eb82a29c1315a412a4e078bda103a702c4470565380e09e85e3081138061fc81309bff19ac3494dfd8d0a0e026fdc02d055d37e60fc81ff098606ba6fbc6230ccd37d61cc85269be706742504df1812a0bca6f7c57d077937b603e80770031373e1038091016b0a8c6e780b49bd715dc077822904e137a60cc8d0894f3075c53c4de781ca15ac12a4de58362077a6c4c09b1b11378e01a816a9bc311640b54ddf87c2103a6eec0ed0775376e23182c49bb334c42564dd784aa062c6844dd5826a37426e5cdcb1ba7196434a84089ba317841514dcf8c0e19626e6c09b1a11372e2f182a29b93026c69e4dc78bc60a8c6a584069b73110c2424d9f8d42135a6cac05d01151ade32d86b69b0b0adc1694d6f8d3601226b2c6950d69351604d81991a7b12fc6844d158992342267dc44505591b5e33f86628dab1a44342837e8da7) (ReplayFast.packedGroup 6 0x88c141821f094e07ac0f4805309de13c42f080fd04720492493c2d7028a051c0b981b303763a344b2490f83ce23aa471c1b3115f28fc0a34823852e208c45788ed1062094c47148af8882009c14b883104ea09dc0a386210c220372411c823134223b41b689bd06c60da44d98441004e0b5c0ba81450c3a186c35385f3115e06ec48785811376248e24984ac921f0b5c29285450ac226dc4dd844f08e2133c2668eb5135522be4de89af09f2259c7468975137619060d9848b0842190429448238882009c16b8297053222bc47180c506da243c11b81751046051413b891b8c421844069490f8882009c48d89d103aa051c30e86a70922243a48dc9691d762722487c969095a16044ba8421085214a44e948e38882009c4748e8d12ea06cc487848b084210a40a3861d0d4e35b4256895b122522be129829710591c6632d86c8853f086c494829f12491aee1d188528c831604256463b887a009431d8667055518ee062860d8c26036214fc8af053e287c49182d7046e0a5c14c829b0c1a24ec087828d03b6200c517891a8c1b0da4471450d818a009431d429f91c6248c45786bb0a1a24dc14f8933059e0b2449f892d0c17115c74d429f85ae08dc48f81790a1a24dc01280c505320c2c06c860b0c1a189431a86410442093c20c84ed0bba0a7414f8151128a373c1b987188d7702fc35d481582a2106411046bb923e24cc49182d7046e172c2dc82991282138c26988648a1b009406282d7046e13cc31d421b843625cc28688ae8bf30a5c14d827910291436748893712520a5c14c829b045608b400b88e3084e13a4214842309f606c44a2891b124e17e4148828f021e143449d8585128117e64a289371252238c2e082970b7216042868e85051914361b181b31282124c4f582d70d521aec2fc84a70a1a113c2668545090224fa4f5c6651a31249e14b8429053606c448d89371252238c1b182d7124e27ac517c1e7123d27ae14b829b101620141bd827904ee204c1f18746939b18940a9497392e610f421b89f492e70a5c14c8ecb08722584523421b843625cc220843f148525ce4f58973139a3b544f58973139a22ac74888cf004e3b2416b81731171273651789cc9a770aac33386231a753b3624984a89a77009c69d8144945f3a44766836306da3b4c5174ecd804e34ec0a286210c223b3407d80dc9da3004c0434ecd852e0a641158e118022005c0424d3b9a760b5a514c2ab1a4212a24e6c8f11d220a5c14c896105ae05d44818027145125ce4f580271d220b5c4e6817512e6240c7698a2992260d84708497385ae27340ba89eb004e25cc748829705320514310861f0c221a747688a291dae0d8c7664ed785ae009c0ba8e1094530db47488ed909d2143c2a28ed70daa28a276cc297053208b276bc0bf0b9616e402384e3090d3b4616b802702ea051431086111d22233c063836301b127364f58ed113993b5676988de939b23c40138e91052e0a644e68ec912c2274a764cec902893b4e14b829912c13b4616b8173130527ae46289eb11ed3b3e0b989869d930d940638d7a93d7261c10d8e9113d63b240d98d7d1d97086c5214ec99d1a25b40da8d7d148506460a781910c2d34ee0b98175130525d614b829b140d25ce7648e91052e0a644b9890312ea0d8469d4975852e0a644ba8d3b92c2244a4bace91120613ac01382d702ee34ec30f869d0a1e152447849739d92009c16b81771d220a5c14c8d3b0c42187c308869d12e60db436a80d9139a030c2a4823309d2143a4b9c297053225cc4b088de92e7009c16b81771a7618843088ecb12e60a5c14c829b00b606c4214822c92e73a4414b829912ea25fc063836309f6036c11980fb059e004400b8085017e25ca765c02705ae05dc7658d3a9d9b25845174ecb85ae113c14b8299045a13a427d86190c2e124c5234ec985ae113c0bb829705320a6c115822d002e23dc2748429004606c469d896d0c32185c24989f49d8f079c4c34ec583ae050a761c3a305b93b060a08eb79a6212a2756c20b09513aa627c83528dab031c06c42d78daa0a6414d82d7030e3642752c56109013a4e221859b1d2538460a28a3f8c4219941554a1f923e0a744934a0f86e60d4a505c29705320a6c0d58ea503510b5e75b82d7141610d42198928941727c4220893e85af3adc16b86d49403081c3af49fb8be611c24d3c0c501b1262e2b2896f8a92211246bc4290a450b5e4c582d713e224a44fa8ea913c6113473e8171130e27140e584d10a920504708847085af262c75489a709da235c500892d1d52282c16b8ec113f6124c75d896e94030b2c46b49a79316269c49f8a3f136e009c7488a0f143e28a24d3cea9059624b44d38a0b004e3a445078a01143f05c41b081450c4219946bf4a0f852e0a6414d816702d20054756498b9316283c50f4ebf845a08ac213801502dd290e14b82991485283e14b8299141e290e4fb89611349283e754829705320b2c4d38961141d287e14b8299148625844db498b931627c446bc8d7127d281e02d81b092f3043c0ee48d7804e28fc2e585b91cfa05c426f89970396050c31086010cca35fc7548a070592287c46b840b14660da448548d78b9604b41958335061202ac05f8ebb11ae25e475ec04f00d93ad605f840b0669262e14c829b1d7a3ad44c589f713ea39f401a8171130e))) (q (ReplayFast.packedGroup 6 0x112c30b42d9917e230c50a83f507f60b6444f889c917f228c4f988bf1219190e1858a41114627cc44285bf0b6e0fd41fb83e507ce03ec47688d9021e24342cf8025117e208c6bf88791456199c19d864291db0fdc1fa83e707ca0efc52088a313e610e44618a150922014401088ed03b2074448688bf1b8e21ea451c8fd1c512286087859e913f0c6444f489b87f60fdc44d83f5114217242db8a2109ba228a47ec8fd14563a1c52288c3142a29042df85b707ee0dd451a859d12070e8c2c2888c91fb0dc41fb83f906a236642118eb28cc70fe41fd88148bef17dc33148f990821d2c1e2883e91470c4c45148f7884e08ba47ac3711b59230e4618a2b11e30fe41fb83fb05ce0b9400b842906ad1836306866691870fdc1fd88c31abe2362461c8c3121923b62c08a4101f6386a474c3f707f6237e033849f05d9231e27d82309187290446388c313e6237c476837511d123b652280690b7e16dc0958a35022616742c2875c91bf0de447448c3803a031c1b188c31b01231e1fa83f701f6040407f8a3513ba231c522859b07d1231e0808a3501f60d944768101146a03ec1fa83f707ce231c46f48ed87ea0fdc2c083e891d30fdc1fd82e705ca003c21082b291c71b0c2a948df86ea27ca46dc3f907ee3582469c2570519233e0138e790555232e6dd8510918f0fdc1fd8d5f05ca342c46c848b12f629040e284391a463602457c8af080d230e6bb80d4910b221445ec5c90b6e137a442c3f507f2220c442831907ea0fec45e48bf86da0d8c5228823145522161fc8884917b0cac51048b58516168a457cd6509ad22ae6cf86569153079c0a9489787f20fdc06180c7018a234445f850506ad208e27c8d98902b00dc16048058afa03dc13746d78922153e21c8a28880b00f46ed43ed87da0f34285840519b6153a35dc5e71a69088e06284ed01b235ac111464d9cba283a321c61301a9190601881528c4f014476145fb83ae19e22f7c49f05d513c614581e289df1334253c40b06551256248828307e634742544415850a078a1f9c05100d90b7e1f280ed07d50a7e1f283eb01da0ef2141c0511a05094e24981c5112d08e60aa8d010bdd087e6bd8d2c843b15041c441938842107c17a82c30323004c17441178512045a0a8c6d7055505360b9814281a70d6c35d405381a6014c14f8441004e0d6469d412586b20362069c05306b20a7c10d89a5118a23dc01180c501a607ac4b6812513ea06fc74a40d391ee008c4eb80d3124e049621d89f481a7269447b80c500460d646bd4053853e086c16b805301a6269446288f703d6008c062896d024a0544763814c831f005c04341519d9e0b5a0a6c14d0c32051420a84110442189c0a8414d8c4a18d440a41258436269416b82371389034e029829f04360b5c013844101a622f445580c5024a22d4460823702ea051430c86250c6a088420c84e909e60554467802f0062231c14b829b07060b141a98425002e06c2092c0c5024a0b5c14b82990536209c418814d101504960628441004e0d8c1b4836d119e234c46f84f911820b5c11b8175028a186431286350d46088410f841b083205440aa818f005e00c4463838305820d3c17783a107520b7c46540d38322034c476836906da26cc09289bc81a7064411c80d303260da41b3835b1216244c12989028327064411c80d303260d8c1b6821d147628cc5128253888613e42b08526843b0db411c812505ae0a6414d89d3046e200c0f3899c83270b5c48381251226064c0b988ea83270d844818441004e0b5c0a2821d0c32105c22584510d4623e41c182bf058a0bbc00a835107420ea447e805505bd034e0698192843b110401384ed06c2051448186190c2e122c24a8e9d11f9064e16b844f02ee110401388f1046e051430c8625121e0542069c2d702ee110401380c506d20db40a286210c22064c07d80d283270b5c0bb8441004e051430e86a70c3218943148623052e0a3416b844f0366094c523899d0926079c2fd8193043a0542129c297024a0a4451b89930b02124c74b423983d623a41b4836d12ee04944bf4191832207ac11c829b10161f2c10189648473110401388e283d7076c746414d831e1104013814b029a0fca0c8c1eb137611040138191028e06d44cc40fd819203f20f5c1bf03d106460c8861883d311040cbc027115d049614b810f0b360a4207ec4f3067d014e14f821b00a6275c4618027088203f4310866513be35fc4ef8027088223d407e861d0d4e0d8c1b689d913c213e4092896b1d1a19044ba412591ea277c0138441134603f430e86a7037e124c256858106da27841b189d909f2009c22080fd0c3e190c16b85290a4a110c2a289db138605dc092419185ae0a5c14c829b104e20c4405821d032103f616b814502e62612029c29f0252014c08880fd03c60a5c0a7c7c504ee1cea07ec1d511b5014e14f821b104623dc02981b303763a344b640538436269416b82970536014c4b682531d8e2012029c0c5004617042dc897513ea122c2108429130e10ec49386190c3a188c31a86a701fa16042cf84a700a613442b089f0824b08dc12740fd85ae0a6c29489f709da161c2fd8221029e204a029c023115210ec0ea89270c32187c30e86290c6a1934353805312da25d42458425130e129c26884cd090227c2029c0c505ae094c2498193032e) (q (ReplayFast.packedGroup 6 0x2a941658aa8909f0c444274ce78636176c6734cfd8512168a66fccdf0e52084466f465b81be196a673c13b081202ce30280b28c8311443204cdf8d221f4a66dc10f120d28ee0658a3a99b3291c5108772999f007c2ff8ebc8007007c00185ff8bfe050a5e4c9ed041a27b410887aa8cdf19bc16e4b9b8046050a517c1cb03922a824f9c36d03d11be651789f30ee6084c37c4b8d948a00f4264895096ab06e45a44b43830a05e45a146e38dce1b8c521c3130dc928de1088a36948329045214b2f86ea0aba340c0590d012c5602e80868d832c543fd82cb0d8207445304b1594c607445cf4a2f842228ba535cba503a22992523c211148d296607b8270948f08341018784948b00f40b54a4396aa06dc5354a4183a206e452c4a3f974a06e45a84729841e1ca21f6c52f07d919de33b8408946b049c51a81f8947709641184a37841e080c3804a2f841e0834373493b962a24ec59946c9873a0caa360cbad173e0b2c5cb46818212020a334ce2d1b0118fe31f8e648cb70adc6c283810d0219a231eca2f0ed108ee6ff8408823b1b04364863d0cb608ec08e82a0946b09740318df8946709740d74a2f856e1db2515c2a111c7238c32a4055827a0152514c13700a9289615b83809443082410a875e942b04f450a4a1f9792352c4d04a158bc6374c4d04a0f8412085c375405580aa1022504c60107e51a4610b86f080df01bc20440738a5e154a037c6910a5e238a001c073000601ba4ffc211041a1eaa4fbc0371b2527ce10b82150db527b63f582150ecd27ae04d81f893d31be410387c093c31dcc235877493bf016c04349dd8faa09e43e249db817e2766014808693a700dc16141cd93a6073c0e68a6a93a7297c0e88b8a81b7036c00480709387018c0d649bb83e606aa4dcc0e701a1181e18e8606936f10ec760421f803e087a326c8bf0c9926ce2de8e50816b04e405a44038782100a1f6c5d107d91fee73087fa935f007c76249ab8046051235dc2970d75269e21c8d0c9347028c6734645838a19124b5c18712d518e614386388baf04d42eb49a18bc6337a4bfc3f719f925ee09380c092ef0b341678b8c92eb0a3c14a80eb04e125ce0168d94832f11041b4819685b30d9416c49718f420c543d44645809e19124b5c4430ac236a24b3c45308aa17321a1c3db0685256e02d80571a110d0e1a1895581da0ee2283c5c30b7a141c6d3434d802a0d324a8c45b0585252601d8130928f251c393831110dd251e18d830d0e3d25164a2831b06321ca24a2c727063a223a4a0c15d048524ee1b3836d165d24de16582cf173524ce49982cb05923362499ccd5059e333a227c0c511a5054e2278152925f13fc118492787f602740984659893e019c1ee82ea8c0f024c05bc6590c0e02da48cc4c10855243e2f18d4c921b01941d682ea9217016c0d749078b6a16f42ce43ef87de39ac47ec3f71c7123be19480c08d1f03840938dd688070e9c347840285b3008c16c48ed89da088246cc4fb0a45234e0118d13028904961fa83fb0249227e0638e8a867323bc7438339125610d446982db004622fc4f680c71d050ce64778e87067224aa2f9c32b143513560b884719cce209a16dc4d505960d644768023086a239426a83f507f2271c0c1814511b2186c2f9843505b60fd41fd8471059a133444f48ef85961352476c8e511da24ac1b6894691db23b41ac8823127123b64728363125523961ac8e2891b315141cf48d388ce189a19dcd110675135633184d513fe119c06a46cd9d7a25c226ac6630b6e0c2c23385c909ca263426a83f507f6213c186885c8c2f246c0a3450f8052016c69b446986ca143a225c9490289104628d82948677008c06c42db8896236c22686631406185c16d88d3018e104406c860f0c3e11a40a286cc85b71134227835906c60d9419d895905b5112e30b844b11a7008c366444b8c2e1714120844d089e112c2db84670cc625544d48d9b02e21b3447283591b561594411895914060d8c19d46cd87f20fec36648cb80b606b2461c9051ac223ba45fc3731045228e00f8435039206040a1489f865627a244ec2ab1c5a01c244dc4350285221616582cf0cc627fa366c44f089a24646db892e8c8704f42f186cd0549189e31380d500160b3448046278cc623ea30bc3f907f6113c22688e71b6e23ea19dc3f907f6113c22689511b6e279219cc18113110b6e1fc83fb12c636dc50840fd874603f216cc4eb1196345a092c0bf065903562e485b707ea0fec26f832a80ab336c2a9400b921a228c4f9800b146a0494515835b118628541d18a41092200940638d7f0cbe199c351867d0c26189c16e80fd01aa236402a89b901f6040c4bd89dd03b6234a092c00b146a290445189f307f20fdc6b089b9121a00941b480c50c1a35fa005c90d0016002400183390cce184c09282d880170ce433388a313e6243401288851186285452084910cbe1a8c16e861714560cec16d800b056e2822005c3f907f60b04017800a8c2f228c4f980250672199c30982d906b20fe41fb8d61134e26e219cc2d906b22904451889d13e50b6645189f30b9216dc1fc83f70c86288426e88bf11360b6419c8a2b06a2366400a84271ace0b2450443399482228c4f988850672185c32f889d9afe009448646179482228c4f984391186285424886a305b60bc450480371ace) (ReplayFast.packedGroup 6 0x2d365e28c9d02ee2dea5a5c0bf09c11f7e3ef8dd2956333d45a58cf7037a2a3a556c02b165d29965328beb155a06f45d24a75817e078a539ca7303ae07145a64a7394ea06fc53047df99c61f7a52fc49705c9223e5d68bf715611f7e3ef8a5f037e29ca3efc1d70fbd21c64478ceb061a21c266ec0cb01f1314e01b8950911f33ac447481d840a20725ccc0351d9d2a8e1b28aa2972333741b18b32957b2af45cc8ac0957b0d841b68abc8d972e443658c5297eb2fd4573836715ad2fd61b5836918692086102821510412fae5328bf496a311740b44a798922124c5f54a6594ca06fc53c4a6594ca07145a847758eea09243b14ed58f5a09243cd4b4b99ea06fc67b47df838a07645a5473f8e7e09dc3ef47b794b62adc0808b668beb00c42fa477f8efe08243db4af595e22bec1b08af49da710fc62e4ac995921d92767c45d02d53b2e62e836d15c9326e765836d06c6326a765cc8706ca31fa5ccc36317512e465c88c5281a72b6c5708ad701a62b7a5c8c36506da30b2288c4eb0a212aee5c88abb06ca2e623bec2030ef93b2662481bf17b93b1e1c4839e9d0713046a98e829d8b11bc236889497ef06f45fb4ec383e637fa282c1d71bb1024e28280929c33124c0e2804f1c3201b273cc439199929ae53581cb155a07245354be196c6075c5444bd797c22f5a6eacb6917be06fc62d4d4997b206fc5ae4bdb96be06fc5ed4c3b99c2352461882c9187533866158c370596311a5f0cce117c206ec5b54bd797ae308c0df8b5a915717844558dd49baf0f1443c4c7b99120b3c1668c7a9ba72a845f781bd171515462ee85510549372e2e585c91b3f39741a84b2988d6135a589cb2906c22c4a6c2ca8d0a922a42365c6cb15bd352616682cf184d33966e98d48999f04f42f18dca8d6f1adc6e84ba7837a333a135c26b1b3e2e9a327c19901d60a1413740e381c63614327864a896303c473c406f89622f246eb84b11792170c672806e9d3b0a2c6aa4e1b8522078a6ebc1df05a7172c2e4849903620b4c02f813099cb0904500c1df04ae078a408c3d90b391c6628583cd0ba9154638c855090131afc10e455380620552258c0471792204425e8553010201e4258806e8aa7011c404406f80de154a4a0c3d71bb9203e1038806901b00a404248099c36011404246c782762802343c3351925154e0c480351bad12c62e18941048202a4203ce9d00310f56672816e816702cc203406f80de170c0c382428127033c1aa407387aa1672037c06f0aa612f403983930962081c404880d0126200a2a9c71b00e501be03984670e3601bc422820701bf0924401406f897a1b1c09c82070bba203c4018809062a01ba039c467008e1c0c3438553097a0e4c39585dd01be01ca343c0470e06119c3438eb08e07211412487028d0f12f434340558a5e0152386c52f049228aa363c207103d1a1e39587030a5e251c39380558bba015206fc6c70d0e1c3438480df0e0520462a9871b842e20422a9c0471d6101ce2a980730a5a1c6a760c207101d3a8e0068ea29d7b38441184eb3819e087274ec5cb0b9227a245ac5bd0b6a0f8445a4e97813a0c9406042d380c6399a11dc23b05a50a862ee82a09d2b149c2ce4e8588b60b1a73cce7907793a0e04e8302945717745154e7987760d241f54e67893206c2732c0170461398622d82be8997107c2654e5183be078c14281b089971084265482987962222409c52d10511d1e3a382811025375e2e585bd0b9216d46eb4e39892e0ba270dc5cb0b92349e02c805702610ff61fe86e0946b172c2e481f303ea28d2681c5cb0b92340c6b38d26870300ec16141238a5a0adc09183809bff12640d64df980c604c24e1c9c31c011ca610880470e51375e6cb816e997b1f1c6eb8cbc9bb701ec00c4dd784061f1a6e7c1cb17dd36ee11882449b6f142c3a74d63878620fa681c4990355283e2668a0e8d831b040e48d02971f06e45a546f39cbe358a229c45309050bce18d86f2812b025418682f281bf14bc06f493392662e3a6cfc0f3035935ee13c8a14944b1264465491995ee102c579465b898a246206fc0df144915ae2b580e504f209522d4c5310cb5024e188809305e51556235846f0ee515462aa85a90aa135de1018cbd841e1bf251fccbd147d2f263e38bc9097e080c4034d6d81da044a2c6c50b0b1935ae0548130972b12f45ca4a298bb628a2379c30d0de5359e02f81ac997b072c65e4d65812a0bce06f82f2997b2fd40da8ba48f07080c106878285e70adc29882f29913324c64482cb18f929f606388d2926724cc66582cd1979290653e8a409a9b0f746ee4d3b84ae06aa69ac4bd06592e5619684e09403176c2044971802e005405446eb92e2280410682050dd528064b886db04061b724b8c213041e28021fec3fd12e10dfe06f837e94e3055c0c441b7836e29740da8a70836f07240db8b488ceb0b245ca42f38cea0bca66cc937174533061e88281143d28de1248072941f28dc5074b8f9266330249bc937171d28861dd83b501e20d4a091c12305e51a4651b86908f8333645238a21040a1f025e4cbc9008e337a51aca35026134b61868a149a47009c1554d1d84c604c24f4c0cb0261162e2c5858719411f5e3f682490fad1a4634889e89a2f0dc4157469184221a42689c027028927364e686189a1b193c35a4d039562)))) (q (q (ReplayFast.packedGroup 6 0x12f41938d04954b179c6de46ad84e61ab40e381cc8d5b1ab45b581d3151d29ce2bd827094bb06743594a3d85ea3baa51cc5ef1a2a0b9a513c4270846120250ec16d1b2200e4684419383260bd4158800d001e3abc1614a098a6e090a502c3cf121d14a61cd85289013202468f49f5884210a429449f187263a624f7c2170e1527a61fc8e1293cf109c2118484846713fc119491789d6031c48b472f8e5e0c6c18c873093c7107c213852893bb06a402f8df893af0eac1a749c599362bd2285c50b10750886049821c8193032411048178b862e64121414b90c2205c3d08205029526d623b847d085520765fb881d0f5526960ec8a5c90d7277413f827510d5261e20f82c492db0a6c2f684bf0b9924f614c89e91b6524a67118110918b369c26f480394e62fc45cb81bd154907ae0f588c5043626944c3893d05ae0a6414d89c5046e200a462c1eb12da01a40ef45f985ea27da0f5c929130e07ac46289b50bf20a6c14b8eb913ce27d4248896d03660b5c4d789950c32134431286a313e2190414189e305de27da4dac98705ae05cc49445f9930e081414d82971d72279c4fa81eb118a12444b681b3130e17e41058929132b10ec75b89ae8bf307ac462829b052e3ae44f3896d036627d449489af003e282431041eb93ea0a6c14b8eb913ce124449481eb130e0b5c0b9896d036627d410489b683d7261c16b896d125205cc0f589d7036627d421d81410c3a1a9c14d82971d72279c24885f9095925b614b898713ea25b474688c5132a0814104829b0356074424589b7125126564c389f512da3a3446281d1132925b64fa898712da24f40dc899585361ef249ec2d703ce25b2484c5eb09c523562b08db8917b12dc6b2414b848e052c5d948239636292c0818a8285b7385c4ae40c5927a03143318a04818b031400582db07ea0fec166832b14390b6e45e80c585b627bc67f80c513de0b6e411899503d103160628e8f1e21031646a89ef018a10fc7438a3c818b23544f78909018a0d6416d8cfb001524267478626818b031474548d591aa007c4ca84410286188433289b510470fd42e283fb06b2242451e8823144e0d8c31389f70ac23b1a484c36d121126d66c08a388a23108468d444b887e112c28849959472072c4ca40c5818e03144da4f11801606044ca49b5936a236c5134f0f89d60cfa575cf0f15da0d845754f0f86da0d8c63449cd939a050a2eaca45014e3baa09bc3d1026e1752344c3c7074d1a0e34486828a2b147428a842a898f0a6c26385cc9e1b115c15f40f181ea03c277bc0291ded1cbe452831d0e5d3c2e0c384869e1303dc2be826c9e0f115c74c4f05888e10aa078c0f100313c0e09382fd077937be09383bc913303dc6f7450b8a163b8c44c450b8a16211a2bac5750af210aa33cc1b30cf13c0604e83069dff0194175453988aa14e42154efd805a01740424efb814a0062002c36d00093be66a982fd075a04c277bc05d00313bd602d8018915f060c4d5422189e6088216ec49105b90536220814c896712cc1e78313115d3bce28985190cb53bc614c85370b9917be03385ee9ddf0c9c04d84e71dd700f47754eed88f211cc215418f8022063a775c46305853ba61c985429c8f097c7234ee7884a10842424ee589fe08b2740c43f1d013b8e28588449dc3342c04f82e89dbf076c04444fd8a0213f42e64edd8a72173428083889db71ac40d7409f813e342276cc86d056e21da76bcd9308ae0e0401e84e689ef11640b644f589ee13d42e64e959aa615ec24f826e9c9b17ac69c4dd18272083c13a82a29b5f17b41948d388a6714d4299842a8c130c742f0865d0c1239c2672c4bf1ced338e29b8e30989f17b427242e385c60c225e3c5e50b392ee62f384e29723044c3c2c06900a51b7636e8785040e1b9a59bc037008a356a594cc4f1772060c0be8b36964b117c2e64b0f884210a4587471b8e363ac236ec21704121b72587c56f1d2924ee00c8db5006a07fa3ddcb911b5e24ea374c6e9042e1eea48dc17302fe2f1a35ac1390545181e09c85e10c0e0a8a342c5d91651048e25985d908d6135c35786b50d0a048a336cb0f16490516011891b0289154609c8550824719b40914ccb985631141b48adc8fef109c24042118422085c10787f68deb1f2c13a883084231cc410886f497232e446654bf597ea30bc62c836d15c1322e1b48c2c991301240198037060d313e6088ce316b100ee162803b1a09238e01b8048913f313c618836315c50a9647182a48c9330bc626836315c118b624d82e48c570f8c2d242558b7a16c426f41ed8b7a16c419c84de831b1774090c13d19c9047e23c84730119046e1018275031a178425a811b03da047c0908e4c823718b431586490ca2095408d8dd0867311d423d808c81bb0ce400540d788820d8c44f400581ba001406b442f8922072c21748af8bbe04dc4574b1b8202041456a4b0f961e0b2c58d4c3998aa30e41658c2e97bf2a340de8bde98f7322463d8c830592322a76ac179030a2f4216cc43f05b12ac65208ab09be312dc6f849bb893226ea1a6c539069926be21d89ae9a9b15c46a64e4b8a82090a522c4631489374e1448e4a99ef304460282cb180d33d676a8247049a219a5dccbb902ea2da25c6c45d171933ae76287a299c705dc5d94bf7842a2fae104877a978b324c5e1817716f1) (q (ReplayFast.packedGroup 6 0x373a5c5cb8f171534de01f8e6b1bda389a1efc3df022518163028e689a5f11640c38d9a9a270e0c202424b804a10f41254d018ab2157c2e64cc1880a19ca64bc36906c6325a641c4bf102d313e144811497e311042198b6897270c7c37845358a6a119254fc31b0e15208e01580488af715dc2bd8eec8beb11442fa470190462e4a36eca9f196a040458145e38e021b7225bc5eb1b79025625b80948243178c0904bd583b6391a1bfc53106fd2ca61ce83348cbb114406385f48b4316f42d046058c0a197238cc573050e2f4a2b4c569027a1c62344c37f0d061a221bfc33706fd2afe03784de92a30f8c1bd491b85962b5a0dbc1b7123525365ea8b59037e304a48dcbd516b206f454048cf849a330213dc5ed0652138a083c27b020d229e2f0820909ad20de44c83e882a304ac2e640fd804e11040a880fc8f7711046894637846e032431b8d010aa51dde0878d368813110446742df88120b7a398c4410285154e22885528dff16ec2cf46db92362ca22edc0fb07d110062ed84008d1f178c7348d4b1ba1177e25e83008b4f029c2d344af918e1afc06584ae858f107c2138473118908ee280834e840b37ec089414b829622941ca814b058e081478986ff114a00dc11d809b1b621cc467c445f8bbe1ea211dc14b04760b1e22f84e513a633e471b423b806e012400787bb0296081478986ff04760a6c331894d058e1aec76d42c78db6198c7898037009200a44528777058e1dc44f88457114d0b1e37f8e690d1e049c2ea80a70ed220dc16387748d1f1a34323829b09ce380467c868f0eca3474120468f84f215a4347494d8f76083c37048a78bda36f241bcd2d198209cc08887348f77081478987bb0baa052c67c84e50476229437f80370e6208345f847bb8296081471b8db113ee13846de85ed06591bfe36286e98baa3422204c28112990b7e41b894c84770b7c11d43ad8052078a11dc14b040a25442ea8d3d19f2139445280370e6208ec0a58951114a08147758395056a0eb417a8e0904261cb21d6c30506160c8c1d782130e56177409e840885bf0b7c11d82051e26052c4a885d51bd233e44528663006e0eb47778049002200ac69e829b1a3e24bc37f88c7071e136c374867784261c821d6c58105be052c10289510baa34f40ce8cf909ca229478986771bd23bac01b8d05075a012401481e305d635b414843af84261c9a1d6c8a51a7a13943dd42df829608144a885d51a7a33e427288a5006e1cc40a5820512a217547758f131bd2229414d8037009200a40f182df1a0a38041d688a685bf00dc024802903c6175469e819d114a33e42728f131bd23bac1ca829b0cc60c8c1d78dbd0bce04c41c782de875f279c26d83af0b9908ee0a5820512a222947898eeb072a0ad455f84e306163bbc1918dbd08ce08ea1d7c5930afe0ebc098423b8f521eb437085db04752afe0a588a5071e2afa11dc13b04752afe01b814b040a3c4c4a885d5114a33e42728d3d0e62179c2f68de9072a1b7c42287950f121e643c7813b0ad21c6613c871892a3052c10288a5072a3c4c01b8e370e5e36c44fb8127009200a44a885ed12360b1c55f811104e613841858b43908a1e1c3ca824914292afe2f386c50332386a4a8c4e307260cb2452c4051c6e2052102c2051e2e121a33bc037001e1cc44714205829600dc102872f01361cca102c677114a0812453c011001e043407c4205880a0ad41c98945072a08143dc82170dc9081636f8797108a04ec10248a5880a33e4272814b1dd634542ea87bb806e1cc614d80431c02018c78882408e5f38dc4a881fe8dff347435f46e9957e06043dd46778296246c7758d15080a33e427285d50536198c01b82b5072a0e4c1c1838f048204c40658063003239ac01586e90bba085433b824d08de2be46418363193119de39788a50e62229c09d8408829719dc522891b08ae3a6478b848508860e0c5228e4b029619dc01b804900560e3c37f8cf51389207e27e83548cef052c10343eb871e0faa339c4e50485177e39c8cc10f5d139622f85411d3108162ef846b0475052e78d814b103a3c4c1948c4e8297052c40e8f1b16860ad478984e506160c9c78a813d0bc619cc1028409103d19ce3d0877b0cee37c2204c46f04750b0e1c78e98829720745a18f1b0bce173c270830b064e34bc73f8f15027a00dc1618427102a291415a838f07061024725814b0a421a3467a8673138a37c440c4f1b9686121c4fb8ee71e26027457a832709c616e478c83ef1aa53c6604e80c09e2b206c10287a896873c5440e4b3b893a097c0d8491b92362d0c59d4f159e320c9c78a4f19903a17ac78984e51e2f115c1ca8e989e2b0e5440a4f13897a314a5f5cbeb0f2d35ae6938d6a840f1b7c10387789e23032c00c42c79c6e392c1638ef588be090a399cef50e661c4a77ac215042e1b7a742c20f0ecd38e671b8e391d09235e21088d6862b1ecc18a87b89d0b342c0fd4e13852202140f14df989f20d526dcc5130a3210aa399c2130f2d1ba6374821504261cca68dce371a1506e60dc8d1a9acb00dc0148ef49a37079c2498153000e065237fc20504261bfa52ec42914b91c0610a82050e011bf610982050df91c0610987009677246c59d817b16f92fde3b38bf184261bc248dc181123501be25f806e9767078c02d81dc963712f47424af5813a) (ReplayFast.packedGroup 6 0x3e2330c06301a90ba617482e709360ee232ec7f70a41189e21d81408017002c6df4613801625221d3c00b074d18360058a6c8c07002c68045f580163b922f8c00b1469176e0058d6a8ba3002c40f45cd80163472255c00b0955172600589dc8467002c11944c78016131a2e2c00b127916de0058ef88b1b002c6cf455780163b7227fc00b125d13f60058d2689eb002c27e44ef801613d21eac00b07a913a60058d6e8947002c778444b8016259a1fdc00b0d750fe600584fe87ef002c72c43f5801639721bac00b0d350b9600586b88473002c35841318016365a097c00b1ad104ae0058556824b002c6a340dd8016173206ac00b026103162e8858c80970934321400b81ba002c02583fb0c4e27dc16488fa80170374012804b07f20fdc1fd82c9059e2054005893114220db468c863b0cce26a43098d610daa280a025c04b01aa031448040d5809624d44e5817f131d031609580c5025e0dbc0258a1b018e0d6406e802501aa24d44988a23089616042db404b81aa012c092837507ea23740e588b0825f035406e812f024a08e417283f5112e18321fac37501aa012c0e481d112850dd606a81250096248445d81d713350b9606a8125009624c4476899e81ab037400580d51109012e025890102560314097836f1436031c4988a2301ba0aa61b6860c825f0374480893114460db421e8025139617146d58545122e286c46d89ad0482128c2868d2f046e255a025c3fb01ba172409783f7024a24c411c83750552012c50b88dd122229244748021087a25f468488f105ca013c16a8a2d0916257c275865c8097037411c81e91116037411c812512620fec1ba82a90096360433086a7087204ac06284ef0951012e06e84390b9204bc1fb83fb11c222b444b88cd004a23a445b8d0911e20b9c24982d511a2012c45984eb0be90aa609280dd07ea07a445880dd0cd20aa21fac12501ba23744888a49055238b468c42a981ba014401083f507f6284c0364239926204941fd83f9102a0374154823914220db447d423986b2037415383f90b8a0fdc1fd85db13aa32e44708915133e13a446d8d9906a227041208429002e34bc1768963143211440188179046e014411c45db86b203741fc85c507ee0fec1b6836111e622b448288c311b636641a882410852030c00b8d2f05da239c47f8031046e01442f845b781ba110409580c507ea0fdc2ed88d286eb03741fd89f7024a232401083f5065a0cac05584cd131a28340e88d810dae199c4fe860311d21b3216ac035030e378206ec2d501ba04ac06285b707ea0fe42e28375073e33ec2b2466b9a6234aa331c31f0f610b5633189e5127203744fc89c70d26119c16a866313ca19ac15b89c7125624e41fd831b0e12011c3c6817f131119ae06e89f9138e1a4c33189e50cd624e2349c5b70b8a262c005466b87f60fe4425830d08ce0b5616a866b0d26380a2dfc4270846120a06ec12b018a0ddc2df80dc892b1a8c30086a70929284e055832c91870fe41fb88c29363109c293493987ea0fe41fd884d056e2162498c12b018a0ddc2df491d846e154a45fc4590905223600f8e8085bb0b740048f0e91171244249893111d2247243cc433004a0aaa306cd19004a183243ac7bb088237dc69145bf8ac236aa274c3f907ee030c06383511461128e27484eb09da36644d8412b90ea16fc09585b7077e168a095c4a302560a2c43a475d8e5a0f0c392412b8256128a3acc029010e0c4e009804882570c4c1df812b022604942e485b709c51d4e3a9888911260f1c43d47538ea60f341e0888c8ea722041e1887886270efc09583130226128a2f9c75307a30f143ae83c30eb10c4e1df83130be621d21e2c3c507a2223243ac3f507ee1d166b188468be716fc2db88bf0b390c4e1fa884106260fec6eb83f707f6357c1fa8a13017e0cc2189c31307460fdc41f4313877e16fc2db83f507f628b418985a304e624e442087c71bae072c66744a387ea0fdc47c431387ea0fdc1fd874511163bb42518875062617ca776c7e707861fba76dc3a306be21e26ebc843062620e23abc757079e375a3abc75907821d5a3a9c75310bd3b460068ed09d93170c73b4e839b0638f2739c279143d17de21e83670b0a17dc6bf4d639ac621023a9c8290ea5389e2f684bd0646138a70dc1390e192e460948b909c17388c0894df180ce127c0d64c4f81d6313a6f6c275199d3746175849b0b4536fe138813103e236fa344c3db0d11356652283051dd5290e01b88228da30c7c09d86d0862f0c5c5214b25818e0cfa130c261052128de2b8859e823b177451b82490a5e0472404c8091dd6392a559c5c30b6a1592536c42b0d62120222dc28b02310e9e22d8b2486ff0e9c1bf4a5f88d639ca476c8ed14d928d614d895b1ab2392204fcd0b1472297c04f48ed8392072c55945f18be223b20a8c12902a1181e10b860681fb0d6c07e48a7896a229a3bbc0290eed20462b88810829b009c0a649d7946a25da398c0270e61140628089d6915f10d4457496d87ea25b25eac05b17a902ce09d80b29a073a0c78049778932340a49bc977126d193627c864c946f177451b44a59d922d8a244c4390949039607284889b9f02746824d878646377a537cd8714dd352e1ce884492bb17a4705468981da0452341c02112b90e9e34183a68a6314c43444b8f836a))) (q (ReplayFast.packedGroup 6 0x1e040da4203841a080a3c0c10f17221b920dac04703a206cc72d8de1017e06d2101c2030f0106d60238a47036606d42f5839d09c61b9c3c18a250efa0c3451f41b5808e291c0d981d117923b9c27188cb0b6606d450bc24319e9284e21e84411cf22eba508c05d061128366b38a40941733fc02949fd86ce2bc24f2cbd500b63b0c25549df919612924bec29701ba04944be4539894214e2375c5bb13c907460d981d113be1bac4fe89df03a22d2c5234a03817226b24fec9df03a206cc37589df03a2291c0d981c703a2290446f84e1017a27e606a825d0b91277e02389de84bf127412f49e5894224e249bc57d14b119d649b8cd90cea2e720e5c5e709bd06d60e58bed036a2dfa0e5c1cb16a9022e27e808a93bf07446bb425f84be06aa4eec4f506a527562f382949397184c16249c789de149c20f854293831a6c0b349a9817613f407c49498b2625221eaca0b07a902ee05d80d48e5328841a743d59ace10941ea41d18e5226a40e88dc9097e07cc0248029148124562dd825b048123ce14d81fb1a1200e44b946c1807205b20f9c01303e50a7630982c083a326a414e88f3097e1ca40ff8db10146052c41186c103a2072c48a48f38e5207c447989a91b7a179c14d81c7036624d414989ad9cda0352479c1b3041a23ca14ec9a909c206cc14e49a98e5227fa4cfc5e50945266e25f829b0bd614cc06e4973826205b248ac97314c11ca63948dbd122a17b42708dc91a2a0cb24c7c3690cd12636334836d1991262e068801893130d2c1f2497d8aee10aa48ac729154a24520f9c00d03e524560e381b3052a0a3c48a8188841f083c383497394c60b2c534496789ea0dea4b1cdb9156524ae212892a92bf0d8c1b68aae92af0fd41a9436194a2295c1b08a549293166406e494392860da41b58c86928732041b68ca0927b0d9c57b49398a7e14ec2154935853624c612e80d4877703c41dd449b89360372497c399066924ae214854292432dcc5be82cb16e924560f883f692230a6c36649058672168a480c05f0151237e2dc85cb09bd17c62998564839b2acc73b41c7836607340e388df053b016c4ed41c7839a237c02d81b30052071c04341f3802a24ea0e3c1b3038e240414e41c7839a00a446f829d036607c40f980350be2237c14e81f3039a00a402d81b3038e13847268459030e23c40e7cee7035d071e0e6829d11be016c01481f3127607c40e38d2f0b8a3c2a0e3c03511be0a740f881cd0052241402d81c7053606cc48a81cf17120b3c1668b8112222e0a48ac03500520a6c5d682cf059a2e5c5cf8911914a3bac6ad8973060924160e38b87039e2e9247dc127022923a62dd85b10ac9234e08580d48e5f0fec6a183e4839b071c0e642f1806e3bac39741c7853a06cc474809b11fe23a446981cb038e072455082f1017e061c65b814b059232ba469c29d0366234c47d8901813623fe5e481fe91f70a744698e37038e072c0da8bef03922a8402d81b313b632ec65b84e1059a33a465783931149234e0e381cb197606d45f781c91542016c14e829b036607c40f988d3017e23ec655802d196e0b34657803d08c63a647758d5b12e6341247dc2cf017e32da469c1cb038e06d45f7829d03e232ec0e48aa100b60a6c0d988d319560b2c657803d080a00a47248e231c0123ce74286e091e3026c6cd893b01de1b52114c22908552386299812e91a700b44ef477d841a1df2178ccff19550a760d988df1be20a744708b8511e2234c4798a25119602fc6e78425170e274c1788b8291e70734470c1cb11e206cc46f8df1053a234c4708a25119602fc6588dcf084a32dc4e98caf05e30bc4023877c91e306cc46f88e7039a23a60d988df11c2239e01489de91c30a7451748df853a2e2c14e8b8e91bb04c40b748d189fa021a14ec29d11a2071c0e78b7e91b7388c06a48d391a205fc0bc8185167a0b545c448d196e2072c63b48cd811a1672464c0411c4604520d3c225034e0062461cb6d19e2317219dc249108904fe19d813e91771bbc12486fa85e70bcc37848b794d62f8462448b394ce2eac5b348b181e20ee2456c12d01810ed62ba83b48c2316cc2e184e281b70074308860101b5225e2488eac91172824121845509011fc60ef825d03c50bce17983110fe122165ed8c3c903f2dd45e08173180d1bce379881e8ec710fc4d5451591be127c6ce86d30a2a354475c8481024e139a3afc7710ec61da43b680950ebd207e72f8c128bff07242ff42ed8836122c19f83a105d917fe058801f0bfe1fde00f83f28cdf124433747b996f2302c0b98bc28d3305e40bf8b40894b28fc252467f87f208ba338c24314121154242457b8f7215ec55481bd17e515ee0df81d714ed09a613481b0883b0e7424343a3852e15ec06e42dd886e12441d184eb0d321074338867f05b91ee65318b9f038a2d3a3d9c0c112f61ec606880988f1b03cc07780188dd3314c61d46e7864e343a372ce6d01aa02e408941218636048236ac29901a91b3604d80d48d773c0464445798af20c6418786e51e021ec22bcc7b90dce0c3478087b285c30b842bc8def06111ae62228484818b0f4c06246b18882348a34dc03901a90c1e0938d5d19da13041834693971a1ba452246698cd21a4c596836716211a4e1ad835d163119a65898b308b9b02f46d980d507de17142e68e6d00c6) (q (ReplayFast.packedGroup 6 0x354354ca6903bd0fce4e881eb1182008421c84131c321aa44b486011d760fcc4e448618bce28d449281de8a873b9c4f385c708aa150c242844303be1c6446581b0861b09bc52c8e8f10c2078a137cb4b14b2138418581e304e62a1c08e85e71b7a137c5a886da823b04741378d2f1b6109be137886319e909be550886314b229ec1864229845209ba53dc07f14f52a8608e8d9110c62964186807d124202fc05c8e8f1dce207c4fb803715ea222406a4a8d81960352431c11d0ac2296418680770bd602fc27180b908f201f401f8506861b29640f18aa119ea047455080959a5e36c42f586e7151a29640ef830d0ab634bc6d885eb04e60c2c26c80bd10c60b5c1ca809490370b5c0ba8179123d025604a881b02f2333a550c11d1d1e29640ef8273023a34bc6d8886106160c9c26d84d9017a24945438ee713ce077c490866110c606c422a85430fe23802492c925151b0e5404a49258ab6218c490c92505ad218e06e86611675218669782731e3227dc490881f8d322424164881e861b1a641238863061a2182490c7a91a5a1e82484c909180904765a5811c91bf17ac2b2411d94b2047414b84e10fe2298a08ecb4b11be2964270830b19ea078c1398b430db6052467c8d9b083e39fc67b89210302211408e8824950f28543ca4a7b99ea117a46fca590bd6137c6de84b911be01fc503829103b9237e2f584df1b7a237c52c81df1cce025c3304a7785922f3a537c22b069a08b2536ca5900fa01dc505c03f017e02e42838bb884db01a450588de84530684114826c8a0f172c2834a6b8852127449a80dc838f369c0e3477d908a20f4296877c94d3018c0d84a67999226346618668858f0ce406e41cd88fe179c46f8e6f058e073411c8db894c702f406a4a618bd60b1a52cc4a10f8d1cee39d87d48d9b1a6c366816a94ab13e40684a51849a1fb2492c98302e62492484cb7302e62efa3dcc25b04590b9e03282e68d331ee434c890894931a6c0b5407580ea376a523c29507ee0a3a1d5c3ab07c92906277894e947f0934422473b85021cea51ac11f0ac22f4a519c57317a528c640a8e2918f528be2de85a2945b0db41b28ca88a7316ec29c4a2987ea0d52512c0ef1cd5288e36a8a3b047d288636a80651cd51f7612682470fb91d2614b87488ce729143394a1b829205a4098c2d7026128661d389ca8eab17ac6e047498f1a035213fc27f0ea909d613a827d0e9122260788efe8eb72fd4667887a8eaf1d5c444887b07921d6a290c4ef0a4114f629e846492cf12fc5cc494d980a30246078bf9181a03f45ac4507880e00641fa8506837b2db40de8be28a6714cc1d1490996c62edc0ba8c0a8d730a5c06a44a189421ae427048ff9b72167a478c3951cc106fe5f38b71037e31da465c0631c0122160df81d714f51ae64428f130d72128448448858d7217ac0d98967094201ec74784e31c9a289444284a50592232a0ddcbed037631da465c07b11fd1ae6465894d094226cc35c88f108951ae646580470942129403d86b911e2343c4e98885059223fa478c0470f06372416a85b3142d232e0238ee70366259c02d88cb121612fc6d8845911e128360ea8c4891e300a447841ab893a06aa4ffc643108127e624e80dc83a7074c54e497783aa075c54a4967894206cc55886ad12ce17ac726897709c5259e0d984a11562011c6b88ee71ace0302250c0bf156227e425085eb0366259c02d8dbd1bfe137a4b3c6ad13f212844b385eb036636f426f84b91a7636ca4fcc9f9017e2ac24fcc967094217ac26c84a308f211cc14c849d08560fe46d94967817e259a4f2cc0316b20754609496792ce2ac24eac4470561071653481c516a526660098166812b1e6c3d487a10ef602543d2496791721ab425085eb058e011c0d980bd1b3636c44fc48b980f622e44cc81d7123d2596667884087630a642a0821d0aae0374066838f07120ec41aa4511835614440d448ff91fe30ca4a6c07b12ca26640df891e926b11542a1493180c606bc0d680ef097e24ea250c0bd017e1ab455884a1052e24c2250c0bf15621ab405e8047036624d473788df051e2a9425049359dce08340d5829b01a924b65468a8505962a1a48dcb6916be0b2c5ae47df9836305c1648c18838301ec3ef891b03a607045a3491b80f629ba356c07b0d5a2d6c54181d7184521be571891b15b1206e4318883103622f443748ff80f635223c1c07b12991e060128ab68efb21143a58a29108112860d58239051d097e21d8ed2841f24e4120420d80c628ca101c257045a10a4485407b80f6083a0ffc38f0a860746277896683930e6467d41c7894210aa03dc07b008e27fa03dc1d100f636c422c8dc90536011c0e38e4d0b9a366a0e3c1d100f6372404d829b008e071c0d98ee70d9a24d40dac063035d01ee03d804703a2071c0d981b50bd61b9c1ce87830efa0c340ff8a411d1e02f40a5839504060adc4fc8053039224b20ffc07b14d506d603d804703a2071c0d98bc91dce279c0da84db017a290412f81ab04ba0a5c06e844b1c021b542a141b580f606cc50680c080f706d404d829b0366071c0ff810900f623fc34d88da83ff06d404d829b008e06cc0e881c7041a121c5e481ff13ca3732106c29b1b9236c425f8bd500b6116472d816d041a136c2518ee7146602ea106c9d51a7106d60e881c719fe) (ReplayFast.packedGroup 6 0xe2427c8c318890c3e187831d109d294e51d8112861f1c2418787128dbb294c36e415982b238d2169c2d306112eae5cc8add18862e961b18c2a973f2d9c2048c2e973330ac2048b6284570a5c11548139c223bda14ec927053914be29788128d671acc6f581f8972f0e2c71f4a53820604145294307860e04525cacd1b1d7107e66da81f89727102c2504b8f9a2a17bc2d34b8d8c922e2e1af8c8a93df27bc42b4b89942a21525a8c3e308b529160938110807329140b38b5100720c225c2c0a11df516862da85a084cf03541338aa0970715c411d4881910209e44344b8181da0eda065c0cb045d294652887608bb7042c2ed47378f1209dc39b4aa78bd60e7459d41478922051a551c25517a5257e4ee84a086c30d844af8aa3154d2dd6093812d14312dc67378242934b0c6c3d44013874e004c00a89a496ab015c1844b538e1a2092415c845049220aa413c8450492209a52eca5d11a92d3e046859e9697179c4824b4999ea260a330c05f0cc1189e2098d310c4d2d065818b87194e035c65942bf926e37c444c4191857e0b04212819086cf0d9c2c281be8a631cb4390871d0e2e1c8c2988724967b0ce46994b3b812a2c6e5ca84de8b17164430145898b1632942c48c9e958709945614b139e120f921d1c5eb074613fa24bc4971aa52bc624981469423015c50841bf837e35fa371c0670dc524f64a18af1127a2bea4fcce8d13f2242a588c4930a9d2bd62b9828c8c5b3954402862c89130d244aa41c3999e1dc20dfcd21091106ee0dd81c3037d2bce28b851f085528163d187a9140a1ce256fc4fd0109051e21d8eb7028d2b6627a834e903f12fc40f4aab897e38f2400c00d058900ee01d8f0c8fbb005455547758fba1dd2236c46d10012b0e24e857e957b0cc445b4abb812a0cb23b4c45713951b3e04886ce89671dc43b987690e6a12cc3b540a5814a3782559c44b085524e649c8242955f13240538200943b116450e4aab802603e434d49779272091242fc2411b21070e0e181d5169106ee0dd8b7e83a725dc42f81d316fd269607c861284c7098c07c497790be25dc4d24aa98d363782550ca8d0461279603d89e490bf2a545b881d718ed20d641a827910bd296629b8d8314b10e9e1d382c494f72af455d42e781e20b9a52cca59025d29b658d84dc94cf1d2c1408846874f35d41d34a5f821a03521dec0f1077929762c8844a8dd7042406a46698b861baa250ca670cd20dac2504a5982c614d24f5cad706b62b7a35cc1fd13d5032e06586b904591eae76287ab08d61eb252ac49705d51b7e55882570d59126e2f28564892f125c24d431f8dbe1e5c18f8794947f1eac18c87a893a327445fa4a35855e2cbc17583710771282e321885493a30ea4365401d90c600724e4c18502fe2e8a4d4c36d1075265640a8e99098a373a4b4c519025d09be1378b7892c70c0472782d2924b28041184821904237c2490c2f51d5e274a48bccb5155603fc59146e39c721b8a31dc36d0c7523be68a8d8d0b4d218e013886291db2ec45da8ac304962eea241c4250842120a410ce4f1a151dfe410877e8af30c2c2bc48cb81d629a2461cadd06d6312a460c7eb17261fa2371c5ef1e123ae206dc0ff01b5198e6028ad306c6303218bcc5503062d9a18ac6e3062a1b8c18b8662803b2a1400e8ad690c7008452d486198e231d41658c6e903f058471a41fd9cfa00d473d809b03f9206e03d8bf6874717ac1d147f191da230a13ac07b1ba9053e13a814e8407076c10143d583e20f523dcc07b1bd9092e1b6824a8efb176452f46fd88422972091c30f02451b9e03d8bd6843301ec10c4605903624822a1c5030f710b8626082e0829b01ec0a64131829204c21f8c3f11c750d961b28916880f075c4ca43fd80f61f1a19dc3fd0f51081e37e820686532d7461981d715090c9e03d8ab715ca075c525422981de08a2189c31b0c0909ee63e8af306da325210ec029010a003e0078312817713ec52a4095812a0ca42708095073a02ea066cc07180a0b2460540bb812a17b437389f71d1e36bc16a80bb012a0ca43088245008e02541948cf5103e1e2a05dc09504f6296405d8077017201f401f84068177025413d84b91b5e2964477809704b1025604a80bb1b66033405f80950176184412040cd812a033405d8e6f04810336023809514b20cec05e8ee70daa03340cdc1df0fe229a2066c0470676025405e86d51cda0c9c02189f709b20c2c2338a591b92066c49d80cd043a1df427bca3f0f150cee05d80950c22011c14c824508b225ec366425983be28040d840bb8676025414c8a5901760cec05f833b012a0a6427b8a588177280405d825904c6077227bc1df017a298c1f780631cda3372250c35f131e331a19dc04709c2296469b8095002a032c48886111bc2090a137c1811925047619d8824812b011c1378cf514b2047404a830d08f201f403b85611415025608e826f061a158408f809517a50c362f384df097212ec4b1426f894209bc186811d09ee33fc6c885e70dce02fc4fb8bb9136612ec46a8bd3120e09cc1df881f143e1ea227bca5900fe179c14d8dc91c1235146d881db09ee36a400a8443146e26a2250c11d04de1584186847914d90fce14381b0861b09bc52c811d0bce1b9c2c084a1099a02ac6978e8f1b620c3426c80bd10c23b9c2a183fb07e6))))) (q (q (q (ReplayFast.packedGroup 6 0x121c26a846d0a22026c3e08a511821135602385110172025424387fb012a1eaa1c4c04700860e2404d80990baa39ec75986cc8713011c73e803f07de1cd40b68cf9084e118426a83888e6b011c73e80751a3e08845468a211ab117361598ab10842359a288c095008e010c01f8749051a221226ac07507de28a2069c04700ea02540698cfb090e15842df8395073a1354185807507fa173414b88eb03d626741b685108b9b02f403a89570d961f2a26ac047012a16fc243807519f602f405f830b00f622e44ab86cb09aa173455844d58f1e13543a740d3817a0c2c0238043007e01d40698395073a1d0c39a8e7d0e920fbc1fe85111c521dd23b2c76b0ee21db43b2876f027a100a39ac0bd0db60ff43b587350ee21d24564474381a602fc45c8a630e8628940da85cd051a07023a1c075008602fc45c8a631362034c36d8a6300f60e741ca80bd0616011c03a8a2507de1d0c3bac3e70eae21fa3a1c7b50f721e7a069c77501a6025402380bf07263a5c4f6874281a701d405e80bf0eea38a41c98e970816011c021803f012a01ec45c8a6307de0b9c2c680d30f561fd45c58c548eeb011c4e789e11cfa1dd24f0c095008e273c2368075073e1dd453180bd008e01d451283ef036a0f9c3ab8221029631523bac09508da01d41ef83fd0eea30424e7c075017e22e403d80bd008e02541f783e70eae1eac62a42218442347a4d8c2b315621ab4210820c931b0254243487f97ea19343244877894220ea436c0751bf51e9655887c68f43284c66644cb931a0372229c4cb08a51e6e3d0879b117a1e923fac86d10fa21dc091887e8f67320464b8af68e7f167457a85a48ceb1584243457987660baa288c73f012d0f7e7258a09073d087e20f89b084373bcc2c54097999e1fd203ac21f00ea01fc1c78047012e02541cd821b12f622b46c487b284370254023839b090e0e6410f8075007e010c03f892904e60c2c05e8e6d0daa035467a8b4305ae273c0bd898280eb0f7c034803f043e025c2bc8e6d140601d408a821b0a2115e61ef80b9043e025c0878b910dd50f7e023821f012a15e44bd88ad07be244449388710736121c3e087ab188d19b64528b8e8af30e6c05e821f008e025473680d512221b543e08b488a230dbc068421f812a011c1cd84870a220e3c6608399043e02fc05c8047008600fc14c84fd012e0d6404a80ab0cea30ec63d807b02fe00640618a8d0482170c2bc813f0cd9144604a80470a22087c05f80b9008e010c01f8069012e0e3c1cd805301aa1cec4caccf518f5223e61d80bf1b2a2652256c5b91c5510de21b84ad1a42346239dce99132a1094444453f8fae14fa045c0530115087e10f8047073602741c78815017a026c04b8555812a155213ec27d0e75087e447821f03c5221624387ab029e2214610807b14a1221624387ab1109223e04a839b008e121c021821f007e1d24356846d14a222160a78c748d9b08fc12084611bc5087e10f86cd0532298c1c78cc112220254023839b012e15523f2c81d18751b36023821f122202541cd838f012e1b3409680bd0f670a742aac81d0aa91b36023821f122202541cd80d5103a2d222aac487187511b623689e08553031c154446d8aaa11b231ece631826328c0c08b7e843f011c04a821f0a230e6c243421f8736011c1ac8095144a0a340ef80631cd6030c27b87ab043d08062028201155e398204bc097017e02e404a8e8f071e0e6473f841f1d3218f4681887104de07f6023878a812f39fc210841f012a011c747804306f21444060897b115a025c04d809d07021b3436d838f07320e6c1b888710f6622dc12c81fc8a2314440ef80bd1cfe107c021803f012a0e3c1cc87490c7a3a6419585ef171e0b4a288c0bd1cfe107c04a80471d1e010c01f838f07320e6c3a48e99065623bc0b585110fc31b6c3f0463d9d560fba131c2990daa2a34131421f95f22df454d821f1945098e031826283fb278431e81fc838b223c0e28885111d1f863d582750ec11d0e3f287ed0fd6048c3f041fd99aa334c58e8d7d173906d60238e7b1b3607f4488842503691d063a08742944b03cc5124bbb834207723cacdc70f2929ae3218726949b23f400c490f97e22d7421a8c308fff2f7c5b4467f9b42090213fc90f10a909f613e827e810700643ff8082845708ac33f42e985d20eda4e4c6430fa1271e69e86c103f5262e498898a8a7f28543e844c78a7e131a407c80f0e0d0d7e1af8c7e84df271c4e4826e938f311c5b18183181520a600b822903611d763ae8726879b210441d83cd108d204e3c482790f311ffe71180d0865301ec194435d88f20d720dcc17b03711fe67518812878b0f14414462d9a1618b2244c7ff077e1fe21edc3db0911270e03f841487ab049c1ea41f5893207d20ffc5b303fd14562218514931f359c4e1498d8b66271a005c297001514e62e185388a671264535435d8bd614ca16ec35d05b9245e02e8dd091ff179447f47ff854e26323fcc2a7131d1d3e3a7827d17111d0e3ff87f907961d0a082ca95020a040c52646dd8dba245a54acaef18e6040454a406b80d61f1a5d8cd1b1be107d60fa8d66809721143b0804b0fa12ebe423827910592eb642182170e0d20a64148892918704b42e58d04906f341418184c505890b6616c8c42852320dc1484823806a208a01cccf90b4e) (q (ReplayFast.packedGroup 6 0x8ec2218dbb108a20fc4168843104a20ec41e833708d60dfc66283691655125e2aa8dde81cb14441c58ddf064a17a41f085a5120e36942ce827305160a2429e89f90ae215b40c78b970ba21284072438b9bbe0c942f483e10af23a1c6fd802d0516241c6d2859d071620440438ed10b82030424b8b548b8b111445f457987c2046473a85a48acb0f841458521921614822aac029017e23422a1c029017e13a2259c59d096615bc2b689b48a7b0f845c84521841a044a288c4d51bbd14164a1891913fa2bea26ac013065d039668a87cb0e16202c429885701ca20c2259c8e90b3907060e087c6894f007c750826889070704380873c88a7110c06e83390a4110de6a086d31c8510ce2d28e47178d0fbe0098b28844b011401a814905ae089400c8b8501e603521f3c14905ae25a21efcc0f15a62a046028bf90d2e3052195cabb0655082610486b7114d0f26602840916b10e264ef88b68703110c32e4319986a10245b642f18b6a28ba173c4d902562902168c0951a6901260098048853b0d6c3584269803e050a131c40b1576129a0fec011002a0122054c0330151070e1c1853c830b2e3c4cc82ea825b30ac61f8c4b15ba3124248843681df209441c883d117a201a060c987056102f625a846b0d0a3434168409d87ee172204dc73d0fc60f243f3409989a2086203ac40b17e9011e1fc8ac301b9010e2b0803e8027004c0218129008e044403480751bf6014a023c04300ea011c0348e2900a5011e00980430252044c0238273025a02641fe8a47115a181445c83e10616070a04cc0130516010c094811300ea02646bc89e313ea0e741ca8e990026010c09481130b9604b414d8075012a22b404e80ee8133004c14580430252044c139804700860a5c2e5812d0b720a642e3829b00ea025445686050616102c5a183950aca3c1c241809d1bc9010e0098a0300260254023809b1cda01d4021848701aa0e542ad86e51222249c52282d50132090c22984ab0a02150c068409d86560b8c1f2409b8026280c03a8e29030a02f40608047013a026c04a87c11876274c40a867319f210941ca898f0fc106160218047017a03044bd80131386061404d80950fc9061604e809b102a19cc1c18a6f0f6102f600980bd135903be4e18de48173374c589408b8fae272203ec5b50b7a167a03bc43b0a0a26ba01fca27129d004e009803f05ce1e14456403f8026011c0458075012a01dc1ca839d007e026c0218d71114a0abc69b8e4f01aa03bc2e288fd07ea21c435c83e70eae06146228c9102fe2e8201fc077073a0e540098095007e010c03e80b901aa1cec0fe887107de340a0fec01303fa09bc16a869880fb01dc1ce8013008e02544bd892710e21e2c1378aa90d3101de0098047011601d404a807d0136010c6b882af1a6e01dc47e8a39060a0bc427b848718f506160ed8737168101f604a8047090e004c045807504c601f46fd829d04d200fc05c80d507020e4c39d8319090e06121c0c04700260254243829d00ea0e7c1c486da84d301dc05c8e6b04d22a343668e7a853b01d41318dfb011601f404a8047090e004c01f80b901aa0a741c9873b132a0c663668a8d1a6d0a760238095147e01d4009839f07120f7c14e4263808e004c13183931d2e01d47148095090e28c467a809500ea1b346d0831884c70254023801300ea0b9c4bd80c1124e21c4131855485cf01d47144269978a3b54623817d176d061673d8c3b18f606140bc8a771795098e243814b102a0e041c18add188e107c6218ceb1b5a2e92009c047002618143c54013812a098c1ce832b017a0e5400983ef0cd9004e04a8263073a0cac49380bd017e010c01f80470116004c24187490d51004e04a8263073a01d471480bd017e010c01f83950a8a011c045874907de16341f3875704d20254195855f012a0b9c009881d18710b9e779858b14e909a6250877f003a30bc62a8c5915c23134219836484c7011c03a809504d20a6401f8043017a03541318393064a102c1f782e70b1a13dc2594319890e1eac40e889f0fe9098e05e82690532011c03a839f07be347c1f7822104c61a4a134c075017a0254023831907260c94205826905361ae41f78d0b0b1a33d4259c4870f5632746478af91db63262134c269007e0254023848702ce1b6a134c31908160c941c98075017a0c2c023809504d20a6c1f78cf5090e1eac39c87a30f4e0f2464e4319808e00fc05e8095065612cc0b38075090e0c6426a83ef0f5620744cb44d5890e0f9c3ab8cf5169912ce14d8d151c6e0fbc2f7803886330c2c14ec095008e01d467a881d1409054618480650af20542134c79b0ef5034e0318151093a09a2045c51109aa0e74069804700ea02540458127025a026c04e87c1053a119c55484b310e21a6214ec095008e022c04d84d50f820e540968127053a0274288839d01a601d40da8de3083e36b461d41b594121b6c3af408b81a60304021806900ea022c06980c100d21354288839d072a011c021803f00ea02543a485d500a613f41f78e6b0b8a06d436d87730ee20c643b245d581a621b406045cd958e05d453d451189aa14441ca812d024e0a7405c809b00f6034c023804300ea02542e68c3b0906359c558451181a60304034804300ea1444045ccfb0115144606980c109aa21b403d83950086223a26ac047012a) (ReplayFast.packedGroup 6 0x90a004c4431d490006009803d001231ac0008c67059e0b346308c630312290a026c4e5048900260008c6700120d6467d8c6115d6182c1648c628013300401e8bbd16de01ec0b98e8f08123182000cc01007a2ef45b7807b02e631b421d80010c320262000c00118ca01345b78c6d087600f45de817300f618a4312867d0c82318c0c98e9f05ea31845f28027092619140ca8a93000e00246af89cd0742064420c837d06820e0c634400181562a4c0268b6f18da10ec01e8bbd02e601ec07b814d028631840008cff18d610bc692815281ef02ac549804d18da00f45de8b6f02e601ec4de86190c3a18a431286a70d1619042178be518c631ac02d850f1e0e27dc0a582f9166d02ae6368b6f087600f45de817300f6007c4d786190c42125430e404d96de31b421d803d177a05cc03d804d152626bc310861d0c021a9c0558c65112e1fda055c03d177a079c5f289bd1a1617bc5ca82f701ee0352026c03d177a079c5f281e5009a319437181db1be10136636804d18d62dbc1738b6f18da10ec01e8bbd02e601ec04ccb9b15d901b621d807b0cd60532026c03d177a079c5f2805b03ca2dbc636843b00f633fc630814d0c3a1a9c05f89db03b61b8c6328d2b099a082c758403d84d231ac60082b518da09a4635803d18c601341668c66809b01b45b7826918d630040158035030226f40268a93080e124c2488be518ca342c03385ef05ee2932026cb6f180201ec03680351b8637ec2108aed0432008c0a38c64807b3004036803d18ca12445b7826918d6060403d89b6807b00f402680ab1802064c63380b1152600b477b87f9018238a41a289b880db2dbc600826918d6060421a807b18c21cc430e86a71a560b2c6328c6304d231ac1678a3d18cd01361348c6b180231b4268814916de26fc62f8141009a2a4c05f87131cde237c1208702809b13440c0843500f6007c4518ba704da101c310861d0a96151c246848f0c0218cc2d7806d013218bc02681ee843302fc77b8d530ff20d244dc414184d231ac6338141059a318a0a0c26918d6300463684d1006a2dbc0c0843500f6118c1628d1f1d4e079410c86310c360502173c61d0d4e10ba134c38b1526300403d8b6f137a061c74782d5002634bc0a582e718c2318c220839104d2188433282c903fa3c2c63384bf09b631b46c08d1f06b22774575439198022dbc0bf8c5e8717061c196c035064b00a402442e79b6634ba15dc53709350ad62688c6c84f70ea42f7426d935e101c30d841713f5019603280d4847700a434084e8831f03743018d8f1a7d04b64a2868681df01444d38e171c19034e2b78df280ff01e4278844706f203ba03cc28b03c60a2c3158dfa807f0a2c01f862b09e201e422280ee80f30a2c01f85a509e2063c0408079047601fc034821b040218ac06981b3017a16040c380410486014c0ee8945073e356c32c8845011e04b44f7827b1056339c381423b851600fc2d284f100fe034c6c5421b8bca11dc23e8b4e807f1584069821b007e116a10dc0d3043600fe1f1803e84370a2c0c780811191063e0698675031d08062d986fe831f0a2c0ee84f11a9e01fc0c780d3036602f42f78581066a2514399812c825304a4088418f99f633fc5a841518b2a163c2778ab281df020415940e98e420c6c43d40e58886087c24240d39d1e0a2c06985cb097e0bc425e81e3012a042c03c80a901a9034e2f3828b01a62ee426f81e3120a0ce413683e305ce2f4a069c0d307c6072c2f38e9d012a0a2c05e80e5084611e42218a3317a616ec074824103fa08c2074c3bf012a33d421181fd06aa3b1c4e2814b1415039606983e30396179c74e828b017a039407485e7051602f474e81cb01a60f8c0728b4f0ac2363a074c5e7169e36e424240e5812a109c239845508ae07f41aa8ec681a7072c2f38095051606cc05e85a5095a38742d1844309de08e408f808d1b52149c22b83591272045467a812702a20cb44a38b7903d231f205ec5e9017a034c07285610a32144c46240e5817a0f842f4859d01a6038608f825481a703941f080d30b4a0a2c07480e10bd216740d587a481cb0f846ef80d30b4a0a2c2f4859d0b821552069c18f01a603840778299017a02542f483e10eb21b3440b83f901c9063e0698e871bbe0f8402280411c1614f42aa40ef817a361c07083931bbe0c2c07740d381c217a41f0828b116a045470e80d303b9038605e85e907c20384145845b010236f408a85a5120a110c46a89e708b2039c74140e1817a12fc2f4829b01c213bc26f8399129d045e0088015031e382a074c5e907c215cc67e40e594a60462070c3e10b4a0a2405e829b1b4a08e42b28ddf097e0a6c68481270aaa044a05ecddf061617a41f08511064a039408c811308b6049c09480e901da03841538e87120e36942ce8a551c8e0c2415a81171a2a1a4455888450fa602f43de4117872e0e4415682af083e2002070c3e11bbe039408980e701da03a4094812701c20464139845b022e144419285e905760e5c1c8821b06a2369421984a114aa080411d87e285770e641f080e50232116c08b85e9161e1f1c2b28ab084771674250856710fa21a440c8d730e41080610085a681cb14442f483e10716039429e84971d3a0a2c45a8081022a168c70e891709de049c07580e71c4615bc18482bd057600f46dc8af3011a))) (q (ReplayFast.packedGroup 6 0x64c58f82b5005601240b880031582133459a82ff04aa0c0c52b81df080e122c2488b211112019c51a430385fe064c58f82b5166a37ec181849309222b44590850f03b61a242f7430383262c7c15a802b00920bfc0d98b3502e22b0426689b685ff064c58f82b5166a00ac0248171012a2b04266891305fe101c4688a5685ff000c12a8b350056122c249849115a22c84033893114690afe5688df11641064e573814b00f60b9c560800316663c4c15f8b19166a138473b82a503260cac59082ef085e1a9435586a30c46341c44d42bf85ce2b040018b33012a244c15382ff14ae00a416788e3164e2b9c0c4807b1dd6344c20482f9057e128217fc2ff026e2c9a17fc2e7099a2cd45608407092612445688e9f16410b9e0018b33019e2b02170cb2f16610afe4698ade856b2c6400182cb16650a7601a804883cf000c2704137859e000c59940cf83022b9a058c01300062ccc1998393102a2c7c1658e531631000e5608ae700063a3c58c80cf164e052c05840039d1e2c640678b27000627dc058c2c9163d000e59a81871c6e0bbc7478b1915ce2b2c0a6861d0d4e188433d866500f605c42208027019e2c9c48984d31afe0b240368ecd082612a458f8b2115a2122c247860b1be212242db8a5703c602c41398003026e0c82067c0cf1d1e2c62067cb35056a01040228ac115ce061c565814d0c42199430c862515f605c40f38913057e295c75a84fd1662006414e8b2d1d12033c58f891d00010afe0f38013056a2b040c38acb15ce05341f786210cca360415f8393066638dc38d42bf86b20ad45608ae7030e2b2c0a686190c4a2bec0b882a71e0e0e7c58f8b930aa6368411b8000856b079c1f7848683cf004c26684db09b22b9c59a8e8f16320ad40f3818705aa0e2c69781fd14ae2b0457d8b1900f6244c0bf8409080e0d64245849309222b4459081f101aa24341d8895e83cf2cd47478b1915ce133456581e7164201b456041e789b613645738b351d1e2c6415a8b1f15960afc21c8ac10026003c228803115ce01ec0b980270e62273430c81e503ce18945688553093e06c411a835d19ea2bea15fc451006201ec266891302e211d423d8ac115f61cc40368619164218942a988a9046e2b4400083f91b390ad659a8ae7099a052c2fc8ac1030e2c840368aca855f00a458a42a58bda2afa13bc12719da20da138c119090509b64758363132109a63f4831b0de108a60938112844b046439e421984821b02069c4c301a5082e2b08524840f161c609418f8b6616ec2e1818e83eb162463c8c730b0a31da0f7c07b11662a2c0eb8c568323081c04a8bea82a7217404a8710828f10ac0af89388223008444e40b981720adc42c87b9106502e6384884d0d1e20ba04bcdc7108100961428228800b0a5c075839b000a0e740098335065617ac25e80d5014200944ed81130e5e156c26f4025873a00141958013066a12f4075828503220452002c39b072a0e7400980b902a607bc04b80051ba60f9415f88a51c9d0016009839d072a0e6c05c815304a215140a38e4f000a17ac2af89450d2238a4012400587360e7404b80b902a6051c08883e50afa004c1ca81ef05c2393c002820b03ea28242518225102d082e21184fb0be107d61cd80b9028e00141178011055e0ff461d411181d60a241ee8e2102223a540e24147812e0e6c1ca839d01d60a5c0a383e50bca15cc50c414782a60e5407582971396109c2028a0900260e741cd80b903de15f478180ca812f004c1ce8395073602e40a981ef01d60a5c0898115040a045c1398289028e095c04b84051396282447b409780263b4408b839b073a3bdc2ef83fd128a12946658096828f1b4c0a381f50bde07120fac97514e616f46a98300828f0a5c4e584c5028e21da0f7c0eb052e36846e981ef022e0d441a9857d126e377421389cb104107be6d0829707560f941d48271060a07144e58613084a359c41b41c5860207d4181415381720e6c1ca801302a607146d080eb0226045c7688351058215f449b88211bb9071600280b902a60fdc1ca839b1b42374c1ce801301d60a5c1d582710cc238a405487550389054e1fb8013017203ac14b81ef02a6044a0f7c0b903de0a24047839d0026251c002839b077e043c1f2889900c2342c0548a650eaa1f4437687d319be1b420f7c0eb052e004c08881538052234205cc39b072a0e740758013050a368c08a80b91b420fdc0a9862d11320f9431c80a882a7004c142841507ee0e541cd80eb022a0e7405c8da11bf6001405381ef02a60f942be8f030322251438d8ce082a703ac2f283dd0ae63a540a941ef8b6a16f417f829f1de6167a002c39b072a0e7407585630ab60014142803f082a045405c83e51b42201444c8d4307ee068417f8d56800b0e6c67d80eb052e0e543b48561073a09440098545000a393c4a383fd004b2b746258c2b087a0db4012822306ca2ff46d08c42800b158c1cd8cfb0ac20e7407d82d507fa004c00289471a1e2512002cadd189630ac5b186990ec6344400241c580260e5440a8cdf187506560e2857b0596200a0c8c0eb022217ac14b839b073a004c040872f1d9213a20c6c0a701a9054e5ba8300828f162c4f14047893a04bc2ba8047041d05062758468820717741268213054903de0818642815709340c640998e9609dc416403d8cd2) (q (ReplayFast.packedGroup 6 0x14c4684111846a3502036ce4f1be20712018c06d161200c47478afc80db00c457e8e7f088e000c0158ab916162cbc58385a50b0a01b452781d703c61fba036c053161600c457e806d1cfe111c001811115fe11340158b2f160e38a41b88b0505ba2c0421082ac822300c457e80719cfe38a420f82c280db00c457e802b00262c2c5818e87165e0ac40018b070b4a107c2c2872d059a0c6c57f89f1112500c60368b0900620b3c581403195722b540368b0900622c2c03d84d103020b2c3988aff0c3a118c03886a703ce2c02036c0311616061c1c58ab9149e075c56a81e315de05fc3b04031958a2c2c56a8031161213441658aff157205340368619160218a431281b9059e2b3c74f8b0280632b54562801315de05e455c814d0c3218940f2814b15fe154c11a823715d200c40888423032207f4117403180a62b5455c814d0c322bfc018845115de05e41648b030c4a22a45678553046e2ba400984250532078c50382650896136c206833482232b5455c814d0c3200c42288aef02f218944548acf0222078c14c411195aa2bbc0bc8ab9029a18643128553046e2ba411a807b05363504088429b95aa2bbc0bc814d0c3218942a9823715d200c422888a9159e014c58582c916063ad413184cd097a136c03683f91b3a2c0214cc01305322c2a0a5cac515aa2bbc0bc8ab9029a186431281e502950a665078df100da2c020a5cad502960a640c8c47b03210a6622b8ad507fa2b5455c8013161607740f18bb31aca0a6424f8b0100da133438d4299885606c42bb882883cb2b140f28e370c8227dc57f41cf9466073a14bc1990d6500ee25e803b0bbd09b610b85d6820711bc0814253808201143c641eb976620340f1417d988e302c4b78c4a82e710ec21a8c5a82930b4419a41298c3e1a740a040538026014c747812905ae05242e585b9053606240b94129930604a44cb8e8f00a504a623380530b72171c4a9812912de2672094ce8700a707ac02982d70252260c0be846702920a6448f818911d6035c4c88e91130208dc3c3412980260a6c2e585b900a6119c094417389be178a094c4df0e35014e029812902e61e140f1412980a6261414b80990f0a04a2029c053053607a6009880e82e7004c14d8cbc820f0104022801880a705cc029806911d607ac48f88b913e607a40cb899d06b209b474989928043110401081430c4219946c0861d0d4e180430c8629174e041c341419180261c6a0b9c2d7132e24fc0b98149053606240c8413380261c0a083c1331a521914129868312460f4c2e981070c2a39c215ec58f0b2a04c215cc3831d5104465838b0506b61022027c04f022103fe1b080ff145a32b215ac2130e390276522809c82a32d2c23d8151169d0ab66ab80bf05ee3bf467680d484cf00ac14e408d811a168a124c01500220122111c0851766022206cc02301b23a2c30781710c3e19e43ac41ff87c60f7404941e7887234aa0bbc5c102ed01ce2f4807281430284171419b873607fa0c9c29914b1060e2cb8a5c82ef140c133403b88ae00ea039c57100e5055601f85e7167504de12a85e70b3a145c462412d86561382082c6670446188c5ab8bff0bf629fa07ec3990655033e0548506818302544a340ad96c621d4615405d820a2a5454c80ff15ed01466018c2103062d6a017cb87028a2c0a003c305005e001c02e84c51a0a049c18082b908ae118c6e788c30312118c22b84e9148600a41cf835909c22ac4056402f80ba00bc26283010572118c6e78425083e24e40288a43073e115c231835903661b6c058ccf5079102be44a824910c902b64a287ab025a32fc5d18bd102ea102203cc1e307e6077a02ec4c50602115c01782bd0572017402887ab09ee304202ec5ed14d901462318457031100be262830108ae13842628dcf060a1c6a003c4c5084a37c46b38d048007000c5938007026e2c62001c0071632000c599805114ae00bc590805d12420b2c58f402f80a2295c014802f1d6a2cc4003800308922b0458c891300f22c7c01b84fd003202c417c83f5151a2cb407e800080f3000c599800705962c62028cac1000e2c6459a843900f22cc41738051164201e459a8ac103ae000c59980071632102416584a1163e0e0c17a881480f300bc03bc40b00260cd2038c2f513a5001e0038445005e0ab40098077164e007e1cc8944800f00bc0038a57003e02fc4978dfa803f2c9c599802b1c520b3458f8037071e0302003c01300ee2c9c0038b2116662b0421a80790bfe2b9a003c02b166a0b845998ac1019e2ccc03b8b27099e2b040eb801f005626bc16684070c32188430e8b1f0836124c247848d0c4a19f4300867b0d4e00dc568841300ce160c00c80c3000e36b420f8e991d360df45968341078e0cf2003c41b082e0d641b88b2d05da0cf419f82ef06fa0f2c1e183a50642101403880ad015e2b2c00383f102a901de0178e29002624ba028c051135e01dc337407995822ccc0b8817710462b2a03bc49103ae129c1e58076805f01e456080031666064c01a8acb02ee00dc58f844d005e10d42668b350336295c00f840703ae2734249849103ca0afa0cdc0790326025476840798326010404a8ac100062ccc0c98035159605dc01b8b1f056a00cc2668913166a035403c8a57080e122c273819a80f33a8c03c810907ee204c586419383ce) (ReplayFast.packedGroup 6 0x4ba095c0530255037602980dc81ab014c06a415380a6179c2b8844a823f110c4b58938817300dc192408388122ada028c0530cc206c2018c49b00a614642f283950062020c06e812f0b1615cc29a88a503561b6c0c4805081070e7477985190a26360c0188395010610940c4801319d20ccc1c481b48107004c1ce8ef319d20ccc28c85131b0600c41ca8db90932020c25281b481070624018c0530a2614642f2800d006216f422e8d8302d2010446e403180a6004c00685e50a32144c0188395080a0e7428d83e701ba162c15e8b830ae215cc041815b0df223bc1998ce9186e09bc05c87648107004c34881ab006a059c0228053002609c427e808280a31b9c3b0403180a608b46778573002a03746c188dc801b047c0a98013141200c429b8051072a10141ce849b0a3236cc27d85e5001a057c0a383e709820ccc674895319c1003608f815300262824018853700a2126c28c8db309f60e542028193073a0e6c2f281591b720f9c0b584c1001a0ccc15986e882b3004c098857303fa231a08fc031061a0146029803102ee282429b845900a2047c11c88fe80a32824018839b02ee36cc0a9815900a21bd42b086bf0436171436541598bca15cc251856100f901460bb815300260e744a28e44806301442b080511b6600c427d817710d61afc1cd89e313ea3c141fe817a80a300c44358051002636cc50480310ac603fe029818703fa08c427f89670b7d00c6002827d031a28240288e8f000a05dc6d9839507360e2c6d080310dbe1cf407f87ca80a305dc6d98537046a151446f8153072a0e6c6d0805102b106366d982270a52110c28e844702ee001413e8db307fa0e546d0817a82ef06345048db304ae33cc4dd828f02ee267a0c6c18d1b6613ec00981a30abe3a1c2b0839d0026001448a829509463bcc1fe81490dd1068e147828d0462166c08b418d831a0aec14a8005051d06361cd8cfb0ac636cc1ca8da1073a004c0c683fd02921b2c42a87cb153e12920c6c0531b6614dc00984a304b60a3c14684ff1292045a0bdcc1d0062305c02880d716b505666018c251842307412784310bfa1af40a0803082a7004c37c8ce30d2105467608152825b014c25540c1818221c2005c00b02b207a4672815102ae061c6de84e1025a0a942f3830b1a2a06340bd419980a6236a0c6c1e900f614ac0d187d70fd221ac50a417b82b2002c0a8818703d236f42f380450082004c03d801902f6094c0738e130f8d05ee02981e9001605646728151030e0634096415183d205640058ce5008a12fc27386c51c6e2aac0c4812708ea11ec1fe86fd033210ac49c834d08ce004c05d817b04e62ebc100815082f71c1c0b18873110e219c18885a882c704e45a9412d854a04b20b0c39d065505660098bac808f056471e400b83ca011c00581e902c20cac69c4161812a1e2c0f4881b1a2a066400583af008e34e4185816102c6055404c8a1482c72ebc50a404782f6025440d800b008e07240b1416182c2011a0e4c095075e179c2d881e9049a084c39688cf0db2193c15a85691ce619dc1df875d07b603b440f8081022505ee0f480951036002c023854509ee025437085e70f5e16c422f864f0f3a09e44d28a8682c7179c2d880951036002c023854503d233d40b186e10f521ebc22f864f0f3a0c6c6bd41638bce16c404a81e9075e058c09e82130e5a1c5c39188cf07da1b6433b864f06860ad43ae8e7282c7179c2d8809503d204f4109872d0e2e233c36c864f056a09e4150870d0caa05ec31f400b9c4e02540f4881b0bda12fc02385450f16002c128816319ea137c69c8ee713ce07240fe81f3064a34bc0f1805303d2139c09384bf1dc217b404a89090726098c1cc893506a619dc06e83b7091216442bf4163812a07f40b1419d972620ea0b1c05303d2011c2a2800b04a217b425f84df09ee3b9c76b8d3909fe20240b184451b5225da0b1c30b008e15147738241041e0e642dd844304c61674282850b1db23232005c78b012a07a440d85ed097e0ad40cc8de903f60674093821502c6002c2dd89b30aee25f426f8443088a077c0ee82851c220e4c1cc8357172619da10ac1e9097e025440d82b5033207ec2f68a1d1b79002e0b1896d047a002a0cec1fb0afa24dc6a1823d11e505862a284f6808f07a410a822500261ccc0b08047073a0cac72641618532058400986e1042a0894399847308f207a425f881b138e062c0ce819913361e742ba82790f4e379c3258695073a39a43d441618532085411280130e6611cc23c81e9097e206c132821302c2271c38b818b033a0664123899b0e3a15d413c87251bce191c32889a1075e0e641ca853082c3004c1098733044a08540f484bf08f211cc2f584a30aea0a640b080471b2608841cd80530e3e1c8c15b87250bd607a425f872115b20f1c19b8cd104c63932110c38d0441011e029847908e617ac25f84a30a6e011c68a42998026099439682130f5d09960098225042a07a440d8733097e11e4239811f1336267c0ce89c6844b1eb410a898d04c9085611287ad042a0996109872a842b08943d68095042a2252112c0130e6612dc0f441e580261cca0ebc0530bce0b1c26f415180a611d42f3823902a107163568701044906e602984990b1506463e587d1079e0f0439e897f0f9d060602983830c99053675c82d28297)))) (q (q (ReplayFast.packedGroup 6 0x7dc144809f00fa3afc1168a27031101f600980470096241c2d28da503ee02f4348817101f6251419a81b6808f012c03e8211008e063c08b404780fa012c14580450b42387c0234117838601f40258013017a169404f8273022e34541998ce9094a14fa08bc04b00fa089404f85a51b1a35342908425084210a40d28117071e12041ab818919e6059a08bc11706a90696009804b00fa08942d2809f1b1a08442908421034a04240e182031b4a241c4fc89a30476254425081d8847700b400c88f501a1089603e8c4e8423044c09382d283b30844413894c838701f40258da51c61027e2f284b280fb08ec704823b013e0c1403e8225002602f467481c281df002c61f8c1b1856312454481d901dd070e66f8c1b16c628343e3409f87ba196468a809e80fb012c022822507c60f746d182d3008228e400c80a70c7200fc03f804b017a01f4100844901a638c424d839f14de0d344dc842b02b6070a11dc2250096004c6c581ed83da2f4a112c23b0b26166405e832b1a2a089471b423b8b320a241458273077e004c05e8d391bfa33a411ac00b012d07ee558853e83ef08e459e81ca836f2d8c5fe8add109e097c227418f8bce012c0c78b3d067222820c7c5e71546336c26f411b8d5a1f1a025c11b0096179c2f2848680970b8c0258247036e1674009823b031e2ac20dbc11b048e012c08783e30fe20c9c67d89a90651046e123811b0bca06dc13a85e70f5506de02581f705c60a24123811b0b6617942f3807b002602f42c080fb1296242c21481fb0d7e0a140f880a70db60c540db41fb83f6090467a41fb84e607ec0f8824e83f71b6c0fd423383e206620fdc31f150d07de08d82470bca179c3d587fa836f0ccc16c411b83ee06dc08d824700960a241718013017a063c10789d7044a38dc26f8315157907de08d8ab1048d06de08d824700960a2417186db036e26ec55841b7848e01ec11986db0236012c14482e303ee07ec2dd8537108a1b340db822583e2096c2ce41fb85c6012c14482470466046c36d824103ef08f40d580dd1562005c712411b8466091c0258289021e042408d81fb044a3b3c0fb86d483f7091c025810f05c6137c2ce8da517aa09d401887aa82371b6c483859d09be159c5ea81fb0f121e5c08d8778846708cc2de8247009609cc00980bd120e0efc08682350db60ba418589451a1e0cea174c6db00f61e52119c04b09be0ba42c9856f04661b6c3c54233848e012c14482e304661484558423385c6012c1448247002602f4084890b04663454674833109490ba605e80130096091c03d84df0b3a03741df810d05d21184112816c85d309cc36d89450f290386070812c848f0b8c3e341c18ec22944123800d0f850276014814a809701f404e81c1148a34242d283bf04020b8c00980bd179a0b1c0d784250842056409786f90d5a012a0e0c09d00fa0b8c009895b13b102761718013013a1f1c47386e6813b0b8c04e81c085cf002c4ff42e385161694009810b03c50b665b18add05b2312a0decb8d13d619220dbc1b70ffe15240de8d8485c3004c37b42c180162d944818b6c8573110c0c6842a85630dcc15c42a5800e021213bc1a3017e00a4406800705820caa126c171065a1b6a0c0c383102a0be40c0422183c61cf20e4c1770909019617b80d480c30184032419d928a05f208bc013022d02b62108429049a2312003c007015a004c1cc8393081a07241ce80bd1c5214940ce41c983920ac417d832f097e0a92102c3b705ee0ba2056c399017a0e742928007081603b4102800b00ea20ea003c00707260e741cc80bd1c5202b41eb80ed1cae16cc2d88941077219fc292800b019a274441340ad873238a4003839d017a08841cc8e2904ee0e4c1ce80bd00260e045138487069e05c400586cb10fa1c8418e80ac854b372c4b8835084ef17b47038007073a0e640098e2904ee0b84037804105a6061c69c8d0f0c222404152824305ae2ac43eb80cc85c338a42f684e31906002c67a80cc8537002c61d4277873238a4003839d017a0886292850b1265001e1c9800704ee049c17c822084ef0354003840d072602f407580ed006e0a6a003c393073a00dc74c8815084a09dc06a82fd000d0b760118616829b169c0a6410b8052042c0bd42d792f2077a169c045008206620cbcae31862065c5b442c185f200dc0cc422184420b02037c06f09c5040e09c810285a3099400c4235844a08d20a1c43b1bb2050a046ce1d08ca0232166c1350e79063e1638e4680a7014c0c7406580a60192163c0530cc10b0e0298542857f014c229423b80a608ea04ec05301390af602984ca8577014c52442b780a62b7a15ac05307450ace029858a8563014c56c42ad80a629020c1c05303050a9602985da8543014c469429b80a60e9a14cc05313b90a160298aa084f3014c3ee427180a62952132c0531519096e0298a5e849f014c375424d80a614ca11cc0531291074602981d08337014c0cd423580a625ca119c0531381089e02988e0844b014c34d422180a6184a10dc0530c19085602986028427014c2fa420f80a617220f9c0530465079602989e88393014c2c641b580a6155a0d5c05309fd068e02984fc8327014c27a418d80a613ba0bdc05309d105de029844a82d7014c326416980a60fe20b3c05307e9057e029837482b3014c11c412f80a6) (q (ReplayFast.packedGroup 6 0x74203862106322bc431380db0836122c2488bd90b0a22346148bb1173e018471c825904f6012c02681630e0503960058e8f030e05c4266840916d6007436b8b1106322d845a3863b172a2ec45008b5681a73a3c0c38171099a06cc03d80c700462ac41938329176200743f88d1906da197c43a86a314b62d845b5828309220bbc1b389f703de2d7c13182c90115031e0d98095013902ee747800b012a025c058c1b30f06239c379409795a62d6460289f3003a3052045c1710016022c029cc2b16c62b7443a835906da014c625408b801631245b1847b08ea05c42668cff19f62a2456e8359080e26bc20d848b0922124c30c842b187e2f7433e85ef07420d1c5928c42808f2d8c06b8adc803b011c00e805306ee025404e805d80160712023c047003a014c1bb809503c62ecc03f880c803b011c0298373012a1584221801d03462034014810900a2057c46c89b90031007602e81b3008e05c402983591d0e002c1e4804700a60ddc02e81b306b23a1c0ef817112d60dcc23a800b173e0254221808b076a025c26d84d90572127406e80fd1c4e0ddc108819b0be6007411f409780a63a1c023800b036605c41ac80951732025c1cc8946812f0e3c01d408b808e014c1bb805d03660d642b08e8703be05c44b5837308ea002c5cf844300c2367424f851509f6145c71b8e2712ee06c472886d307a220aa02ec4430ac20254029804700ba25ac04b823f004e022a04bc4430ac2014c023847506ee3a1c04b8af30a2e086c25c819a812f110c2b0809500a6011c02e808b86ee084414a405d8052068c3408e4902be014400c80bb0a45011e2b0844313ce148c221856112d619c446a84550976014c1bb818302a60fec67a8005012a07f400780f9008e05ec014805d0441014e2b080e5012e022c22180530bda158415f84d9081d025e0458e2713ee17b474380950ac2110c20584e300de34e425c8da700b613ec002859b03d609ac0a787de8117082c0458096813f068c406409788ea158422185e704360afc27c8f131d8d022e221805281030abc3fc8b9505ad01f637687d10f7a04ec36786c680b711fc292404b97f630b45da8637184d011e0d981d3037600fe02d8e48804f004c00ec5910b2e13ec51d808b012e0a1c11880170b3612bc35f804b003a131c51c809f0016034c0de8af3023e1b6c53887a2803b025c14384fb147608c4008817b0116011c04b828709f608c400b85910b2e02c4040823d0946012c0b884fb050e08c400b80c30366166c2cb8581007e01e4266848b161e002c1ac801d00fa009a058ce6703bd028e0ca81c0813f08f41724097800a0a3412b80470f49022e0098961050e1f1c023896104ae2ac2025c4fb009608c400889d4809713ec0458011050e111c002804b08223812045c28709f608bc00684fb088e012e1bc8526808f001402382870111011e27d80051d7900fe0c484431115005611e846102da00540f9400580a200140238013017a00fc1f1804b189e022c2c8856f0232242c37381c10dda04843e8408b807e0f8c627808b007e011c1bc838f07c6147c09b804b000a004c05e8097114a23bc1998c3a812f0014107803f01160f8c023851f026e004c05e8335007e0f8c023851f011604dc025851b00a2001400980bd012e2514252409788da2304623408b8116011c01f851b00a2179c243408b808e00fc28d851f00a20722025c00507f900fe01f8005008e027c06a804b01ce025c04089d715620ff42cd80ed1bf21f2c47281bc8097001408d80470b36027c1fb800500962ac429081b91b1d012e023859b013e014400980050b6616ec2e1804b09be1be406a80e701da37e405e80fb03222b845b38c4d02e6022a04fc127148a166c08940978d5a00143e3408b818e0b72040c5970b22037203ec143081204fc58b402796d606fc5ae402380461e045ae4023804e008c56b405180fa0014009805100ae0114043405180fa093c028807f91f60b4a03ec21100a300fc023859b148a0b4a025c12b055900fe014801302960016005828b03c60a2c0ee8081000a011c025803f07c6363a01fc28b177610a400280471b1e0a2c08a80e711f6066470e803f000a01fc0d98359006a1b6c6dd82d30161012e1458da30102011c02583e30a3e145c70f8af311f6045400c83f714d20594741404b85160204025817100fa232c02881151ba607fc03f81b3002602f40aa8335128a2eaa03ec03f008206640f88188809700fc03f890f00260a2c6d18081017a012c552807d002a028c15082f1127501f607d8199003208cc05380c30db60cec1988add028a2d8a025c047000a087c01f807f121e0a2c6d188cb00a2045415d8dd30db607fc0af8019033e030c67a8b5915a6198c7454005808e144c01f85e500261464462828b1aaa001428d80bd128a20ec41f8841105a04f420183951079011e0058047051600fc551807f002602f42c080fb0b4a080424d804b03c219644a2833501dd012e75a819c808f01f404582730026011c0258691077e02f44a280968117004c3e386e711ce1ab2025c04b03da012c0e685e700fa0f8c1df8047002602f4144810f00162c6c1cf82d5041e392c558808a80fb16946d2828900fa027c35f8240813f36940258013008e241c2d281f70d2202f42c080fb128a0cd416c407d808e012c48385a51b4a) (ReplayFast.packedGroup 6 0x30ac3dd86210cca0044024cd19189500465b18c2b19c200dc23181890092004406b82b1188502a611b8c2b0f76186431286350aa6032461b860b1885029621d8c84813b1ecc64b835e81331094210808a812f05dc045405d83c60172047c8430412201a038ce29003f007c74784e080d314b4081401f8026007a016c01300d200b415b40699c520dc41ac8aad005a275467f80fb000a01c4270825512aa01a41cc800b0e8a0c5c04c40718026370c2168e2906e22ab401689d519fe068c0388171013a001407d835907360e64020807f128a0cd400c8e2303b6023c0be80d10e8a1c6c719843680e300146e1842d1c520dc41ac8aad19fe01c441183250db60e6401980fb066a251404b8745011d02665708c5918aa2d9c626843114f9025e1838b80811f2e845918a7d19ad022e2428021090102060058099183d008e12880230dbe0ca419387f1020a0aaa001c27902d900062e68001000605fc4764003956a2cfc5a2824b167100060bc817516ba05d404080031752000427982370a1902060ba8179156e05d40bc824b16ad01be16d8ecc80b701bc743805a80df1424034805b00a638a4379837100de35f40058b5880df002c606406980b6014c0348aad017e00cc6fd83591b8610b4015837103460e64406801906560424002824f01860bdc10280d916f62ddc1608b7e80d302fc67f802b165e27942d281f50faa07ac03f824d0f31016e0058c1480ab05c413386da8013002401088d480a7002c5694051830a00e2026cc5d0a92316a025c02109c100f604a85eb007a0084025403380663a8a01ec03d154d012e1ce8b1a807b00f40b0403f8612169c052403d84ee1364508847914c217ac2ad802f0612049c161402f81ba15d4138402582d22492010c0210082011401e801d08f6068c747802f09c617b4012402f812a12f425f80ce804b00fc01e8bb9008a010404a81a30032030c0c38611048606cc4d9801d08f611fc23a87a11c2203ec01282d3011e00bc1cf804b079a013459182dd1741013604083e506960a7a025c0e9009624f44c489c480971c0c18d882a805f0254708847b08ea26cc01287a109c6173c5dc80c3030e1844121847f02e20e3c1ed8e99005e01fc13981db0d8a022c04a84cd0e8a012c0a8882b0199012e50f831b0e0500be07d8069077e0b5c08780810316258c4228947005e02cc41a403f807a18440c38243007a00740c3847f012a119c025803f04e6014403d806f009a17b437d88bb0dde0b8438683ff143d014600e846708fe061c01e804b007e3a3c13980d308fe0254233804d1176025a026c04d1c360c4418d87f31c4e1ff2026c31106361f6471387da807f02540f6804d00a21ab44f286e70e0600fc18d80071055014642286ed0fae1f542a882071805013604a807b00de32f42f68e3705e5012e01e801d08fe119c02581ed108a0134028807b0fae1f4402a87c280a3302c5b18c49183607543eb404d8bda001c037827d1835012e01e847f02e23a3c02585ed00de014a025c27308fe034c29f403d812a013404e8041008a0134185801d030e11ec04a846700b6014449c823f01a602a4362803d00c2012c16840a9847e062c16381a7035238dc054828f12521f343e287c90faa038c39e40a9800a0a340f64051830e136c26c804d008a010402d80a908fe24d4214819302d2014455882c7131502a623d847f08ea119c06e897d04860ce4147886b0d5a24a442287d7059a14bc515405b809a136426d830b030e11ec23f84751c960e4c02d8193070a10ac10d80dd12fa127443581fa80b7061c725838f1d1e007423f805100f61bcc365882680a30134747801d08fe05c43eb800b138a0f22019c033049d013602680a903bd01360228051009a0e3c02d8041003a3a3c26c84db061611ec23a80950346006405a8193070a10ac06e849d03ba02b4139800b0eb501360c38e4b09b2136c23d8213052e013205ac9b9056d02a623a847b09b6136402880a9008a01041638019030e392c02d81e3016a10ac37e81a1093a013406e8387070a0344093814d065502d626c84db032605a40f280d113720ce413040a98bf206d46ce405180b611fc028839e80b7011404a8007056e0082028c041008a136426d8e8f003a061c23d847f08ea0e6405d842b01521bf4121823f0b76016c6ce81a10d7e0a141bd83bd011e0efc010818b0616025426680690a1e014442285dd0166054441a80b50e2102ce20080b30d1a1c5438787050c8e15aa05dc041008a10a40c9816903a202b4163801901a2049c12984e7036102b60ef81dd03461dda054c4db061611ec23f8475085602b40ee82730107002c4b2405b812a24e437e81df03ba071c0d1804b1445013604a847508f6136c0b4842b0456084c0658017024a068429c804b85ee02a2010ce8f02e21334005804b004201345428c3316ba101c00e849109262fd43658c2904f62f62026c00b06da013400e8b6c809b002c02d836d1d1e008c0698171099a11044d5861d0d4e2bc4026801d17c5016e00e8eca809b0d640058171099a189c0f3858100b631044e885ee8043012c00580d31d1e05c4266846715ae2b9455b8a4b080e0074010849117ea1b2c566827b15b5012e747800b004602ec06981710096020c56b404b80163a3c0c3847f02e20254266846701ca2a146198b5d135e))) (q (ReplayFast.packedGroup 6 0x2a5c5f4800d00dd011e01584cd008e2fb45bf8a9d001a013a023c54f09160bac53c403380ea04641df82e6805f00ac03a8095007a01ac0518325021602e416184bd006603ac0648099005e2ebc4304023812a008c0148ed1010e015c0cc40238de61d9c0058075012a00f4134809c80030004011804719ea0292000c001154d008e01180010311011e011800116e1008e063800109c206cc5588e6f004633cc1ea86df0481008e00081b30d5a275c0e580a500ea035412e829304b603b40f780970ea5000604a80211d1e003c05580010132019c4b384591b52011c216807b03662ac419483270fe2008c0d740678156000404c80950042003c0d9807500d6019c55840ab804206cc06140a5812a02c2051c029097a02540258c88807b01d403584bd154e028c010803d005202e435d40a380022a9a035c0c100d5022604a80750111025e03a809502920cac5538229012e0c241c78211198233d204bc075012a0524195802b154e0bd41c781131ada08446e280c90bde10a41ab837b0146116c46b4075873a025c015809500ea00844f381fd07260e6400e805306a6326c41d407580ea138204bc02b00ea17b404b802109ba3c4c14d409780ea17b41ce8cf51906138a03ac39900e2002c41d8075081601c41cc83931076002c04b8ea90379025e2f68323081601c41cc83931076002c04a81fd012e25c40b581bc813b1fb405587e8812304e404880b70545025e0108dbc8117101477a82c48113201c3838313108101f621f808a80d70cac05440679c6e06b2021c1bd107500fe080892c80730274029401d802600e400e8399008500e601c801d066900e600e80ca805f38740ac4015896a176426b400d88820292004c331005d000e00b80090006179c00084e31366008404b84451e26002c27b80cc80070074004800301b6025401084d901a200142f381fd001a16941008a330816098c6dd8e3703e6035a006c2730bce0014185800d0e7e0efc2058234801b008406d80951d1e07f4007809909b21c6403c800d01a638dc67a826300160f7a004c0050042025410e4003812a00140018089000611640048e8f01b6008426c80d1007200fc00a81cf1466399200ac257002900fe01084d90bce025450e823d07f603fa01cc0030042002c06d845900123a3c04c800509b20c2c2f3809500d62a3c5428a9114fe218c27685f71516102c131803f00722ac468a807c807f00142cf8067150500e611c820d00ca00e2001c02108b2002474784d90e32037c0f18003002b005435f823909420dec41d400381b6008406f81e304e6077c22c80090e323a3c26c80050616000c19180e1047200e42f7827b07b20e7c2a08cf5017d00e601c803f0a821012070c0050bce16742b888f90469000e22c80090656098c0398da50482000a06fc45900121c64010800509b2179c04a8ea31c2205b46f081ab1a3e037c76f8a370b4a19b413140df9a12345410c82631b49036e26c80e081a3109c2148423044e279a067c15b1c6d019e0a7857304f901262228048808f0ae42ae804680bf017c03383088193049c707408f8026032203ec00b00fa2112017cce90151005e067841d01c6004c2338187008a00bc00b82c703be2ac40fc80da805f061c00980e51c6e1c6c0c380131d1e038c067839d0132039471b83931e0e0344233802f0616102c3a5805d026a09cc233808e805f039471b80df03c609643a580cd04e608fc09a802f100d039619780e481bf01b406f40e580160362071c0cf002600a40d182a481bf2ac406dc7eb0f7e182437840d9861e004205dc0bb199d01ae035874a81af13641858021012a0fec11c885f048a003c0f58e49029e1ab429f40d39c82090a068c007019f004c19a80cb928a02a2011c36d004503260038088802b16cc00a40c380261d62019c013006502ee009831b0e0d01ae035870680e30e64714402b80e2002c0088e8f005501c61858070805b002c0158071002100ae009802d1d0e02ec005802b1c522ab402d837107320cd473782551a66030c70588b10e9617cc3db8c59189a2b840f78d7c818700d40208a1681670464059409f8026027a056c021039500ee06f8844805f02bc381831d0411009619a8010801b009449285e70b7d000600985eb00423a3c0fe8561073a0e542ad839b005e00ec26c80e1025a0a6400084a108e617ac23c897d00420ad44408db308e22e22000c47308f215d40108e8f077e0004005800d015a11c413f4001877e17ac26c829908e611e44be8021056a3a3c6d981e304e6000405fc9c5171100066978e8f000211c43c987870f120dfc3c8403b815200be010847300260e542ad800f08f217ac18580bf097a00bc01d40bf80260e744a340bb873638a205ac4f90e5102ce36e874a815b2fd428086ca803f0c2c00f40a980160042045c1290ec5011e221808a8023004474780111d0e312c5b1843f15ba302c0158c47115e152430f869d0282345c621401195ba30ac02382a704de004456e404988ae022a023c0491886011c62582a91855011e6158561003a121c0b880468093012400e8373008501266158c4b16c601240b88699065a22dc4f9404996c630ac605860b186e1eec024861908b218945db80a90aa604445fe404996c630ac3dd86210cca0024024401180222d8c6158c3b1d36035c621401196c6) (q (ReplayFast.packedGroup 5 0x14dc2a0815702ba00ac6d28447088605c404580110b0200b442281e9001a30e4313846b032d00b6005891a8057369429b853b1be9006e0ef805f00f1005e00f8000802716745c184a080030004054401180f6006c017801700f606cc41d8ab1064e00c43f8802b06d607bc008802d009201b40094031805e149400b8327107600c42cd81ef06d2256419440178366023c00b4031802e1ab40d9808e805f0e7400b402b864e0db4194401780f6005a000c0010081004e000801280530004057402380023c2a00fc00109a9007600088428037000400d40198016005e00080188023000403b400d8002003400b863c801b00446198b6b08822b944d586210cca0032008cae51d1e2dac0088c131d0e3174026807d18a20dc471440119d1e0152006cc3315ca346462e801d18b621e41b182cf0596314400881811879000601e800109ee007c006874b007a01d400080530016008c44887a9005201a4441402381ee02ea00fc02300a6007c01e807500020e3c41d836906da002c01586431122010c3d44023807a000427b401f803e002c602401f80b638a400f80a8804309c449582ea801300e441d4005807a00c401182b300120014010802f013e02ca018c6c90043008c10a856f0ae614642ac812f0566007400485e5006200fc0108036807f078c0ee803f019e281a011c5190a26196c6d38e87003a0e744788023053500262898519008e369c32d839d0011011e2c78214808b33e4028404388de1542020c025063a210a01fc3ad053900de178808c8027004c06c4033802607aa017c013061d00ae0098a6a8053004c393402580261c1a011c013066100260098008801f004c01481a3010a0034003800e80430084022807f0026088c02e4021806e0c9402e401b87320066009800f928a0092000c021000201140068095001e002c015874b187221bc15b803e801f02540108e6f009601d40a481d700d609540008045008200341f480f10142006403284b08003011402080211e260004056801b009601d403582f5007a0034005874b14ce0474601839f001e0dbc148401b801a01d41f5802b00160e0c1c78042801f095460783bb0789000603a806b00423c4c000800d1982072c27082f9001e041c00d80d500b2018c0ef401b852a035407a80f30e820fa4040400f84ca347a006c07500d6003402080451c4603540538088801b003401e84f6801b01d403584bd012a00bc0198273001a32241858082801b008c0178095006601d4007800b0036003408983bf13fd003614581b3001600ac07d84cd01da0434607875306b200342f78c13180a1b5c604400d805613340238c8516e6) (ReplayFast.packedGroup 4 0xc8d4b0032001c00e8003000200942358005042e0e4c00481230e9a0a0413688ab0ca616ac34f80c507322122004c02510961d44140860680030014012801d042e0064000885102460e4c42d400580320004423801d0bc2009410b800300121ad432a86570d861a8423586850b5a00142a28ee30a9900261408025003a085c0018019000211ac003827d05be38bc3a380150d5e1b0c1c987510efa0e646db400590760e6400c4003863a0092000c0010816000c00280bd006500160018399017a257470a801101360202001c003000a08fc12180271b4900162f48001003e01c41c9839d0732001400482f700c2035401083b3057a01ca004c00b1076004c2c880b50379001600f82730616241c26482fb001605ac0048029026600ec2f080908007000c00b80050bd216742b7857300e2008c231815b120e000400f80bd051a07a4007801a800b00d42f4800d0b2204c40b780050b2200042f4802a802f003400b85910bd2286c0988005000200ae00f84c9031a3ba406e40178bd216742b78073001a011400b40238bd21124466400d801a09040138241073201cc04985e90b3a15b42b7839d004600ac0a38e29089100ae1cc826710ed00366d285370a820034743839904923aa427b8008801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23516 : (runProg 6 (evenMask 217) (s23516,get4 s23516 0) p23516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h76 h82 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,Z6578,Z1181,Z1181⟩,⟨(R Z2475 u44 44),(R Z7500 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3378⟩,⟨⟨Z290,(R (R Z5801 u38 38) u102 102),Z290,Z290⟩,⟨(R u32 Z1516 32),(R (R Z6947 u88 88) u92 92),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2694 u100 100),(R Z7648 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3716⟩,⟨⟨Z689,(R Z6144 u74 74),Z689,Z689⟩,⟨Z2024,(R Z7120 u74 74),Z2024,Z2024⟩,(R u113 Z2955 113),Z4810⟩,⟨⟨Z983,(R Z6350 u88 88),Z983,Z983⟩,⟨(R Z2214 u44 44),(R Z7238 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3177,Z5216⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6644,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u113 Z2526 113),(R Z7519 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R u79 Z341 79),Z5843,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6990 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2750 u118 118),(R Z7684 u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3774⟩,⟨⟨(R u15 Z732 15),(R (R Z6180 u82 82) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2054 u38 38),(R Z7151 u74 74),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3012,(R (R Z4869 u38 38) u102 102)⟩,⟨⟨Z1058,(R Z6402 u92 92),Z1058,Z1058⟩,⟨Z2295,(R Z7274 u82 82),Z2295,Z2295⟩,Z3226,(R (R Z5277 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z6704 u118 118),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u49 Z2551 49),(R Z7545 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3582⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z6054 u92 92),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z7052 u74 74) u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u127 Z2846 127),Z7753,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3858⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z6226 u82 82) u118 118),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R Z2109 u33 33),(R Z7181 u82 82),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3063 127),Z5083⟩,⟨⟨Z1084,Z6448,Z1084,Z1084⟩,⟨Z2349,(R Z7334 u92 92),Z2349,Z2349⟩,(R u127 Z3256 127),Z5324⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5617 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1483,(R Z6907 u82 82),Z1483,Z1483⟩,⟨(R u113 Z2635 113),Z7596,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨Z618,Z6100,Z618,Z618⟩,⟨Z1911,(R (R Z7091 u74 74) u88 88),Z1911,Z1911⟩,(R (R Z2908 u88 88) u118 118),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z960,Z6290,Z960,Z960⟩,⟨Z2144,(R (R Z7207 u82 82) u88 88),Z2144,Z2144⟩,(R u108 Z3111 108),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z6530,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2390,(R (R Z7409 u88 88) u118 118),Z2390,Z2390⟩,(R u63 (R u32 Z3273 32) 63),(R (R Z5382 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5423 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1191 32),Z6592,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2479 u44 44),(R (R Z7504 u88 88) u92 92),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3399⟩,⟨⟨(R Z297 u102 102),(R (R Z5807 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1536,(R Z6952 u88 88),Z1536,Z1536⟩,⟨(R Z2699 u100 100),(R Z7653 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3735⟩,⟨⟨Z705,(R Z6156 u74 74),Z705,Z705⟩,⟨Z2029,(R Z7125 u74 74),Z2029,Z2029⟩,Z2965,(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z6364 u88 88),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R Z2241 u75 75),(R Z7245 u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3196,(R (R Z5223 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5515 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1280,Z6662,Z1280,Z1280⟩,⟨(R u113 Z2534 113),(R Z7523 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨Z349,Z5915,Z349,Z349⟩,⟨(R u36 Z1727 36),(R Z7007 u118 118),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2776 u38 38),Z7691,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3816⟩,⟨⟨(R u79 Z749 79),(R Z6194 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2076,(R Z7159 u74 74),Z2076,Z2076⟩,(R Z3016 u90 90),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R Z1070 u81 81),Z6416,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2326,(R Z7282 u82 82),Z2326,Z2326⟩,(R u63 Z3233 63),(R (R Z5281 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z5559 u26 26) u90 90),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u32 Z1401 32),(R Z6712 u118 118),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7550 u88 88) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3591⟩,⟨⟨(R u1 Z426 1),Z6068,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1819 36),(R Z7062 u74 74),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2852 127),Z7765,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3864⟩,⟨⟨Z917,(R Z6238 u88 88),Z917,Z917⟩,⟨Z2116,(R (R Z7190 u82 82) u92 92),Z2116,Z2116⟩,Z3086,(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z1088,(R Z6462 u92 92),Z1088,Z1088⟩,⟨Z2355,Z7356,Z2355,Z2355⟩,(R u127 Z3260 127),(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5673 u38 38) u102 102),Z247,Z247⟩,⟨Z1493,(R Z6914 u82 82),Z1493,Z1493⟩,⟨(R u36 Z2657 36),Z7622,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3652⟩,⟨⟨(R u79 Z646 79),(R Z6110 u74 74),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7096 u74 74),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2912,Z4782⟩,⟨⟨(R Z965 u81 81),(R Z6302 u92 92),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2154,(R (R Z7212 u82 82) u88 88),Z2154,Z2154⟩,(R u63 Z3128 63),Z5200⟩,⟨⟨Z1141,Z6544,Z1141,Z1141⟩,⟨(R Z2398 u102 102),(R Z7424 u92 92),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3293 127),(R (R Z5386 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5428 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1197 32),Z6600,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u49 Z2509 49),(R (R Z7509 u88 88) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨(R u15 Z308 15),(R (R Z5812 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6958 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2706 49),(R Z7669 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z6164 u74 74) u118 118),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u36 Z2037 36),(R Z7131 u74 74),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R Z2990 u26 26),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨Z1038,(R Z6378 u88 88),Z1038,Z1038⟩,⟨(R u108 Z2274 108),(R Z7251 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3210,(R (R Z5229 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5525 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6672,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2543 49),(R Z7528 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3546⟩,⟨⟨Z369,(R Z6036 u82 82),Z369,Z369⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z7034 u118 118),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2806,(R Z7710 u118 118),Z2806,Z2806⟩,Z3829⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R Z6204 u82 82),(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R Z2080 u102 102),(R Z7169 u74 74),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u63 Z3037 63),Z4886⟩,⟨⟨(R Z1075 u81 81),Z6428,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2340,(R Z7307 u88 88),Z2340,Z2340⟩,(R u127 Z3248 127),Z5288⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5565 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,(R Z6891 u74 74),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R (R Z7555 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z6080,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z7081 u74 74),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2872,Z7783,Z2872,Z2872⟩,Z3875⟩,⟨⟨(R Z939 u17 17),Z6256,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2131 u97 97),(R Z7195 u82 82),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3095 u44 44),(R (R Z5109 u26 26) u90 90)⟩,⟨⟨Z1092,(R (R Z6486 u92 92) u118 118),Z1092,Z1092⟩,⟨Z2364,Z7380,Z2364,Z2364⟩,(R u63 Z3265 63),(R (R Z5336 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5793 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1499,(R Z6934 u92 92),Z1499,Z1499⟩,⟨Z2669,(R Z7634 u92 92),Z2669,Z2669⟩,Z3665⟩,⟨⟨(R u79 Z657 79),(R (R Z6122 u74 74) u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1978,(R (R Z7108 u74 74) u92 92),Z1978,Z1978⟩,(R u49 Z2930 49),(R (R Z4790 u38 38) u102 102)⟩,⟨⟨Z970,Z6316,Z970,Z970⟩,⟨(R u108 Z2164 108),(R (R Z7227 u82 82) u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3153 127),Z5204⟩,⟨⟨Z1167,Z6558,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7451 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3319,Z5393⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5474 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1205,Z6628,Z1205,Z1205⟩,⟨(R u49 Z2515 49),(R Z7513 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨(R u79 Z331 79),(R (R Z5816 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6978 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7675 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3765⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z6172 u82 82),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u36 Z2047 36),(R Z7136 u74 74),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3002,Z4831⟩,⟨⟨Z1051,(R (R Z6394 u88 88) u118 118),Z1051,Z1051⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7256 u82 82),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3219,(R (R Z5234 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,(R Z6696 u118 118),Z1355,Z1355⟩,⟨(R u49 Z2547 49),(R Z7535 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨(R u68 Z380 68),(R Z6046 u88 88),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1808,(R (R Z7042 u74 74) u82 82),Z1808,Z1808⟩,⟨(R u127 Z2834 127),Z7722,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6212 u82 82),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2095,(R Z7175 u82 82),Z2095,Z2095⟩,(R u127 Z3056 127),(R (R Z5064 u38 38) u102 102)⟩,⟨⟨Z1080,Z6440,Z1080,Z1080⟩,⟨Z2344,(R Z7317 u88 88),Z2344,Z2344⟩,(R u127 Z3252 127),Z5307⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5573 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1479,(R Z6902 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2624 113),(R Z7563 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3618⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z6092,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1886,(R (R Z7086 u74 74) u88 88),Z1886,Z1886⟩,⟨Z2891,Z7831,Z2891,Z2891⟩,(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z949,Z6270,Z949,Z949⟩,⟨Z2136,(R (R (R Z7203 u82 82) u88 88) u92 92),Z2136,Z2136⟩,(R u108 Z3100 108),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨Z1096,Z6510,Z1096,Z1096⟩,⟨Z2380,(R Z7401 u88 88),Z2380,Z2380⟩,(R u63 Z3269 63),Z5344⟩⟩,⟨⟨⟨Z281,(R (R Z5797 u38 38) u102 102),Z281,Z281⟩,⟨(R u32 Z1504 32),Z6939,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2684,(R Z7642 u92 92),Z2684,Z2684⟩,Z3686⟩,⟨⟨Z669,(R Z6134 u74 74),Z669,Z669⟩,⟨Z2010,(R (R Z7115 u74 74) u92 92),Z2010,Z2010⟩,(R u113 Z2946 113),Z4796⟩,⟨⟨Z975,Z6338,Z975,Z975⟩,⟨(R u108 Z2176 108),(R (R Z7231 u82 82) u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3164 127),(R (R Z5208 u26 26) u90 90)⟩,⟨⟨(R Z1176 u88 88),Z6568,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7489 u88 88) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325,Z5408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5418 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1184 32),Z6580,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2476 u44 44),(R (R Z7501 u88 88) u92 92),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3380⟩,⟨⟨Z294,(R (R Z5803 u38 38) u102 102),Z294,Z294⟩,⟨(R Z1525 u26 26),(R Z6948 u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2696 u100 100),(R Z7649 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3718⟩,⟨⟨Z690,(R Z6146 u74 74),Z690,Z690⟩,⟨Z2025,(R Z7121 u74 74),Z2025,Z2025⟩,(R u113 Z2956 113),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨Z985,(R (R Z6354 u88 88) u92 92),Z985,Z985⟩,⟨(R u108 Z2217 108),(R Z7239 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3191,Z5218⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5509 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6652,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u113 Z2527 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R u79 Z343 79),Z5844,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6995,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2768,(R (R Z7685 u92 92) u118 118),Z2768,Z2768⟩,Z3794⟩,⟨⟨(R u15 Z735 15),(R Z6182 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2064,(R Z7154 u74 74),Z2064,Z2064⟩,(R Z3013 u90 90),(R (R Z4870 u38 38) u102 102)⟩,⟨⟨Z1063,Z6406,Z1063,Z1063⟩,⟨Z2300,(R Z7275 u82 82),Z2300,Z2300⟩,(R Z3227 u118 118),(R (R Z5278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R (R Z1392 u75 75) u92 92),Z6706,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u113 Z2569 113),(R Z7546 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3585⟩,⟨⟨Z406,Z6058,Z406,Z406⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z7054 u74 74) u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 Z2847 127),Z7755,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3860⟩,⟨⟨(R Z887 u17 17),(R (R Z6228 u82 82) u118 118),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2110,(R Z7185 u82 82),Z2110,Z2110⟩,Z3068,Z5084⟩,⟨⟨Z1085,(R Z6450 u92 92),Z1085,Z1085⟩,⟨Z2351,(R Z7336 u92 92),Z2351,Z2351⟩,(R u127 Z3257 127),(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5621 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,(R Z6908 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2636 113),Z7604,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R u15 Z621 15),(R (R Z6102 u74 74) u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1912,(R (R Z7092 u74 74) u88 88),Z1912,Z1912⟩,(R (R Z2909 u88 88) u118 118),Z4776⟩,⟨⟨Z961,Z6292,Z961,Z961⟩,⟨Z2145,(R (R Z7208 u82 82) u88 88),Z2145,Z2145⟩,(R u108 Z3114 108),Z5195⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z6534,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2393,(R Z7410 u88 88),Z2393,Z2393⟩,(R u63 (R u32 Z3274 32) 63),(R (R Z5383 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5424 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1192,(R Z6594 u118 118),Z1192,Z1192⟩,⟨(R u108 Z2491 108),(R (R Z7505 u88 88) u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3412⟩,⟨⟨(R Z298 u102 102),(R (R Z5808 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1546,(R Z6955 u88 88),Z1546,Z1546⟩,⟨Z2700,(R Z7657 u92 92),Z2700,Z2700⟩,Z3756⟩,⟨⟨Z706,(R Z6158 u74 74),Z706,Z706⟩,⟨Z2030,(R (R Z7126 u74 74) u118 118),Z2030,Z2030⟩,Z2977,(R (R Z4819 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z6366 u88 88),Z1023,Z1023⟩,⟨(R u108 Z2269 108),(R (R Z7246 u82 82) u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3197,(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5517 u26 26) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6664,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7524 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3536⟩,⟨⟨Z353,(R Z6030 u74 74),Z353,Z353⟩,⟨(R (R Z1737 u33 33) u38 38),Z7018,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2777 u38 38),(R Z7695 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3817⟩,⟨⟨(R u79 Z750 79),(R Z6196 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7160 u74 74),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z3017 u90 90),(R (R Z4874 u38 38) u102 102)⟩,⟨⟨(R Z1071 u81 81),Z6422,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2327,(R (R Z7288 u82 82) u118 118),Z2327,Z2327⟩,(R u63 Z3238 63),(R (R Z5282 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5560 u26 26) u90 90),Z194,Z194⟩,⟨Z1403,(R (R Z6887 u74 74) u88 88),Z1403,Z1403⟩,⟨Z2594,(R Z7551 u88 88),Z2594,Z2594⟩,Z3595⟩,⟨⟨(R u65 Z449 65),Z6070,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1821 36),(R Z7067 u74 74),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2855,Z7767,Z2855,Z2855⟩,Z3866⟩,⟨⟨Z922,Z6242,Z922,Z922⟩,⟨Z2122,(R Z7191 u82 82),Z2122,Z2122⟩,Z3089,(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1089,(R Z6468 u92 92),Z1089,Z1089⟩,⟨Z2358,Z7359,Z2358,Z2358⟩,(R u127 Z3261 127),(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨Z261,(R (R Z5679 u38 38) u102 102),Z261,Z261⟩,⟨Z1495,(R (R Z6915 u82 82) u118 118),Z1495,Z1495⟩,⟨(R u36 Z2664 36),Z7631,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3656⟩,⟨⟨(R u79 Z647 79),(R (R Z6114 u74 74) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7101 u74 74),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u49 Z2920 49),Z4784⟩,⟨⟨(R Z966 u81 81),Z6306,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2155,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2155,Z2155⟩,(R u63 Z3140 63),Z5201⟩,⟨⟨Z1142,Z6546,Z1142,Z1142⟩,⟨(R Z2400 u102 102),(R Z7426 u92 92),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3295 127),(R (R Z5387 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5430 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1199 32),Z6604,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u49 Z2510 49),(R (R (R Z7510 u88 88) u92 92) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3420⟩,⟨⟨(R u15 Z309 15),(R (R Z5813 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1550 u96 96),Z6970,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2707 49),(R Z7670 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3761⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z6166 u74 74),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z2038,(R Z7133 u74 74),Z2038,Z2038⟩,Z2992,(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R Z1045 u17 17),(R Z6386 u88 88),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7253 u82 82),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3213,(R (R Z5230 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5526 u26 26) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1287 u81 81),Z6690,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2544 49),(R (R Z7529 u88 88) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3547⟩,⟨⟨(R Z375 u4 4),Z6040,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z7036 u118 118),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u63 Z2814 63),Z7712,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u15 Z760 15),(R Z6206 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2081 u100 100),(R Z7171 u74 74),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3045 127),Z4901⟩,⟨⟨Z1076,Z6434,Z1076,Z1076⟩,⟨Z2341,(R (R Z7308 u88 88) u92 92),Z2341,Z2341⟩,(R u127 Z3249 127),Z5289⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5567 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1452,(R Z6894 u74 74),Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R Z7556 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z6086,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R (R Z7083 u74 74) u88 88) u92 92),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨Z2875,Z7784,Z2875,Z2875⟩,Z3881⟩,⟨⟨(R Z940 u17 17),Z6258,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2133 u97 97),(R Z7199 u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3096 u44 44),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨Z1093,(R Z6490 u92 92),Z1093,Z1093⟩,⟨Z2367,Z7387,Z2367,Z2367⟩,(R u63 Z3266 63),(R (R Z5337 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z5794 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1500,Z6935,Z1500,Z1500⟩,⟨Z2678,(R Z7639 u92 92),Z2678,Z2678⟩,Z3680⟩,⟨⟨(R u79 Z658 79),(R (R Z6124 u74 74) u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2002,(R (R Z7111 u74 74) u92 92),Z2002,Z2002⟩,(R u49 Z2932 49),Z4791⟩,⟨⟨Z971,Z6322,Z971,Z971⟩,⟨(R u108 Z2165 108),(R (R Z7228 u82 82) u92 92),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3154 127),Z5205⟩,⟨⟨Z1168,Z6560,Z1168,Z1168⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7459 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3320,Z5395⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5477 u38 38) u102 102),Z35,Z35⟩,⟨Z1235,Z6632,Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R Z7515 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3489⟩,⟨⟨(R u79 Z334 79),Z5818,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6979 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7677 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3769⟩,⟨⟨(R u15 Z726 15),(R Z6174 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z2048 36),(R Z7138 u74 74),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3003,Z4832⟩,⟨⟨Z1052,(R (R Z6396 u88 88) u118 118),Z1052,Z1052⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7258 u82 82),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3222,(R (R Z5238 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1366 u31 31),Z6698,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2548 49),(R Z7536 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3560⟩,⟨⟨Z383,(R Z6048 u88 88),Z383,Z383⟩,⟨Z1809,(R (R Z7043 u74 74) u82 82),Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R Z7730 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩,⟨⟨(R u15 Z767 15),(R Z6218 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,(R (R Z7176 u82 82) u92 92),Z2096,Z2096⟩,(R u127 Z3057 127),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨Z1081,(R Z6442 u118 118),Z1081,Z1081⟩,⟨Z2345,(R Z7319 u88 88),Z2345,Z2345⟩,(R u127 Z3253 127),Z5310⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5576 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1480,(R (R Z6903 u82 82) u88 88),Z1480,Z1480⟩,⟨(R u113 Z2632 113),(R (R Z7564 u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R Z484 u26 26),(R Z6094 u118 118),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z7087 u74 74) u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2902,Z7839,Z2902,Z2902⟩,Z4768⟩,⟨⟨Z950,Z6278,Z950,Z950⟩,⟨Z2141,(R (R Z7204 u82 82) u88 88),Z2141,Z2141⟩,(R u108 Z3105 108),(R (R Z5161 u38 38) u102 102)⟩,⟨⟨Z1110,Z6522,Z1110,Z1110⟩,⟨Z2381,(R Z7402 u88 88),Z2381,Z2381⟩,(R u63 Z3270 63),Z5348⟩⟩,⟨⟨⟨Z284,(R (R Z5798 u38 38) u102 102),Z284,Z284⟩,⟨Z1510,Z6943,Z1510,Z1510⟩,⟨Z2686,(R Z7643 u92 92),Z2686,Z2686⟩,Z3694⟩,⟨⟨Z671,(R Z6136 u74 74),Z671,Z671⟩,⟨Z2013,(R (R Z7117 u74 74) u92 92),Z2013,Z2013⟩,(R u113 Z2947 113),Z4797⟩,⟨⟨Z977,Z6340,Z977,Z977⟩,⟨(R Z2187 u74 74),(R (R Z7234 u82 82) u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u127 Z3165 127),(R (R Z5213 u38 38) u102 102)⟩,⟨⟨(R Z1177 u88 88),Z6570,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7491 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3327,Z5411⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5419 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1187 32),Z6588,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2477 u44 44),(R (R Z7502 u88 88) u92 92),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3395⟩,⟨⟨(R Z295 u102 102),(R (R Z5804 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1534,(R Z6949 u88 88),Z1534,Z1534⟩,⟨(R Z2697 u100 100),(R (R Z7650 u92 92) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3719⟩,⟨⟨Z691,(R Z6148 u74 74),Z691,Z691⟩,⟨Z2027,(R Z7122 u74 74),Z2027,Z2027⟩,(R u113 Z2958 113),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨Z988,(R Z6358 u88 88),Z988,Z988⟩,⟨(R u108 Z2218 108),(R Z7240 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3194,Z5219⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,Z6658,Z1273,Z1273⟩,⟨(R u113 Z2530 113),(R Z7521 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R u79 Z344 79),Z5847,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6999 u118 118),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2774 u38 38),(R (R Z7687 u92 92) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3810⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z6186 u82 82) u92 92),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2065,(R Z7155 u74 74),Z2065,Z2065⟩,(R Z3014 u90 90),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨Z1065,Z6410,Z1065,Z1065⟩,⟨Z2302,(R (R Z7276 u82 82) u118 118),Z2302,Z2302⟩,(R Z3228 u118 118),(R (R Z5279 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1393 u75 75),Z6708,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u113 Z2570 113),(R Z7548 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3587⟩,⟨⟨(R u1 Z414 1),Z6062,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7057 u74 74),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 Z2849 127),Z7756,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6230 u82 82),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2113,(R Z7187 u82 82),Z2113,Z2113⟩,Z3071,Z5087⟩,⟨⟨Z1086,(R Z6454 u92 92),Z1086,Z1086⟩,⟨Z2352,(R Z7339 u92 92),Z2352,Z2352⟩,(R u127 Z3258 127),(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5622 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1491,(R Z6910 u82 82),Z1491,Z1491⟩,⟨Z2645,Z7611,Z2645,Z2645⟩,Z3639⟩,⟨⟨(R u15 Z634 15),(R Z6106 u74 74),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R (R Z7093 u74 74) u88 88) u118 118),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R Z2910 u88 88),Z4780⟩,⟨⟨Z962,(R Z6294 u88 88),Z962,Z962⟩,⟨Z2146,(R (R Z7209 u82 82) u88 88),Z2146,Z2146⟩,(R Z3119 u92 92),Z5196⟩,⟨⟨Z1129,Z6536,Z1129,Z1129⟩,⟨(R Z2395 u102 102),Z7422,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3291 127),(R (R Z5384 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5425 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1193 32),(R Z6596 u118 118),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2497 108),(R (R Z7506 u88 88) u92 92),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3413⟩,⟨⟨(R Z299 u102 102),(R (R Z5810 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6956 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2701 49),(R Z7659 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3758⟩,⟨⟨Z707,(R Z6160 u74 74),Z707,Z707⟩,⟨(R u36 Z2035 36),(R Z7127 u74 74),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2986,(R (R Z4820 u26 26) u90 90)⟩,⟨⟨Z1025,(R Z6368 u88 88),Z1025,Z1025⟩,⟨(R u108 Z2271 108),(R Z7248 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3200,(R (R Z5227 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6668 u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2541,(R Z7525 u88 88),Z2541,Z2541⟩,Z3538⟩,⟨⟨Z357,(R Z6032 u74 74),Z357,Z357⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z7020 u118 118),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R Z2778 u38 38),Z7696,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3823⟩,⟨⟨(R u79 Z754 79),(R Z6198 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7162 u74 74),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3024 63),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R Z1072 u81 81),Z6424,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2330,(R (R Z7290 u82 82) u118 118),Z2330,Z2330⟩,(R u63 Z3241 63),(R (R Z5283 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5562 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1412 32),(R (R Z6889 u74 74) u92 92),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2597 49),(R Z7553 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3602⟩,⟨⟨(R u65 Z450 65),Z6072,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1824 36),(R (R Z7068 u74 74) u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2859,(R Z7768 u118 118),Z2859,Z2859⟩,Z3868⟩,⟨⟨Z934,(R Z6246 u92 92),Z934,Z934⟩,⟨Z2125,(R Z7192 u82 82),Z2125,Z2125⟩,(R Z3092 u44 44),(R (R Z5107 u26 26) u90 90)⟩,⟨⟨Z1090,(R Z6470 u92 92),Z1090,Z1090⟩,⟨Z2360,Z7361,Z2360,Z2360⟩,(R u127 Z3263 127),(R (R Z5334 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5789 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1496,(R Z6916 u82 82),Z1496,Z1496⟩,⟨(R u36 Z2666 36),(R Z7632 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3658⟩,⟨⟨(R u79 Z648 79),(R Z6118 u74 74),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1923 u97 97),(R Z7106 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u49 Z2921 49),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R Z967 u81 81),Z6310,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2156,(R (R Z7214 u82 82) u88 88),Z2156,Z2156⟩,(R u127 Z3151 127),Z5202⟩,⟨⟨(R Z1153 u31 31),Z6548,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7432 u92 92) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3298 127),(R (R Z5388 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5445 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1200 32),Z6620,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u49 Z2511 49),(R (R Z7511 u88 88) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3455⟩,⟨⟨(R u15 Z320 15),(R (R Z5814 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6971 u92 92),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z7672 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z6168 u74 74),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z2039,(R Z7134 u74 74),Z2039,Z2039⟩,Z2994,(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R Z1046 u17 17),(R Z6388 u88 88),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7254 u82 82),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3215,(R (R Z5231 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5528 u26 26) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1341,Z6692,Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R Z7530 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨Z377,Z6042,Z377,Z377⟩,⟨Z1765,(R (R Z7037 u74 74) u82 82),Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z7714,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6208 u82 82),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z7172 u74 74) u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3049 127),Z5057⟩,⟨⟨Z1077,Z6436,Z1077,Z1077⟩,⟨Z2342,(R Z7310 u88 88),Z2342,Z2342⟩,(R u127 Z3250 127),Z5294⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5568 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1471 u31 31),(R Z6895 u74 74),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2622 113),(R Z7561 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩,⟨⟨(R Z481 u12 12),Z6088,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R Z7084 u74 74) u88 88),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨Z2878,Z7795,Z2878,Z2878⟩,Z3884⟩,⟨⟨(R Z941 u17 17),Z6260,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2134 u97 97),(R (R Z7200 u82 82) u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R Z3097 u44 44),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨Z1094,(R Z6492 u92 92),Z1094,Z1094⟩,⟨Z2377,(R (R Z7399 u88 88) u92 92),Z2377,Z2377⟩,(R u63 Z3267 63),(R (R Z5339 u26 26) u90 90)⟩⟩,⟨⟨⟨Z275,(R (R Z5795 u38 38) u102 102),Z275,Z275⟩,⟨(R u32 Z1502 32),Z6936,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2680,(R Z7640 u92 92),Z2680,Z2680⟩,Z3683⟩,⟨⟨(R u79 Z659 79),(R Z6126 u74 74),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2004,(R (R Z7112 u74 74) u92 92),Z2004,Z2004⟩,(R u113 Z2940 113),Z4792⟩,⟨⟨Z972,Z6326,Z972,Z972⟩,⟨(R u108 Z2173 108),(R (R Z7229 u82 82) u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3162 127),Z5206⟩,⟨⟨Z1171,(R Z6562 u118 118),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7472 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3323,Z5399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5478 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1248,Z6640,Z1248,Z1248⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7516 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3491⟩,⟨⟨(R u79 Z335 79),Z5819,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1617 32),(R (R Z6980 u92 92) u118 118),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2744 113),(R Z7682 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3771⟩,⟨⟨(R u15 Z727 15),(R Z6176 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z2049 36),(R Z7142 u74 74),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3005,(R (R Z4840 u38 38) u102 102)⟩,⟨⟨Z1053,(R Z6398 u88 88),Z1053,Z1053⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7262 u82 82),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R Z3224 u118 118),(R (R Z5249 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,Z6700,Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R (R Z7537 u88 88) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3572⟩,⟨⟨(R u68 Z386 68),Z6050,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1810,(R (R Z7047 u74 74) u82 82),Z1810,Z1810⟩,⟨(R u127 Z2840 127),Z7740,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3849⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6220 u82 82),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2107 u33 33),(R Z7177 u82 82),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3061 127),(R (R Z5079 u38 38) u102 102)⟩,⟨⟨Z1082,Z6446,Z1082,Z1082⟩,⟨Z2347,Z7331,Z2347,Z2347⟩,(R u127 Z3254 127),(R (R Z5313 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5581 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1481,(R (R Z6905 u82 82) u92 92),Z1481,Z1481⟩,⟨(R u113 Z2633 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z6096 u118 118),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z7088 u74 74) u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2906 u118 118),Z7841,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z4769⟩,⟨⟨Z951,Z6282,Z951,Z951⟩,⟨Z2142,(R (R Z7205 u82 82) u88 88),Z2142,Z2142⟩,Z3108,(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6524,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2384,(R Z7404 u88 88),Z2384,Z2384⟩,(R u63 (R u32 Z3271 32) 63),Z5350⟩⟩,⟨⟨⟨Z285,(R (R Z5799 u38 38) u102 102),Z285,Z285⟩,⟨(R u32 Z1514 32),(R Z6944 u118 118),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2688,(R Z7645 u92 92),Z2688,Z2688⟩,Z3697⟩,⟨⟨Z683,(R Z6138 u74 74),Z683,Z683⟩,⟨Z2016,(R Z7118 u74 74),Z2016,Z2016⟩,(R u113 Z2952 113),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨Z979,(R Z6344 u118 118),Z979,Z979⟩,⟨Z2189,(R (R Z7235 u82 82) u92 92),Z2189,Z2189⟩,(R u127 Z3166 127),Z5214⟩,⟨⟨(R Z1179 u88 88),Z6572,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2454,(R Z7494 u88 88),Z2454,Z2454⟩,Z3328,Z5413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1190 32),Z6590,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2478,(R (R Z7503 u88 88) u92 92),Z2478,Z2478⟩,Z3397⟩,⟨⟨(R Z296 u102 102),(R (R Z5805 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1535,(R Z6950 u88 88),Z1535,Z1535⟩,⟨(R Z2698 u100 100),(R Z7651 u92 92),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3722⟩,⟨⟨Z694,(R Z6154 u74 74),Z694,Z694⟩,⟨Z2028,(R Z7124 u74 74),Z2028,Z2028⟩,Z2961,(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u68 Z1006 68),(R Z6362 u88 88),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u108 Z2223 108),(R Z7241 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3195,(R (R Z5222 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5514 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1274,Z6660,Z1274,Z1274⟩,⟨(R u113 Z2531 113),(R Z7522 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3500⟩,⟨⟨(R u79 Z346 79),Z5850,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1712,Z7000,Z1712,Z1712⟩,⟨Z2775,Z7690,Z2775,Z2775⟩,Z3813⟩,⟨⟨(R u79 Z748 79),(R Z6190 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2066,(R Z7157 u74 74),Z2066,Z2066⟩,(R Z3015 u90 90),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨Z1069,Z6414,Z1069,Z1069⟩,⟨Z2318,(R Z7279 u82 82),Z2318,Z2318⟩,(R Z3229 u118 118),(R (R Z5280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨(R u32 Z1399 32),(R Z6710 u118 118),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2575 113),(R Z7549 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u1 Z415 1),Z6066,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1817 u97 97),(R Z7058 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2850 127),Z7758,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3863⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R Z6232 u82 82),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2115,(R (R Z7188 u82 82) u88 88),Z2115,Z2115⟩,Z3080,(R (R Z5088 u26 26) u90 90)⟩,⟨⟨Z1087,(R Z6456 u92 92),Z1087,Z1087⟩,⟨Z2354,(R Z7340 u92 92),Z2354,Z2354⟩,(R u127 Z3259 127),(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5623 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1492,(R Z6913 u82 82),Z1492,Z1492⟩,⟨Z2647,Z7617,Z2647,Z2647⟩,Z3641⟩,⟨⟨(R u79 Z645 79),(R Z6108 u74 74),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7094 u74 74) u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R (R Z2911 u88 88) u118 118),Z4781⟩,⟨⟨(R Z964 u81 81),Z6298,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2153,(R (R Z7211 u82 82) u88 88),Z2153,Z2153⟩,Z3124,(R (R Z5199 u38 38) u102 102)⟩,⟨⟨Z1130,Z6538,Z1130,Z1130⟩,⟨(R Z2396 u102 102),(R Z7423 u92 92),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3292 127),(R (R Z5385 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5427 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1196 32),Z6598,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2504 u80 80),(R (R Z7508 u88 88) u92 92),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3417⟩,⟨⟨Z300,(R (R Z5811 u38 38) u102 102),Z300,Z300⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z6957 u88 88) u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2705 49),(R Z7664 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3759⟩,⟨⟨Z717,(R (R Z6162 u74 74) u118 118),Z717,Z717⟩,⟨(R u36 Z2036 36),(R Z7130 u74 74),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z2989 u26 26),(R (R Z4821 u26 26) u90 90)⟩,⟨⟨Z1037,(R Z6376 u88 88),Z1037,Z1037⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7250 u82 82),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3209,(R (R Z5228 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5524 u26 26) u90 90),Z88,Z88⟩,⟨(R (R Z1285 u81 81) u90 90),Z6670,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7527 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3540⟩,⟨⟨Z368,(R Z6034 u82 82),Z368,Z368⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z7026,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R Z2779 u38 38),(R Z7703 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3828⟩,⟨⟨(R u79 Z755 79),(R Z6200 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7167 u74 74),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u63 Z3025 63),Z4885⟩,⟨⟨(R Z1074 u81 81),Z6426,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2331,(R (R Z7292 u82 82) u118 118),Z2331,Z2331⟩,(R u63 (R Z3247 u31 31) 63),(R (R Z5284 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5563 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6890 u74 74),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2598 49),(R Z7554 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨(R u65 Z452 65),Z6078,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1830 36),(R Z7071 u74 74),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2871,Z7781,Z2871,Z2871⟩,Z3874⟩,⟨⟨Z935,Z6254,Z935,Z935⟩,⟨(R Z2130 u97 97),(R Z7193 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3094 u44 44),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨Z1091,(R Z6482 u92 92),Z1091,Z1091⟩,⟨Z2361,Z7367,Z2361,Z2361⟩,Z3264,(R (R Z5335 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z5792 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1497,(R Z6932 u88 88),Z1497,Z1497⟩,⟨(R u36 Z2667 36),(R Z7633 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3661⟩,⟨⟨(R u79 Z656 79),(R Z6120 u74 74),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1977,(R (R Z7107 u74 74) u92 92),Z1977,Z1977⟩,(R u49 Z2927 49),Z4786⟩,⟨⟨(R Z969 u81 81),Z6314,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2163 108),(R Z7226 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3152 127),Z5203⟩,⟨⟨(R Z1155 u31 31),Z6556,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7442 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317,(R (R Z5389 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5473 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1202 32),(R Z6624 u118 118),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2514 49),(R Z7512 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R u79 Z328 79),(R (R Z5815 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6972 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),(R Z7674 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R Z721 u80 80),(R Z6170 u82 82),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z2040,(R (R Z7135 u74 74) u118 118),Z2040,Z2040⟩,Z2997,(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R Z1048 u17 17),(R Z6390 u88 88),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 Z2280 108),(R (R Z7255 u82 82) u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3216,(R (R Z5232 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5531 u26 26) u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1343,(R Z6694 u118 118),Z1343,Z1343⟩,⟨(R u49 Z2546 49),(R Z7532 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3555⟩,⟨⟨(R Z378 u4 4),Z6044,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u36 Z1770 36),(R (R (R Z7039 u74 74) u82 82) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2826 63),(R Z7716 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3832⟩,⟨⟨(R u15 Z762 15),(R Z6210 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2084,(R (R Z7174 u82 82) u88 88),Z2084,Z2084⟩,(R u127 Z3051 127),(R (R Z5059 u26 26) u90 90)⟩,⟨⟨Z1079,Z6438,Z1079,Z1079⟩,⟨Z2343,(R Z7313 u88 88),Z2343,Z2343⟩,(R u127 Z3251 127),Z5295⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5569 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1478,(R Z6900 u74 74),Z1478,Z1478⟩,⟨(R u113 Z2623 113),(R (R Z7562 u88 88) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3617⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z6090,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1871,(R (R Z7085 u74 74) u88 88),Z1871,Z1871⟩,⟨Z2884,Z7819,Z2884,Z2884⟩,Z3885⟩,⟨⟨Z948,Z6268,Z948,Z948⟩,⟨(R Z2135 u97 97),(R (R Z7202 u82 82) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3099,(R (R Z5158 u38 38) u102 102)⟩,⟨⟨Z1095,Z6494,Z1095,Z1095⟩,⟨Z2378,(R Z7400 u88 88),Z2378,Z2378⟩,(R u63 (R u32 Z3268 32) 63),(R (R Z5343 u38 38) u102 102)⟩⟩,⟨⟨⟨Z276,(R (R Z5796 u38 38) u102 102),Z276,Z276⟩,⟨(R u32 Z1503 32),Z6937,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2682,(R (R Z7641 u92 92) u118 118),Z2682,Z2682⟩,Z3684⟩,⟨⟨(R u79 Z660 79),(R Z6130 u74 74),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2007,(R (R Z7114 u74 74) u92 92),Z2007,Z2007⟩,(R u113 Z2943 113),Z4795⟩,⟨⟨Z974,Z6334,Z974,Z974⟩,⟨(R u108 Z2174 108),(R (R Z7230 u82 82) u92 92),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3163 127),Z5207⟩,⟨⟨Z1174,Z6566,Z1174,Z1174⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7486 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5479 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1256 u17 17) u26 26),Z6642,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u113 Z2525 113),(R Z7518 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨(R u79 Z340 79),Z5820,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1623 32),Z6985,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2745 113),(R (R Z7683 u92 92) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨(R u15 Z728 15),(R (R Z6178 u82 82) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2050,(R Z7144 u74 74),Z2050,Z2050⟩,Z3008,(R (R Z4868 u38 38) u102 102)⟩,⟨⟨Z1057,(R Z6400 u88 88),Z1057,Z1057⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7263 u82 82) u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R Z3225 u118 118),Z5251⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z6702 u118 118),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u49 Z2550 49),(R Z7539 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3575⟩,⟨⟨(R u68 Z392 68),Z6052,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z7049 u74 74) u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u127 Z2841 127),Z7751,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R Z6222 u82 82),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R Z2108 u33 33),(R Z7178 u82 82),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u127 Z3062 127),Z5081⟩,⟨⟨Z1083,Z6447,Z1083,Z1083⟩,⟨Z2348,(R Z7333 u92 92),Z2348,Z2348⟩,(R u127 Z3255 127),(R (R Z5318 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5583 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1482,(R Z6906 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2634 113),(R Z7577 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨(R u15 Z531 15),Z6098,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1897 u33 33),(R (R Z7089 u74 74) u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R (R Z2907 u88 88) u118 118),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨Z952,(R Z6288 u118 118),Z952,Z952⟩,⟨Z2143,(R (R Z7206 u82 82) u88 88),Z2143,Z2143⟩,(R u108 Z3109 108),Z5193⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6526 u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2387,(R Z7408 u88 88),Z2387,Z2387⟩,(R u63 Z3272 63),Z5356⟩⟩,⟨⟨⟨Z287,(R (R Z5800 u38 38) u102 102),Z287,Z287⟩,⟨(R u32 Z1515 32),(R Z6946 u88 88),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2691,(R Z7646 u92 92),Z2691,Z2691⟩,Z3703⟩,⟨⟨Z688,(R Z6140 u74 74),Z688,Z688⟩,⟨Z2019,(R Z7119 u74 74),Z2019,Z2019⟩,(R u113 Z2953 113),Z4806⟩,⟨⟨Z981,Z6346,Z981,Z981⟩,⟨(R Z2212 u44 44),(R (R (R Z7236 u82 82) u92 92) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3175,Z5215⟩,⟨⟨(R Z1180 u88 88),Z6576,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2469,(R (R Z7499 u88 88) u118 118),Z2469,Z2469⟩,Z3375,Z5414⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23516 ok23516)
