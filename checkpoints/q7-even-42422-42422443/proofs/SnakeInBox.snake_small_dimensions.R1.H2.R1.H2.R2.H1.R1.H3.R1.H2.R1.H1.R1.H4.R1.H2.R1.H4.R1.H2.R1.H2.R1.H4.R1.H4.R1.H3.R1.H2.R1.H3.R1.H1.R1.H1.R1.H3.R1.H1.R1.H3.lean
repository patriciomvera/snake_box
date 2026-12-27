import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19842 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123152819290136) (lf 155653) (lf 155653)) (node (lf 93089501971846011145191444) (lf 14630649946) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51133398278219) (lf 7231889370199221420052) (lf 51133398278219) (lf 51133398278219)) (lf 3424537)) (node (node (lf 11476885643) (lf 927841584031383592) (lf 11476885643) (lf 11476885643)) (node (lf 136901614297269) (lf 122606687223846) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925283) (lf 891802891542118436) (lf 1925283) (lf 1925283)) (lf 3539291)) (node (node (lf 14698127515) (lf 113254932676652) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512800755778) (lf 747672307484426248) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13724936103172250681444) (lf 7969840217733447778360) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1335340)) (node (node (lf 98967120789636) (lf 123157516910646) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458688581) (lf 1098953083654373384) (lf 51132458688581) (lf 51132458688581)) (lf 14020102025498824769596) (lf 2953117720))) (node (node (node (lf 1335443) (lf 837755296893321244) (lf 1335443) (lf 1335443)) (node (lf 134702591025317) (lf 1004418174752014344) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398229021) (lf 7453331363877431509012) (lf 51133398229021) (lf 51133398229021)) (lf 3309863)) (node (node (lf 14161191059) (lf 927851479636181032) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 122607492530226) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711999689) (lf 7231925408891845099558) (lf 16711999689) (lf 16711999689)) (lf 3506545)) (node (node (lf 121508719730843) (lf 14362001452) (lf 121508719730843) (lf 121508719730843)) (node (lf 127007486189767) (lf 666607517010395144) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986667575) (lf 7969885255928744820796) (lf 7986667575) (lf 7986667575)) (lf 927843788759089210)) (node (node (lf 10994520700901422022666) (lf 13825065024) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 122059683872966) (lf 1098968476816801804) (lf 122059683872966) (lf 122059683872966)) (lf 974959) (lf 4295327768))) (node (node (node (lf 11074183301) (lf 113260167282716) (lf 11074183301) (lf 11074183301)) (node (lf 101717107957927) (lf 122610311200780) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 7231871364596804927524) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3391803)) (node (node (lf 85771907383428) (lf 14630469672) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311917) (lf 1004421476776607804) (lf 68723839311917) (lf 68723839311917)) (node (lf 2064618) (lf 9002893904764476096550) (lf 2064618) (lf 2064618)) (lf 3359103)) (node (node (lf 1269911) (lf 12080119860) (lf 1269911) (lf 1269911)) (node (lf 48933703852101) (lf 7969741112153366380552) (lf 48933703852101) (lf 48933703852101)) (lf 16712130805) (lf 1008918479804039244)) (node (node (lf 32439284441139) (lf 113263120072776) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 972878680487821324) (lf 120410953375891) (lf 120410953375891)) (lf 8658067553) (lf 98963563118616))) (node (node (node (lf 891803995751907463) (lf 7516553256) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 35737953558569) (lf 1004393987374891044) (lf 35737953558569) (lf 35737953558569)) (node (lf 1013431976714764448) (lf 7231952429390097743908) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260743)) (node (node (lf 31337759285257) (lf 837768490630152236) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 1004418179181199434) (lf 516151) (lf 516151)) (node (lf 7852679251) (lf 9002893906963499352106) (lf 7852679251) (lf 7852679251)) (lf 837759151358033948)) (node (node (lf 352291) (lf 123157382692916) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 7969822176946659196936) (lf 50033081294923) (lf 50033081294923)) (lf 8255135803) (lf 16913031292)) (node (node (lf 33538661834789) (lf 138552156323916) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769431) (lf 6567779561946705330196) (lf 66526963769431) (lf 66526963769431)) (lf 3350935) (lf 13422362648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469310492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716973740197) (lf 136354475212896) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733439179) (lf 7231925398996240449556) (lf 121510733439179) (lf 121510733439179)) (lf 3490077)) (node (node (lf 24740957888523) (lf 1116992771199516712) (lf 24740957888523) (lf 24740957888523)) (node (lf 1531963) (lf 1099000915765919782) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 7969903257133114802212) (lf 7852564549) (lf 7852564549)) (lf 3440993)) (node (node (lf 14698373275) (lf 136347495432236) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512599404548) (lf 882780298318807048) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13724936101522781798452) (lf 882806687403638840) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 10939662380)) (node (node (lf 10847144904496058220550) (lf 12482773050) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 747678904554258444) (lf 51132727140365) (lf 51132727140365)) (lf 17249050869) (lf 109955994943512))) (node (node (node (lf 1409359877) (lf 837755300114546716) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460757) (lf 122605478772748) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057693) (lf 9002857866071852417044) (lf 68725987057693) (lf 68725987057693)) (lf 3162411)) (node (node (lf 14161240211) (lf 927853678659469352) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 1099000916571226162) (lf 35738222026781) (lf 35738222026781)) (node (lf 16644882632) (lf 828753596270444582) (lf 16644882632) (lf 16644882632)) (lf 3309941)) (node (node (lf 990879889489084564) (lf 16643981356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489772093634) (lf 6789140484234552836104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712130743) (lf 7969903274725300846660) (lf 16712130743) (lf 16712130743)) (lf 113260637044800)) (node (node (lf 15771984011) (lf 14362001472) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434573) (lf 891803990382395404) (lf 62127843434573) (lf 62127843434573)) (lf 2105583) (lf 117653515894808))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (node (lf 135802102669463) (lf 1004396185324437524) (lf 135802102669463) (lf 135802102669463)) (node (lf 778319) (lf 7231889378995314442276) (lf 778319) (lf 778319)) (lf 3408193)) (node (node (lf 98966516703364) (lf 16912449576) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570810909) (lf 1004413780731969604) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584211023) (lf 9003001991155533185062) (lf 7584211023) (lf 7584211023)) (lf 98966985670680)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (node (lf 12101460469257547055112) (lf 7231889363602151653384) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 17249018101) (lf 1008919579315667022)) (node (node (lf 100617462112403) (lf 123158724870216) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970752647314) (lf 103359462211596) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034753) (lf 12214255640))) (node (node (node (lf 9740061028098481635332) (lf 98960341893160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279136297) (lf 1004410480049553444) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 9002839860469435924516) (lf 876645) (lf 876645)) (lf 3162443)) (node (node (lf 48932092846089) (lf 1008905279020367916) (lf 48932092846089) (lf 48932092846089)) (node (lf 96718788228421268288241696) (lf 122609640030288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577896691) (lf 9002839868166017318962) (lf 16577896691) (lf 16577896691)) (lf 13087506460)) (node (node (lf 1400995) (lf 963869283820683316) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 7969840191345168711688) (lf 129207314784459) (lf 129207314784459)) (lf 16980598971) (lf 123156241973344)) (node (node (lf 64324987412517) (lf 117661569302606) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882073) (lf 7305649324896429572116) (lf 66526426882073) (lf 66526426882073)) (lf 3293449) (lf 1008918473160097816)))) (node (node (node (node (lf 1335429) (lf 810733698323677212) (lf 1335429) (lf 1335429)) (node (lf 103915996995733) (lf 8265123247394833252438) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956933029675162) (lf 9002812830075578630164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522847)) (node (node (lf 1310856) (lf 109955995140136) (lf 1310856) (lf 1310856)) (node (lf 103916399648939) (lf 1004418177033715754) (lf 103916399648939) (lf 103916399648939)) (node (lf 1958119) (lf 1098968476817162276) (lf 1958119) (lf 1958119)) (lf 3539297)) (node (node (lf 51129237020685) (lf 963880277192015916) (lf 51129237020685) (lf 51129237020685)) (node (lf 109964384813188) (lf 972852292208394248) (lf 109964384813188) (lf 109964384813188)) (node (lf 138555110105330) (lf 909828285167910968) (lf 138555110105330) (lf 138555110105330)) (lf 12080930868)) (node (node (lf 31338833174565) (lf 109963645616186) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738507) (lf 972858889278226444) (lf 14832738507) (lf 14832738507)) (lf 16980549821) (lf 117653515862040))) (node (node (node (lf 2483134469) (lf 1008892084880932892) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 122607492284428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053766861) (lf 9002920916466635718676) (lf 139103053766861) (lf 139103053766861)) (lf 3162419)) (node (node (lf 29138736029715) (lf 1117004865827602472) (lf 29138736029715) (lf 29138736029715)) (node (lf 68723570860085) (lf 1004413779926663224) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958123) (lf 7231970444888118886438) (lf 1958123) (lf 1958123)) (lf 3424633)) (node (node (lf 270363) (lf 123152819290156) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 738665111048454152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781943) (lf 8117540277710028996676) (lf 16577781943) (lf 16577781943)) (lf 119857706909760)) (node (node (lf 33538124898317) (lf 16643981376) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395977) (lf 972870983906312204) (lf 53331750395977) (lf 53331750395977)) (lf 2056415) (lf 138546786959384))) (node (node (node (lf 2617368583) (lf 98959536521256) (lf 2617368583) (lf 2617368583)) (node (lf 1107986675685277846) (lf 1004410478975811604) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827023) (lf 6789203550022498926628) (lf 1827023) (lf 1827023)) (lf 3522881)) (node (node (lf 5838675991) (lf 119854284357672) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 1099000917779185732) (lf 139100906021021) (lf 139100906021021)) (node (lf 1958119) (lf 7231952432688632627242) (lf 1958119) (lf 1958119)) (lf 113260637044760)) (node (node (lf 4362346521) (lf 7600977391653600460852) (lf 4362346521) (lf 4362346521)) (node (lf 14564270279) (lf 9002776794681489833992) (lf 14564270279) (lf 14564270279)) (lf 17249018073) (lf 14631329882)) (node (node (lf 8929043885775664726162) (lf 963880278936961096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 1098986069003108364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249050873) (lf 112155286831128))) (node (node (node (lf 13490004103) (lf 12080021544) (lf 13490004103) (lf 13490004103)) (node (lf 66524816023605) (lf 1004418176631062564) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 8117414159328276348964) (lf 942187) (lf 942187)) (lf 3277139)) (node (node (lf 84628054252200188107194376) (lf 12214255660) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 1004421478253002834) (lf 581699) (lf 581699)) (node (lf 16577880275) (lf 9002893911361545863218) (lf 16577880275) (lf 16577880275)) (lf 98966985670696)) (node (node (lf 55528357437477) (lf 927841584031465526) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456770) (lf 7969876220142187741192) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16846250171) (lf 1135030262339436640)) (node (node (lf 64325524332597) (lf 136353267253326) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426767385) (lf 9002749779680795328532) (lf 66526426767385) (lf 66526426767385)) (lf 3244301) (lf 113257214492696)))) (node (node (node (node (lf 1335431) (lf 85769423519772) (lf 1335431) (lf 1335431)) (node (lf 103916265447589) (lf 1004393985495842824) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555817037) (lf 8117396136133673811988) (lf 53332555817037) (lf 53332555817037)) (lf 3260709)) (node (node (lf 5570453523) (lf 117653516058664) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 1004403883919212594) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 6789167522324991524902) (lf 16040911047) (lf 16040911047)) (lf 3408241)) (node (node (lf 85837127663781805736280076) (lf 112157702848556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 6272559592575707807752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 138555110105268) (lf 9003002001051137835064) (lf 138555110105268) (lf 138555110105268)) (lf 100066497396790)) (node (node (lf 1333096278779019300) (lf 963880277192015936) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 44535523106831) (lf 909817289648668684) (lf 44535523106831) (lf 44535523106831)) (lf 1056887) (lf 138546786926616))) (node (node (node (lf 4630814725) (lf 8043681221830785957916) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 122609103093772) (lf 1499191) (lf 1499191)) (node (lf 123709890863261) (lf 9002983966861419020308) (lf 123709890863261) (lf 123709890863261)) (lf 3359031)) (node (node (lf 10182836929063844724740) (lf 113257214492712) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738221977645) (lf 1004423675531460664) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846250155) (lf 882796791798988838) (lf 16846250155) (lf 16846250155)) (lf 3187075)) (node (node (lf 86441664369572614215221262) (lf 8264961099116549947444) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 6272640657369000624136) (lf 40136939708425) (lf 40136939708425)) (lf 113643749955258445950812216) (lf 13087146048)) (node (node (lf 1958059) (lf 1117015860944044096) (lf 1958059) (lf 1958059)) (node (lf 1728595) (lf 846777889042399244) (lf 1728595) (lf 1728595)) (lf 1153058960071049438) (lf 927840484519739416))) (node (node (node (lf 13355786375) (lf 109955994976296) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558581) (lf 1004418175557320724) (lf 35737953558581) (lf 35737953558581)) (node (lf 106390194929471084095537184) (lf 801730898994544676) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3260741)) (node (node (lf 12282159239) (lf 1135030259721961512) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198940) (lf 1004421477447696454) (lf 138551150198940) (lf 138551150198940)) (node (lf 1657395039200723024) (lf 846770193803214890) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 123156241842200)) (node (node (lf 15100813469) (lf 8265069185507607035956) (lf 15100813469) (lf 15100813469)) (node (lf 13490495625) (lf 7231952413996934955016) (lf 13490495625) (lf 13490495625)) (lf 9445854497302812229816) (lf 1335408)) (node (node (lf 33538930286643) (lf 119860458373196) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 134148203872268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075) (lf 123151745286168))) (node (node (node (lf 2885787659) (lf 98963563118632) (lf 2885787659) (lf 2885787659)) (node (lf 35737953443865) (lf 1004400584578973734) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 882795692287361060) (lf 1892547) (lf 1892547)) (lf 3277145)) (node (node (lf 6107389979) (lf 12482723884) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 1099000919121363032) (lf 1630403) (lf 1630403)) (node (lf 16309182643) (lf 9002983983354093436978) (lf 16309182643) (lf 16309182643)) (lf 10939662376)) (node (node (lf 88255274414894044026257412) (lf 1116992771199598646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 7969903241739952013320) (lf 1679437) (lf 1679437)) (lf 68727329235005) (lf 85766202163224)) (node (node (lf 33538661720085) (lf 14362214486) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 7969741118750436147220) (lf 136904298930377) (lf 136904298930377)) (lf 3277077) (lf 15033171992))))) (node (node (node (node (node (lf 286725) (lf 136347495825432) (lf 286725) (lf 286725)) (node (lf 93091568025198314593337364) (lf 136354072559706) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104575551798932480008470554) (lf 7969759133148945661972) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3490073)) (node (node (lf 13624369291) (lf 12214255656) (lf 13624369291) (lf 13624369291)) (node (lf 12416630964) (lf 1004418176765280294) (lf 12416630964) (lf 12416630964)) (node (lf 1990851) (lf 7969885242734605287460) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 14698111123) (lf 524332) (lf 14698111123) (lf 14698111123)) (node (lf 11953832472922519257092) (lf 765686706262343688) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 112434676557187077582389300) (lf 8117414170323392626744) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1597484)) (node (node (lf 1368103) (lf 12214730806) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9002983960264349253640) (lf 42336231399437) (lf 42336231399437)) (lf 16980599029) (lf 98959536488472))) (node (node (node (lf 7158066364012550996100) (lf 7600896313666168111132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025301) (lf 1004421473286946824) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 846758099175309332) (lf 68725718605853) (lf 68725718605853)) (lf 3326247)) (node (node (lf 12013723795) (lf 13422362664) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1004418177570586674) (lf 1548349) (lf 1548349)) (node (lf 16644882632) (lf 9002812839971183280166) (lf 16644882632) (lf 16644882632)) (lf 3539313)) (node (node (lf 121508719763613) (lf 14630469676) (lf 121508719763613) (lf 121508719763613)) (node (lf 113812943986823) (lf 7969660047360073564168) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712130803) (lf 7969903270327254335548) (lf 16712130803) (lf 16712130803)) (lf 13087752250)) (node (node (lf 10994736873683535806474) (lf 981897974504865856) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130856783569098) (lf 765703198936973324) (lf 130856783569098) (lf 130856783569098)) (lf 115457138689183988937637950) (lf 109955994976280))) (node (node (node (lf 13221666949) (lf 9150512887853136592924) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957911) (lf 134155384815628) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 747687703466000420) (lf 794719) (lf 794719)) (lf 3522875)) (node (node (lf 98966516703378) (lf 15033172008) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311901) (lf 1004423675799896124) (lf 68723839311901) (lf 68723839311901)) (node (lf 1917132) (lf 7969885243834116915238) (lf 1917132) (lf 1917132)) (lf 3383707)) (node (node (lf 1826971) (lf 963869282075672628) (lf 1826971) (lf 1826971)) (node (lf 44535120437257) (lf 9002758780282980319240) (lf 44535120437257) (lf 44535120437257)) (lf 16712130777) (lf 13825761358)) (node (node (lf 92487031301390908245950482) (lf 7896134315027861192776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970954113218) (lf 990893079265738764) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8658067521) (lf 1135006070465789976))) (node (node (node (lf 1122313) (lf 136347495268392) (lf 1122313) (lf 1122313)) (node (lf 35737953558553) (lf 1004400584444756004) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564941984) (lf 828752496758816804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293511)) (node (node (lf 48929945329673) (lf 98960341893164) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222010401) (lf 1004421477716131914) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852679219) (lf 9002983978956046925866) (lf 7852679219) (lf 7852679219)) (lf 89620667170844)) (node (node (lf 417827) (lf 12080513076) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 8117396129536604045320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16980599027) (lf 1008923975214694486)) (node (node (lf 33538661834773) (lf 8265105227498765598796) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348761) (lf 6789140490831622602772) (lf 53332287348761) (lf 53332287348761)) (lf 3178761) (lf 927853678659469336)))) (node (node (node (node (lf 1106053) (lf 1008892084880736284) (lf 1106053) (lf 1106053)) (node (lf 101716973740181) (lf 138553498501216) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 7305712375291212873748) (lf 138003542139083) (lf 138003542139083)) (lf 3522845)) (node (node (lf 42334217805837) (lf 927843783054671912) (lf 42334217805837) (lf 42334217805837)) (node (lf 33539064487979) (lf 1004400584847409194) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564517) (lf 8117477209723059650596) (lf 7852564517) (lf 7852564517)) (lf 3473761)) (node (node (lf 1286173) (lf 138546787123244) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 891787497707765768) (lf 112713432342661) (lf 112713432342661)) (node (lf 13724936103172250566708) (lf 7969876246530466807864) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 819754099167117364)) (node (node (lf 88859811120682653817520134) (lf 1008908577555349562) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 828743699054886924) (lf 51132458639373) (lf 51132458639373)) (lf 17249050845) (lf 112155286634520))) (node (node (node (lf 2483101701) (lf 9297996768450533867548) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 122606552645644) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718491165) (lf 8117450179329202356244) (lf 68725718491165) (lf 68725718491165)) (lf 3309867)) (node (node (lf 14161436819) (lf 13690830888) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 1004406083345154104) (lf 68723839311931) (lf 68723839311931)) (node (lf 2031816) (lf 7969822193439333613606) (lf 2031816) (lf 2031816)) (lf 3342709)) (node (node (lf 990895282853224602) (lf 16912449580) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 7896134315035445444742) (lf 6936714436824497684488) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577880279) (lf 972885277557784644) (lf 16577880279) (lf 16577880279)) (lf 113262784528448)) (node (node (lf 1053944578863022218) (lf 14630469696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412361) (lf 972868784883023884) (lf 53331750412361) (lf 53331750412361)) (lf 2105567) (lf 123151745122328))) (node (node (node (lf 1006706695) (lf 10469900316) (lf 1006706695) (lf 1006706695)) (node (lf 100617327796375) (lf 1004400583371014164) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 765702101975515172) (lf 1843423) (lf 1843423)) (lf 3440961)) (node (node (lf 1237015) (lf 1008923970718318632) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 122608700489796) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943823) (lf 6789203553321033809962) (lf 16040943823) (lf 16040943823)) (lf 98960543219736)) (node (node (lf 2214830105) (lf 8265042163909842763828) (lf 2214830105) (lf 2214830105)) (node (lf 12101460473106039095304) (lf 7453250292487068925960) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16712114393) (lf 14362632278)) (node (node (lf 133603213615283) (lf 13422690376) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 972880879511109644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8657969249) (lf 1116992771199516696))) (node (node (node (lf 9740205143286557491204) (lf 900818886352863272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524279136281) (lf 1004411579561197604) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 7231970443788607258660) (lf 942181) (lf 942181)) (lf 3342667)) (node (node (lf 84628054252200188107210772) (lf 98963563118636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705601568) (lf 122610042732624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846332147) (lf 7231970451485188653106) (lf 16846332147) (lf 16846332147)) (lf 1008895937198424092)) (node (node (lf 1466531) (lf 1008905280094470196) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 9002857859474782650376) (lf 120410282221707) (lf 120410282221707)) (lf 16846315739) (lf 123158389456992)) (node (node (lf 64324987412501) (lf 119860592590926) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 7453223277486374420500) (lf 66526963769417) (lf 66526963769417)) (lf 3326217) (lf 112157702848536)))) (node (node (node (node (lf 1597573) (lf 927827290380140572) (lf 1597573) (lf 1597573)) (node (lf 99517816152213) (lf 1117015860944175200) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 6936804515414115024916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178789)) (node (node (lf 1204243) (lf 112155286831144) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1004421475568648234) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023655) (lf 8117540260117842952228) (lf 2023655) (lf 2023655)) (lf 3260771)) (node (node (lf 51131384569877) (lf 1008916274136809516) (lf 51131384569877) (lf 51131384569877)) (node (lf 112163408068740) (lf 990866690986311688) (lf 112163408068740) (lf 112163408068740)) (node (lf 1135043461982863540) (lf 7969903268128231079992) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1008905283517022260)) (node (node (lf 22542605918217) (lf 12483166266) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738501) (lf 1098959680723648524) (lf 14832738501) (lf 14832738501)) (lf 139104664395965) (lf 123151745089560))) (node (node (node (lf 4630618117) (lf 85769423683612) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 122607894986764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733389981) (lf 972858889278717972) (lf 121510733389981) (lf 121510733389981)) (lf 3277107)) (node (node (lf 15944596496389) (lf 13825065000) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064438813) (lf 122607895183416) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056427) (lf 7969840207837843128358) (lf 2056427) (lf 2056427)) (lf 3449251)) (node (node (lf 270359) (lf 1117015860944044076) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 7969732104954111623176) (lf 1646665) (lf 1646665)) (node (lf 16577650871) (lf 8117540281008563880010) (lf 16577650871) (lf 16577650871)) (lf 123156241842240)) (node (node (lf 33538124849165) (lf 16912449600) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 1098971775351734284) (lf 62127843418185) (lf 62127843418185)) (lf 2023663) (lf 819754091852234776))) (node (node (node (lf 4765048839) (lf 100059182366760) (lf 4765048839) (lf 4765048839)) (node (lf 1107986675685179542) (lf 1004411578487455764) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 6936777502612443775012) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 5838921751) (lf 1117012562409111592) (lf 5838921751) (lf 5838921751)) (node (lf 139100905971869) (lf 1004413780866187334) (lf 139100905971869) (lf 139100905971869)) (node (lf 1958095) (lf 828755795293700138) (lf 1958095) (lf 1958095)) (lf 1597464)) (node (node (lf 6509830169) (lf 8265060178308352278580) (lf 6509830169) (lf 6509830169)) (node (lf 119310502125705) (lf 7231925392399170682888) (lf 119310502125705) (lf 119310502125705)) (lf 17249018041) (lf 15033720928)) (node (node (lf 8929061900174174208146) (lf 8265123239698251857992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571270) (lf 1098987168514752524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050849) (lf 113254932676632))) (node (node (node (lf 13490004101) (lf 963869282075574312) (lf 13490004101) (lf 13490004101)) (node (lf 31339638497305) (lf 1004421475165995044) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 9002857874867945439268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293523)) (node (node (lf 1269787) (lf 100063074762796) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 1004423677276291154) (lf 614467) (lf 614467)) (node (lf 16577880243) (lf 9002902918560800620594) (lf 16577880243) (lf 16577880243)) (lf 10939269160)) (node (node (lf 88253503491431971867082756) (lf 12214337590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043708269824413548682) (lf 8117450172732132589576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846119099) (lf 136352529055856)) (node (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987498056) (lf 6272640663966070390804) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293453) (lf 1117005965339246616)))) (node (node (node (node (lf 1204363) (lf 98966515908636) (lf 1204363) (lf 1204363)) (node (lf 103916265447573) (lf 1004403881100640264) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057755) (lf 9002839851673342902292) (lf 68725987057755) (lf 68725987057755)) (lf 3309861)) (node (node (lf 10134659219) (lf 123151745286184) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450858) (lf 1004406082942500914) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16040911015) (lf 7231889380094826070054) (lf 16040911015) (lf 16040911015)) (lf 3441009)) (node (node (lf 85837127663780156267462668) (lf 13825065004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 6567707497755597504520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023543) (lf 7453367414664683094076) (lf 2023543) (lf 2023543)) (lf 13087719478)) (node (node (lf 1333096278779019272) (lf 1008916274136809536) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 100949364644900102929432590) (lf 90165322481676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056879) (lf 98959536521240))) (node (node (node (lf 10000343173) (lf 8265042150715703230492) (lf 10000343173) (lf 10000343173)) (node (lf 31339772796967) (lf 14965932044) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 9003001981259928535060) (lf 139103322218653) (lf 139103322218653)) (lf 3424567)) (node (node (lf 10182836931262867980292) (lf 1117005965339246632) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 1099000916973879352) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772246187) (lf 7748515307749944885286) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 1319067) (lf 102266661453876) (lf 1319067) (lf 1319067)) (node (lf 48933703852103) (lf 6936723444023752441864) (lf 48933703852103) (lf 48933703852103)) (lf 13872496543863466033208) (lf 13423370312)) (node (node (lf 1958055) (lf 136347495825472) (lf 1958055) (lf 1958055)) (node (lf 12470512451469747699730) (lf 882806686598234124) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105473) (lf 12080021528))) (node (node (node (lf 11208417415) (lf 113254932512808) (lf 11208417415) (lf 11208417415)) (node (lf 31339772813353) (lf 1004421474092253204) (lf 31339772813353) (lf 31339772813353)) (node (lf 106390194929471084095471648) (lf 7969795170742057713700) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293509)) (node (node (lf 14429642887) (lf 136347495825448) (lf 14429642887) (lf 14429642887)) (node (lf 138551150149788) (lf 1004423676470984774) (lf 138551150149788) (lf 138551150149788)) (node (lf 1657395039200723024) (lf 7969840210036866383914) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 10939662360)) (node (node (lf 1843361) (lf 927840486801653812) (lf 1843361) (lf 1843361)) (node (lf 14564270217) (lf 7453313342881852227592) (lf 14564270217) (lf 14564270217)) (lf 2056315) (lf 917571)) (node (node (lf 31339638579237) (lf 123158993305676) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 990910671452045324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675) (lf 7516717080))) (node (node (node (lf 5033271307) (lf 1135006070465789992) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023593) (lf 1004403883113906214) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892515) (lf 7969876235535350530084) (lf 1892515) (lf 1892515)) (lf 3391835)) (node (node (lf 10537361555) (lf 1008908577555300396) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 1099000919389798492) (lf 1663171) (lf 1663171)) (node (lf 9224480056519836713138) (lf 9003001997752602951730) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 102265520603180)) (node (node (lf 12080947362) (lf 109963377180726) (lf 12080947362) (lf 12080947362)) (node (lf 44535388921925) (lf 8117477194329896861704) (lf 44535388921925) (lf 44535388921925)) (lf 14020102025499227619388) (lf 927827290380009496)) (node (node (lf 64325524299813) (lf 136353804124246) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159866687688) (lf 9002758786880050085908) (lf 123159866687688) (lf 123159866687688)) (lf 3293461) (lf 917528))))) (node (node (node (node (node (lf 90119) (lf 85764860084252) (lf 90119) (lf 90119)) (node (lf 93091568025198314593222676) (lf 138553095848026) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961242) (lf 9002776801278559600660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773)) (node (node (lf 13624500363) (lf 1008906378532012072) (lf 13624500363) (lf 13624500363)) (node (lf 16644513974) (lf 1004421475300212774) (lf 16644513974) (lf 16644513974)) (node (lf 1990819) (lf 8117459195324550135844) (lf 1990819) (lf 1990819)) (lf 3375457)) (node (node (lf 12550627467) (lf 123151745286188) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 828737101985054728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13724936103172250681396) (lf 9002857885863061717048) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 123156241842220)) (node (node (lf 30239321546759) (lf 136351656640566) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132458688525) (lf 9003001974662858768392) (lf 51132458688525) (lf 51132458688525)) (lf 16980599005) (lf 100059182333976))) (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 103915996881045) (lf 1004423672310235144) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057741) (lf 7969840197942238478356) (lf 68725987057741) (lf 68725987057741)) (lf 3424553)) (node (node (lf 14161207443) (lf 1008916274136809512) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 1004421476105519154) (lf 35738222026805) (lf 35738222026805)) (node (lf 2031846) (lf 6936804525309719674918) (lf 2031846) (lf 2031846)) (lf 3178869)) (node (node (lf 121508719730837) (lf 15033172012) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023060679) (lf 8117233999950018412552) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712130791) (lf 972880879511273532) (lf 16712130791) (lf 16712130791)) (lf 1008908582051905594)) (node (node (lf 90068884532266470469812234) (lf 1117005965339246656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130856783569094) (lf 828753594659684364) (lf 130856783569094) (lf 130856783569094)) (lf 2105595) (lf 113254932512792))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 1004392886789505044) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 7969741127546529169444) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 98966046916740) (lf 917544) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538661785629) (lf 1099000917242314812) (lf 33538661785629) (lf 33538661785629)) (node (lf 2064588) (lf 8117540261217354580006) (lf 2064588) (lf 2064588)) (lf 3408255)) (node (node (lf 1826967) (lf 1008905279020466228) (lf 1826967) (lf 1826967)) (node (lf 48933166948361) (lf 6789167505832317108232) (lf 48933166948361) (lf 48933166948361)) (lf 16712130745) (lf 13826023502)) (node (node (lf 92487031319405306755432466) (lf 117661166649416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 981902380672499858) (lf 1098979471933243404) (lf 981902380672499858) (lf 981902380672499858)) (lf 8658034801) (lf 100059853537304))) (node (node (node (lf 22541666164743) (lf 138546786959400) (lf 22541666164743) (lf 22541666164743)) (node (lf 66524816023607) (lf 1004403882979688484) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564909216) (lf 7969822192339821985828) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342663)) (node (node (lf 48932092846101) (lf 12080021548) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 1004423676739420234) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255332403) (lf 9003001993354556440618) (lf 8255332403) (lf 8255332403)) (lf 927831143905607708)) (node (node (lf 1351843) (lf 136351522422836) (lf 1351843) (lf 1351843)) (node (lf 120410416455883) (lf 9002839845076273135624) (lf 120410416455883) (lf 120410416455883)) (lf 16980599019) (lf 1117010366271782998)) (node (node (lf 64325524299827) (lf 9150548943038434689100) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882121) (lf 6936714443421567451156) (lf 66526426882121) (lf 66526426882121)) (lf 3211529) (lf 13690830872)))) (node (node (node (node (lf 1138821) (lf 85769423487004) (lf 1138821) (lf 1138821)) (node (lf 134702591025331) (lf 16643981424) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 801722102901522452) (lf 138003407855819) (lf 138003407855819)) (lf 3359007)) (node (node (lf 9887797121270128132100) (lf 12482723880) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 94905178124558541550665754) (lf 1004406082405629994) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 9002920925262728740900) (lf 6778560549) (lf 6778560549)) (lf 3490145)) (node (node (lf 51129237069845) (lf 927851479636181036) (lf 51129237069845) (lf 51129237069845)) (node (lf 112163609419970) (lf 909801896485683208) (lf 112163609419970) (lf 112163609419970)) (node (lf 139104933028083) (lf 8117450199120411656248) (lf 139104933028083) (lf 139104933028083)) (lf 98966985769012)) (node (node (lf 15503646887) (lf 102262098100282) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849541) (lf 846758097832804364) (lf 121509793849541) (lf 121509793849541)) (lf 17249050813) (lf 113254932480024))) (node (node (node (lf 4630585349) (lf 927827290380304412) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 122606686879756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218715) (lf 9002893894868871446548) (lf 139103322218715) (lf 139103322218715)) (lf 3391789)) (node (node (lf 1220629) (lf 1008918473160097832) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 1004410481391730744) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 8117396146029278461990) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 990895282651873428) (lf 1008923970718318636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486430125394151096454) (lf 7231862342004387381256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577880247) (lf 990899676335702084) (lf 16577880247) (lf 16577880247)) (lf 1335360)) (node (node (lf 33538124898341) (lf 15033172032) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 1098969576328445964) (lf 62127843434569) (lf 62127843434569)) (lf 2056439) (lf 7516553240))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (node (lf 828762948696850582) (lf 1004403881905946644) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 7969759141945038684196) (lf 1827035) (lf 1827035)) (lf 3473729)) (node (node (lf 1677910035) (lf 117655261069352) (lf 1677910035) (lf 1677910035)) (node (lf 103916399665309) (lf 1004421477313478724) (lf 103916399665309) (lf 103916399665309)) (node (lf 1958123) (lf 9002812842170206535722) (lf 1958123) (lf 1958123)) (lf 10939269144)) (node (node (lf 4362346525) (lf 900818889037381684) (lf 4362346525) (lf 4362346525)) (node (lf 13490512069) (lf 7969759126551875895304) (lf 13490512069) (lf 13490512069)) (lf 16712114361) (lf 14362894422)) (node (node (lf 133603213631667) (lf 136352864600136) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1098981670956531724) (lf 1761367) (lf 1761367)) (lf 8657969217) (lf 12482723864))) (node (node (node (lf 9740205152082650513412) (lf 918833285130780712) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953542185) (lf 1004413778584485924) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 846766895268331556) (lf 876647) (lf 876647)) (lf 3359055)) (node (node (lf 84628054252196339615170568) (lf 1135006070465789996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 122610311200848) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443662547) (lf 9002857882564526833714) (lf 16443662547) (lf 16443662547)) (lf 1008913529384468508)) (node (node (lf 1351717) (lf 9298167918430513791028) (lf 1351717) (lf 1351717)) (node (lf 129206375243915) (lf 7453367386077380771848) (lf 129206375243915) (lf 129206375243915)) (lf 16846315707) (lf 1117015863829921888)) (node (node (lf 33538930286629) (lf 123159127523406) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287234073) (lf 738671708118220820) (lf 53332287234073) (lf 53332287234073)) (lf 3178765) (lf 1117004865827602456)))) (node (node (node (node (lf 1138823) (lf 10469343260) (lf 1138823) (lf 1138823)) (node (lf 134702322573477) (lf 1004384089891045384) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 7231952420594004721684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195173)) (node (node (lf 3422724115) (lf 113254932676648) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 1004423674591936554) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892551) (lf 9002983975657512042532) (lf 1892551) (lf 1892551)) (lf 3285391)) (node (node (lf 51131384569869) (lf 927853678659469356) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 1098953083653816328) (lf 1630279) (lf 1630279)) (node (lf 136355885498548) (lf 972878680488017976) (lf 136355885498548) (lf 136355885498548)) (lf 1008905279020490804)) (node (node (lf 31338833174537) (lf 138550948364346) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027460) (lf 828752495148040204) (lf 120960038027460) (lf 120960038027460)) (lf 16980353213) (lf 7516520472))) (node (node (node (lf 2483200005) (lf 1134992876326354972) (lf 2483200005) (lf 2483200005)) (node (lf 9002857884217955877012) (lf 122608700391436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103053766813) (lf 990873288056635412) (lf 139103053766813) (lf 139103053766813)) (lf 3309875)) (node (node (lf 29139004497941) (lf 981897974504865832) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860077) (lf 1004418177973239864) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925323) (lf 9002857875967457067046) (lf 1925323) (lf 1925323)) (lf 3506553)) (node (node (lf 270351) (lf 1135030259721961516) (lf 270351) (lf 270351)) (node (lf 44535120453701) (lf 8117306057544056471560) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150697582724241866934) (lf 1098997064119550032) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 123158389325888)) (node (node (lf 1351112876580175884) (lf 119854284357696) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 62128917192781) (lf 828760191729549324) (lf 62128917192781) (lf 62128917192781)) (lf 2023647) (lf 98960341893144))) (node (node (node (lf 10134560903) (lf 102258474057768) (lf 10134560903) (lf 10134560903)) (node (lf 1107986125593821334) (lf 1004413777510744084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555800657) (lf 7231925407792333471780) (lf 53332555800657) (lf 53332555800657)) (lf 3178821)) (node (node (lf 12282159251) (lf 123152819290152) (lf 12282159251) (lf 12282159251)) (node (lf 103916332548252) (lf 122608834707526) (lf 103916332548252) (lf 103916332548252)) (node (lf 202318730371182) (lf 7969822195638356869162) (lf 202318730371182) (lf 202318730371182)) (lf 117658683621400)) (node (node (lf 6510092321) (lf 918833287546896436) (lf 6510092321) (lf 6510092321)) (node (lf 13490512009) (lf 9002812823478508863496) (lf 13490512009) (lf 13490512009)) (lf 141303956054201) (lf 15033983072)) (node (node (lf 8929061901273685835922) (lf 9298167929425630068808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 972888576092618764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018081) (lf 524312))) (node (node (node (lf 109960357789828) (lf 981883680853491752) (lf 109960357789828) (lf 109960357789828)) (node (lf 66524279119913) (lf 1004423674189283364) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925351) (lf 7305793448880598712356) (lf 1925351) (lf 1925351)) (lf 3359063)) (node (node (lf 3959660571) (lf 102258876825644) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1099000918718709842) (lf 680003) (lf 680003)) (node (lf 16846315731) (lf 9002920932959310135346) (lf 16846315731) (lf 16846315731)) (lf 1335336)) (node (node (lf 88255274378863047984037892) (lf 963870381587300406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058123378647646346) (lf 9002893888271801679880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9298289549712696230074) (lf 85764591550488)) (node (node (lf 64325255864357) (lf 119861129461846) (lf 64325255864357) (lf 64325255864357)) (node (lf 136904298930391) (lf 6936723450620822208532) (lf 136904298930391) (lf 136904298930391)) (lf 3326221) (lf 14362001432)))) (node (node (node (node (lf 1335435) (lf 7600878299267658596380) (lf 1335435) (lf 1335435)) (node (lf 134702859493557) (lf 1004411577682149384) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332555816989) (lf 7231970434992514236436) (lf 53332555816989) (lf 53332555816989)) (lf 3326245)) (node (node (lf 10403094675) (lf 7516717096) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486450842) (lf 1004411580500721714) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16577781927) (lf 7305676356389798494246) (lf 16577781927) (lf 16577781927)) (lf 3457393)) (node (node (lf 85837127663781805736230924) (lf 1008919572671741996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 6936642379230459625480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121147479) (lf 882808886426894396) (lf 8121147479) (lf 8121147479)) (lf 100063074762787)) (node (node (lf 1333096278779002888) (lf 1135017065582231616) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 131405532717255) (lf 972867685371379724) (lf 131405532717255) (lf 131405532717255)) (lf 1007735) (lf 100059182366744))) (node (node (node (lf 11074084997) (lf 9298059818845317169180) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407855638) (lf 122609640030220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053652125) (lf 6567788577942053109796) (lf 139103053652125) (lf 139103053652125)) (lf 3473719)) (node (node (lf 10182836931263069331460) (lf 1135020364117164072) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723839311925) (lf 1004411581171810364) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980467917) (lf 7969876236634862157862) (lf 16980467917) (lf 16980467917)) (lf 3391869)) (node (node (lf 1319063) (lf 900818886352961588) (lf 1319063) (lf 1319063)) (node (lf 44535120453641) (lf 7231871349203642138632) (lf 44535120453641) (lf 44535120453641)) (lf 13872528070710259286072) (lf 1008916278633300040)) (node (node (lf 15973302438) (lf 138546787516480) (lf 15973302438) (lf 15973302438)) (node (lf 12470512453668770955282) (lf 909828284765110284) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8658067577) (lf 963869282075574296))) (node (node (node (lf 13355901063) (lf 360488) (lf 13355901063) (lf 13355901063)) (node (lf 31339772813337) (lf 1004423673115541524) (lf 31339772813337) (lf 31339772813337)) (node (lf 106390194929471083827036192) (lf 9002812838871671652388) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3342661)) (node (node (lf 14429905047) (lf 138546787516456) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1099000917913403462) (lf 532543) (lf 532543)) (node (lf 202318730371152) (lf 9002857878166480322602) (lf 202318730371152) (lf 202318730371152)) (lf 136350381572120)) (node (node (lf 303139) (lf 117659824472116) (lf 303139) (lf 303139)) (node (lf 972888033719779464) (lf 828737103596027912) (lf 972888033719779464) (lf 972888033719779464)) (lf 8389615707) (lf 1597552)) (node (node (lf 31339638579221) (lf 13691125836) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1098997064119549964) (lf 1777753) (lf 1777753)) (lf 3285391) (lf 136347495432216))) (node (node (node (lf 2885804043) (lf 100059853537320) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023577) (lf 1004410480183771174) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 8117450188125295378468) (lf 1990891) (lf 1990891)) (lf 3440987)) (node (node (lf 10537361547) (lf 102262098051116) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 666607512983797768) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 7231970454783723536440) (lf 2007157) (lf 2007157)) (lf 10939269164)) (node (node (lf 11074289796) (lf 9150512902146787754038) (lf 11074289796) (lf 11074289796)) (node (lf 51132727140427) (lf 9002920909869565952008) (lf 51132727140427) (lf 51132727140427)) (lf 114852675792889672658288700) (lf 10469212184)) (node (node (lf 64325524299797) (lf 138552827412566) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354476007638) (lf 6789167512429386874900) (lf 136354476007638) (lf 136354476007638)) (lf 3326229) (lf 16643981336))))) (node (node (node (node (node (lf 155655) (lf 927827290380107804) (lf 155655) (lf 155655)) (node (lf 103916265447603) (lf 15033303136) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357895706) (lf 6936777493816350752788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473693)) (node (node (lf 111062084173963) (lf 100063074762792) (lf 111062084173963) (lf 111062084173963)) (node (lf 16644513972) (lf 1004423674323501094) (lf 16644513972) (lf 16644513972)) (node (lf 1089999768120737954) (lf 9002902910864219226148) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3408225)) (node (node (lf 14698111115) (lf 7516717100) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 846751500762972168) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13724918087124272316468) (lf 7453367412465659838520) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 123158389325868)) (node (node (lf 56628540153895) (lf 927843783054721082) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 738671705165299724) (lf 44535388872717) (lf 44535388872717)) (lf 16980598973) (lf 4295295000))) (node (node (node (lf 872488965) (lf 8264979100320919928860) (lf 872488965) (lf 872488965)) (node (lf 134702859460773) (lf 1099000913752653832) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555702301) (lf 8117414150532183326740) (lf 53332555702301) (lf 53332555702301)) (lf 3457321)) (node (node (lf 12013756563) (lf 109958679560232) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026797) (lf 1004423675128807474) (lf 35738222026797) (lf 35738222026797)) (node (lf 1884360) (lf 7231952430489609371686) (lf 1884360) (lf 1884360)) (lf 3277173)) (node (node (lf 846764701413228692) (lf 917548) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 118210990497927) (lf 9002677715489687502856) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712130775) (lf 9002983988851651575868) (lf 16712130775) (lf 16712130775)) (lf 102265521045562)) (node (node (lf 12550758539) (lf 1135020364117164096) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 882796790993436684) (lf 53331750412365) (lf 53331750412365)) (lf 2105591) (lf 360472))) (node (node (node (lf 882795696851320965) (lf 119857237147676) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 135802102669479) (lf 1004393986301149204) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 9002758795676143108132) (lf 778327) (lf 778327)) (lf 3375425)) (node (node (lf 810733704834072708) (lf 16643981352) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570810925) (lf 1004411581708681284) (lf 68723570810925) (lf 68723570810925)) (node (lf 1957999) (lf 9002983976757023670310) (lf 1957999) (lf 1957999)) (lf 10939072536)) (node (node (lf 122056529363094) (lf 7600959377255090946100) (lf 122056529363094) (lf 122056529363094)) (node (lf 48933703852041) (lf 6936741458422261956616) (lf 48933703852041) (lf 48933703852041)) (lf 136905775325369) (lf 1008919577168183374)) (node (node (lf 102816619602099) (lf 119860189937736) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089988771729391762) (lf 882808885621522444) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8658034785) (lf 918834384642424856))) (node (node (node (lf 40134926082057) (lf 819754091852234792) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339772715033) (lf 1004406082002976804) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 8117396144929766834212) (lf 843877) (lf 843877)) (lf 3424585)) (node (node (lf 48930482233353) (lf 963869282075574316) (lf 48930482233353) (lf 48930482233353)) (node (lf 11806492703664705601592) (lf 1099000918181838922) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7718199347) (lf 7969822200036403380274) (lf 7718199347) (lf 7718199347)) (lf 10940022812)) (node (node (lf 1368227) (lf 8265105214304626065460) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 7231970428395444469768) (lf 129206509478091) (lf 129206509478091)) (lf 16980599003) (lf 1008926174237950042)) (node (node (lf 29140480991253) (lf 9150593979034708475980) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 7231862348601457147924) (lf 48934106505241) (lf 48934106505241)) (lf 3227913) (lf 963882476215304216)))) (node (node (node (node (lf 1204357) (lf 1116978477548240924) (lf 1204357) (lf 1204357)) (node (lf 103915996995749) (lf 16912449648) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956933029675210) (lf 7969795161945964691476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490079)) (node (node (lf 1319049) (lf 1008908577555300392) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550600218) (lf 122606955659306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 972867685371740196) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 33537050976269) (lf 13422362668) (lf 33537050976269) (lf 33537050976269)) (node (lf 918844288368394372) (lf 74772159496200) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104933028021) (lf 7969885253729721565240) (lf 139104933028021) (lf 139104933028021)) (lf 927840490224205876)) (node (node (lf 1035927981061849222) (lf 1135009369000771642) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 882786895388639244) (lf 13758980293) (lf 13758980293)) (lf 16980549853) (lf 327704))) (node (node (node (lf 1409392645) (lf 10469507100) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 122606955347980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890977949) (lf 9002902902068126203924) (lf 123709890977949) (lf 123709890977949)) (lf 3457325)) (node (node (lf 15944596496403) (lf 112157702848552) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064504349) (lf 1004411580903374904) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 9002839861568947552294) (lf 7181262891) (lf 7181262891)) (lf 3375481)) (node (node (lf 990895282853224596) (lf 1117010363385823276) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8486466154191170060422) (lf 7305649318299359805448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781975) (lf 1098986069003206724) (lf 16577781975) (lf 16577781975)) (lf 1597504)) (node (node (lf 24741897609229) (lf 917568) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 93463857414156) (lf 62128917192783) (lf 62128917192783)) (lf 2056431) (lf 136347495268376))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (node (lf 1107986675685277862) (lf 1004406080929234964) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827031) (lf 9002776810074652622884) (lf 1827031) (lf 1827031)) (lf 3506497)) (node (node (lf 3691192343) (lf 1135024762163740712) (lf 3691192343) (lf 3691192343)) (node (lf 139100906021045) (lf 1004423676336767044) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911055) (lf 6936804527508742930474) (lf 16040911055) (lf 16040911055)) (lf 13086752792)) (node (node (lf 6509830173) (lf 9298059832039456702516) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 8117333079141820743688) (lf 110514274869385) (lf 110514274869385)) (lf 136905641107641) (lf 14631067738)) (node (node (lf 6863008549520194945170) (lf 138551887888456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587207) (lf 972885277557686284) (lf 48934106587207) (lf 48934106587207)) (lf 8657838145) (lf 109955995140120))) (node (node (node (lf 79791760605869319544422404) (lf 927840484519739432) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737953542169) (lf 122606553006116) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 7969840206738331500580) (lf 942183) (lf 942183)) (lf 3162451)) (node (node (lf 84628054252200188107210760) (lf 100059853537324) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 134155384815696) (lf 565315) (lf 565315)) (node (lf 16443662515) (lf 8117450195821876772914) (lf 16443662515) (lf 16443662515)) (lf 89620667564060)) (node (node (lf 29140078370853) (lf 918834384642506806) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509461643) (lf 882780299124572168) (lf 129206509461643) (lf 129206509461643)) (lf 16846250203) (lf 1117015865977405536)) (node (node (lf 33538930286613) (lf 13825343566) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769369) (lf 7969732111551181389844) (lf 66526963769369) (lf 66526963769369)) (lf 3195149) (lf 13825064984)))) (node (node (node (node (lf 1204359) (lf 1008892084880769052) (lf 1204359) (lf 1204359)) (node (lf 134702322573461) (lf 1004392885984198664) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 7969822183543728963604) (lf 1810525) (lf 1810525)) (lf 3227941)) (node (node (lf 5570207763) (lf 524328) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 1099000916034355242) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892519) (lf 9003001990056021557284) (lf 1892519) (lf 1892519)) (lf 3375473)) (node (node (lf 85837127663781805736280084) (lf 1008918473160097836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 6051198663690790535176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138554908754100) (lf 9002983986652628320312) (lf 138554908754100) (lf 138554908754100)) (lf 98966986162228)) (node (node (lf 31338833158153) (lf 13422362688) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523139655) (lf 882795691481792524) (lf 44535523139655) (lf 44535523139655)) (lf 9445872513900345000124) (lf 136347495235608))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 122608834625548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 139103322218701) (lf 1098959680724140052) (lf 139103322218701) (lf 139103322218701)) (lf 3424565)) (node (node (lf 10182836931263069331474) (lf 1008919572671741992) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 68723570860061) (lf 1004421476508172344) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925291) (lf 7305793449980110340134) (lf 1925291) (lf 1925291)) (lf 3539321)) (node (node (lf 221207) (lf 819754092523339828) (lf 221207) (lf 221207)) (node (lf 48933166964805) (lf 9002749773083725561864) (lf 48933166964805) (lf 48933166964805)) (node (lf 2039929) (lf 1098999263142838352) (lf 2039929) (lf 2039929)) (lf 10939662400)) (node (node (lf 1400999) (lf 123152819290176) (lf 1400999) (lf 1400999)) (node (lf 62128917192777) (lf 1098976173398310924) (lf 62128917192777) (lf 62128917192777)) (lf 1958111) (lf 900818886352863256))) (node (node (node (lf 11208302727) (lf 4295327784) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 122605479264276) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095537232) (lf 7305712384087305895972) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3195205)) (node (node (lf 14429642899) (lf 1117015860944044072) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198964) (lf 1004418178912763974) (lf 138551150198964) (lf 138551150198964)) (node (lf 202317723713616) (lf 9002839863767970807850) (lf 202317723713616) (lf 202317723713616)) (lf 117660831105048)) (node (node (lf 1319069) (lf 113261777895476) (lf 1319069) (lf 1319069)) (node (lf 14564270277) (lf 6936804508817045258248) (lf 14564270277) (lf 14564270277)) (lf 16711884985) (lf 917539)) (node (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1098989367538040844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371) (lf 117653516058648))) (node (node (node (lf 1138699) (lf 1008905279020367912) (lf 1138699) (lf 1138699)) (node (lf 66524279119897) (lf 1099000915631702052) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 7453367401470543560740) (lf 1990887) (lf 1990887)) (lf 3424599)) (node (node (lf 6107144219) (lf 927843783054671916) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 1004423677678944344) (lf 1614019) (lf 1614019)) (node (lf 16846315699) (lf 1098976173398556722) (lf 16846315699) (lf 16846315699)) (lf 1597480)) (node (node (lf 88255274414891845003001860) (lf 1008906378532094006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 9002902895471056437256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2072701) (lf 85764859985944)) (node (node (lf 64325255864341) (lf 123159664394326) (lf 64325255864341) (lf 64325255864341)) (node (lf 136903762043081) (lf 7231871355800711905300) (lf 136903762043081) (lf 136903762043081)) (lf 3178773) (lf 14630469656)))) (node (node (node (node (lf 1597579) (lf 100066027552796) (lf 1597579) (lf 1597579)) (node (lf 101716973625493) (lf 122604673957896) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605901) (lf 7305757411287486660628) (lf 68725718605901) (lf 68725718605901)) (lf 3162407)) (node (node (lf 12013707411) (lf 136347495432232) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486385306) (lf 1004413779524010034) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15503777959) (lf 9002776811174164250662) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 121506572230805) (lf 113257214492716) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 7231790284410349322248) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121147447) (lf 7969876248729490063420) (lf 8121147447) (lf 8121147447)) (lf 102265520652346)) (node (node (lf 1400875) (lf 13690830912) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 990882084149297164) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1007727) (lf 102258474057752))) (node (node (node (lf 13221568645) (lf 112160655638556) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407757334) (lf 122610042732556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008927827197264028) (lf 6936723459416915230756) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 14362001448) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221912093) (lf 1004418178241675324) (lf 35738221912093) (lf 35738221912093)) (node (lf 16913350860) (lf 8117450189224807006246) (lf 16913350860) (lf 16913350860)) (lf 3416479)) (node (node (lf 1826977) (lf 918833285130879028) (lf 1826977) (lf 1826977)) (node (lf 48933166964745) (lf 747672310303211528) (lf 48933166964745) (lf 48933166964745)) (lf 13872528070710125068344) (lf 13691805772)) (node (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 101160438923276) (lf 133605361377491) (lf 133605361377491)) (lf 8658067569) (lf 1008905279020367896))) (node (node (node (lf 13356032135) (lf 123151745122344) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 1099000914557960212) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564942040) (lf 6936804524210208047140) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 819754091852234796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 122609103142986) (lf 516155) (lf 516155)) (node (lf 1990771) (lf 7969876238833885413418) (lf 1990771) (lf 1990771)) (lf 89620667007004)) (node (node (lf 319523) (lf 119858847760436) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 7748461248061741924360) (lf 1663051) (lf 1663051)) (lf 8389615675) (lf 16644595832)) (node (node (lf 64325255864371) (lf 136353133035596) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 6125057704176870785044) (lf 53332287348809) (lf 53332287348809)) (lf 3326211) (lf 138546787123224))) (node (node (node (lf 5033517067) (lf 918834384642424872) (lf 5033517067) (lf 5033517067)) (node (lf 66524279021593) (lf 1004413778718703654) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 9002893903664964468772) (lf 1925315) (lf 1925315)) (lf 3490139)) (node (node (lf 12550643867) (lf 1135009369000722476) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 738665108095467528) (lf 1613893) (lf 1613893)) (node (lf 68727597867061) (lf 846777890384609336) (lf 68727597867061) (lf 68727597867061)) (lf 113260637044780)) (node (node (lf 98967120789636) (lf 117659958689846) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535388921869) (lf 972852292208951304) (lf 44535388921869) (lf 44535388921869)) (lf 14020102025499227422780) (lf 1008892084880637976)) (node (node (lf 64324987297813) (lf 123159932829786) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867454570696) (lf 6936741465019331723284) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3375385) (lf 16912449560))))))
set_option maxRecDepth 524288 in
private def p19842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7417342e585ba0b92182c2ef06090eee01b830286030bbc18042f585ea0eea18cc2f106310c6e178831a880711142014407888a101a2efc6530bbd194632986508c87194c32141398d1e04e2304c68f0c111916347867e8c071a3c30140098c8a002230ec6450c3917d632285f48bd719142f545f38d0617ca339c6830ce51a4e34f869c8c5f1a7c31746278d3e189a31bc6b30c6d19de35986768ccf1acc333467b8d7e1af233cc6bf0cf5190635f86408c5b1afc316460d8d8618322edc6c30bb519d636186748c7f1b0c31f466f8d2a1a9a308c6950cf117c635685f0888f1ae4223460f8d7219ba2d1c6c50b45183636085a288e71a4c23941398c1e04e22efc6110271176e30681388013177c00445d78bb60022223c5d700110a3616f828c851f0b7c1474405888a10121e8c44707a10ef617a83bc88b3110c22c44578886115a6a4c2f71a91360e0aa8dc086230bdc18840c9889a032224ec167093935be2e78d6e9adb13e46c14d6185de35826b4c2df1ad935161788d68886b10d46a2417b82ca05ea207c44d081d0c3617b830c86ef0bec1bb437385f60dca1b8c2fb06e10e8622883a0873f11441cf43a588a20e920c7c167031d06ae0b481aa839f05ac0e741d182d607421e5c2fd07950f1617e83c4865f0be419743db889e0f6a1ecc44f07b10f5e22783d683ab05ac0ea41d382d6074a198c2f906610cb617c832c86530be4194432b85f20caa1bac2fb06e90f2617e83c887a7113c1e943d5889e0f5220ac44d0829104622684108827113420944618896118222fc44b08bd118e22584629b870be46e143c385fa0f0a6d1c1691b4505fe0b2817e9ab7113c6ad4dd980860c4a6ebc1250185375607586890c031acc3004dd3892e063a6e8c45518c5373e25284770a25189635986248c771acc31d4dcd8a0e372e1838dc98cb61aa26e3c095111137162fd86a89b87017c24f83308ac705ac2b4856303a90c1e17783068027004c0be4dc18886173c22c4dbf82ca125c0be800b031d36f60a682a901ea045a6ddc14f0d22182e08b86530c1525e60aa89789b7315a414d445d88861172188c03f062136de24b84a89b6b1a24358c6b30d6109966da8db70f0e09943c24db784fa09ac43e4db584fe09a413d87c49b67053444688c3055225e26d8c4970949222617780370172365c18347cb91121f2a6d7ccb517f6043c5d64dad889e14bc19283d892f3110c2e784591ae634fa444c97904f2098c4444979913e099c4bc47cb8f961e5c13087dc9b57126c24e4da9889e112c1fe410583aa008c0d38105053d127602b818e8787113422783c28937127424d85b88387058c0e143c785fa02841e34bd98ad20a725ebc2fd078d17a634185e897a72f4c5eb839717b136960ab82d1087a36926d3c569053d369607f812a9b4712ec04281aa9b4316f427f857c834b36740d241a182c201e40d04d9f89a2133424341a582c201e40d24b91972203a40718b8a97232f040708b909b3b18a42f64bfd968a2ff40718cd48cb71a0c32d417f808a05fa2fdc6830bf5366e13f85069b33164c28c4d978cba17f632285fc8d1b01140be46058b9e0aa40a680f905be1a14343868d0d861afc347863f0c0a193c6b681171a7206fc05682570461350e24f8d429b2b125c2b243a388960e8a6c9c68b1b231a7c34e84da85d7170416e815505820baa653c5c305d108ae0b2822b194d363e31486129b1b15942e885b89b1715142a985b89b13038c05c4d6580fe122c0188d891aca1a0c30d4d898be602326c3c07f034518c635c8630971f2f3c0718b8e9b0b059410f8ca7808205fa620cca7032e06546204ca7994e064c6304d8381560f2a11ec2e104793606016830500d6195e2f286569aff0f8c3f24d6f85ba35ba6bec02d060919b61f187fe8cd31afc302439b8b96110c264839b09b619a433645658aca158c2434d4382ce350a6bdc54d094935e607b84069a9711446a54d77896a130a6bac44302aa35bc22d8d738c9e35c6347868c9adf05541764d6d8ac203e4146412f889a15cc2dc412d825a04ec0974d6b83d6025405d496f84f2099c4b74d69891e014c18e46bb80da185630a85e58d7617926b3c5d90ca935960ae81fb035a05e2184c2ef0611358e29980dd04a1358624480370611357e04b80ba9abb122c0ff81789ab714cc06e83d68bf31a542fc4d598a8215242dc4d5781a214746aac0ef0a7a1ad6301868f0d69354e25b8487003e06aa31cc6390d861aba064c5670821030e064800f0185119622584649aa3150c2a885b89a9f026c05f4d4d9a9a30a41108c129a9b089c10c8c1a8ce3089c1078c10813b0bdc1ab83108007000c00086708137027404d81469a97134c1d1430f85ee0c3a4f3c16b042e279a338c4e30385188e22883a28bc3178431146638d06198a334c6c30d2d197e35c86688bb3176432f431385ee0c4a314c6b90c5117762ee86709a930e4c18946338bba18ca6a3c2f70621187e35c861e82fb05940be418182ca060206dc0d701b6008a06cc0d901aa008a6a2c567020210426a1c05f031d35062268365074534fe16e82ea9a7b0ab44c449e7813e13bc0e849e5827a050409547ed8fda279c1f189e482eb05740ba430385de0c0a69dcd3b1a7a009c0158b869a7b34ec58b803115f934ee014802f006a2bfa69cc15505d1) (ReplayFast.packedGroup 6 0xe44753467d9c0e112c227867d13f5381e225844f0bbd220e44b8263110536d6029848f063519f61f18a088c8736d429e45df87de391a202c12505b5002627185fd09120bbc0f5867f012a1424283814b01ee13940e281c30846101415b80cf0cfa1a0431d86430bbe39240048e069cf3112c227844d07d239e2195c44f08a20caa768c3af14010cae02c834f06553b3e1c98dd89d9b0e0c1844ecb861237f47464e8f9d1e1972764c44b089a213c502841d14153b1e22684511d8b021425d83769d8713bc0e94ec18b26110275fc57708811fc6226845106e6003418947eb874e0ebc3f547e38fc60ed43f84ebd889611443fc8ebb8fde0ebc3fd4eb9821e1df275ac44b089a3ad275bc44f089a35b275ac7f70ff210743be435386a63a92759c41b13e93ac62e682e68797113c22684df09c228f4050c0a107953abe120828292cf0fa44b34ead889e113475643c389da0f0a756c0a1078935b617e8d6c9d57165409284409d5300f40be4225844a354a753c44d08a20dc625a83709d4b01641954ea3909e211e20d88469c0715cc084829e8007122435286a90c62196c00183068abf170c2ae8e0289cb13942af81c4893f017c24f4ea1859e2f6274fc13b01213a7602981889d23125c7484673892a0cb231ac6730c693a6e0fe810f1abd3a662b3840e9d2f10044ec4e95896e130a749c52f090d30360f48c0c9d2309040c74e8f8bfa02e2722c5331c893a3601c81789d1700c40158b089abb085c6ae4d759aea0c22744c2b70a1104660a68118877b026427383bc8d6f163c28b407d8556238a028c6510d6d00260af807d00a20022743c0a10181262615b89889d0b111c2fb4e838c3e0622740c8bf11860f8c3c744a988ee12a2257c07f095e0e5c1b14e7f81ca02e272ec0e91cb939f60bb8dfd060939ee09280c08d6b034472086b501d5399613089849aff19bc28348679cca219a30ac03501c2065c30a49e39c3205da3f4c07901191f9e3f489e31afe1f9a3f6c4af06c51fa61e687ed07c20fa43f44e7987de284273bc5dd0cc139d602c832e932b0aa416189949ce70d5c2554e71896a12fa737c043013905ce0b986170119366e020817c84d3138c04a8269038618d431885fb0d4a366c05c426984ce09a405c8dc50a0d185e2f886168a33163c28c4e6d87260c32735c495065d39a6273809905e90c461ac83109ccf138c2834e659cca098413387b49ccb1e0c131886889ef37f40ba44f389ee13ca731c55f0afd398601a81729cbf055c0954e5d8056065c24581f50c2b01bc30a81769cb7195c1814e59821215cc2084e578a62095272ac5c10836116a729c15b08c9394629080d3047d393e1d787a49c9b123418341c981b2008c0e482509c97108c5054e4984d6033c28f823e9c8f0fa44fb43eb87d61ff2722c0dd07b5390e0a980ee9c83147429c40fb81f6049a6bfc3ef0fd902a66bf89d6814b02a40528146939b0fb44e643eb87d61f8271fc425084e213a71ec0ff059a049a71dc0ff028d104e07f829e86d304041b484129c73172c2ae841b0afd38de26983a48a0312241828dc90a0138ae0698e2a9c6b010c06246418c8234fa147c28f0c8319043244da785a2369a6f0c1551bc137c62b08df09abb13bc28a468b885616fc0a783b51c121a2c6ae4e338aba15fa718c1c11ad138be04f81ce9c5b03741ec4d5d8b823572715c521047936461b5810708250d961b285a90c451a2e345859f1b2138a604685f50cb9389e2cf857e9c4b04b40958091007601c407e4e23807601540114e219aae116270fc6010c960bb26f4c5671bd1387604f8e1b8076031208ccd3f023218243274e199bfa0c1a6c3c5d31b0d03f607d80fd0045385e06780ee9c2b051c12581bc9b4f03fc6d34e138a5616e2279c4f30b7138463458e0f8d26135a706c64f1ae21172705c5b30379382621485c108b5381e07a855f051d38162e18e039a7e38062bf867b0c91377e0aa8dde9beb17346fa4dff8ba610dc6c44dfd8c3a1972203c56106c2101a6fdc60301dd37e62b984149bef148406983d09beb37946f9cdab09b137c607c84069abb357422d4def81a203ba6f6c1010825127e24f832e9bd703dc211855d080d37a61b284129bcf0d946a5459b821215cc20944dd863e0e942d983d889af13742cd84d69bcb05346f1c5cd1a7d10be21784629b0f10ec6c34de18b9e34fa6efc5cf1a7e37766b9845a9bb7172c2648dd39afa136a6e6cdc90a1537062b384129b5719443514d95888e19526c4c15b08c535f66be845c9b0f056423146038c06193a6c0c4c909b535f66b886a09af3125c24e4d758bba19626b5c55d0809359622c8d5d8afe355e33d86869aa701040c0405580aa051a69cc4891b9911ce3378472994f00f40c047cb8016005c063410582d60412302c41d0c091b160d68d648d87059c6e946c182ce36aa35fc2ef1b011af61f48d568d7300a46c446b382d2354a356c2dd1ae90e6e1d7839a84cb09943e546a782ce365234fc2dd194d1a761778d7c8d2b12bc6c3468f888a35e2341c0351ab919fe01b8d6a8ce30894338417382ba05ca176c2dd05d9068e0b081a288b7110c22d431785e20c5a18ec2f1063908fe170823e8317057c0c5418982be06221b1c2f306c505de0ae817682f305740bc41c582c60712329c2dd1a710ba616e82e885cf)) (q (ReplayFast.packedGroup 6 0x4ca688c13d01211e7e15f82a90f3d1dfe17c82f706b914ee7cb8151029a1dfa146c3831a2104de09b828c80a3014429d418b80a6062a7cdc15508b9190e2e3851d07c2190a203c0ab07910fae1f5840707e227227c9cb33067a320a5bfcb7f1f2634527ccc5f3011938862148e208933126419849b78b8e17244db4cc3809e01346614f9782aa053c0a987789f2b10744e34f9381c230ca7c8c5cb1ea53e3e24c83288a7f3de429f4f8d8fb2052c4184f8b87c21fd27c4c1c71d4205041284407880e28227a3c0dd1eee0952485c3ef135914e627f85c70a7118e626f8d9e88230efc21884108b47033c28f8f468893124425342bb8c72242a075c0b5057603aa07cc44901f215842d140eb82960ba4325864f0c0218240754f8584de25920e6c5af0b6607347c282549eb73d6c49242c98b7a053c1644f8787f2394a7c2c14105413e0e25884c08cf3059c0b5824e85930b2433c4f538296116434486870c0219a4075cf5301d519e621484ff0a7314e422c45a38cf2168a7c0c49109493c6625884c2899f133c78c4f7f887236227bec5b701360302774c26f1dd13dee49487a707e2243a774c1511dd13756067815304ba3752774c0b505763ba27bcc2fd05f20f4a7bbc16b05fa13e42434f5b9eb61e9a383c7050e0e121a7bac1eb18b53dce1f689248a7f036c1ec453b8a7e166429d4da189fe232229cc6890d0e1ac433d85390b3a36827b2c3d91eca0f4a731c14107b5390e0678e429c43388473140f1811603c27b8cf7104fa09c43cd4f718f4209dc4714f6f8586205a7b6c1c71ac53dae06e82549b77212c05a896298b336ec22d4c0d981a32445f681eb18b13da650683f113953cee21482c31e753d9e1d781531ba53d9606b83c89ec7071c7504f27819e3c9a79cc2b91e7137762e78ddd0ca53d8628e83d098af172c22e44578b96115a605cc0b18ad03c605a80f09ebf0f8c4fc4f5d80720c226e9c5cb1ba53d6e1f789289aab147c0678d549eb303741294f57807205da74ec48f1d393d5609e8464925f24bc331469f829a0b0c34f4403880622be33c86488c2f0ebc42f413380621fa430b817482630e9c457411d875e225208dc557095503c608d8131023903b6078813301d93d4e09b81169ea307fc7654c87812a1ae202dc05b031d221e3ca889d04c6221a62bcc8717d207ac62b4f4b9e9628327a7c10905413d3602688fe9e971fec1f78a0687d7101c1f54f4982a60fbc28f80cf0b8e11743448f478c0218ec3588f2701d607ac29c4f458bc601b27a1c00d002a01d27a0c5c702a60fbc22e4f3f84de215a499c7ab07c21ea2497c3ef07d224b2331c7af12660f8c49746218c42198c6a24c759e7e31d45968337165d31d619f834518e93ce60aa8f389ca3192c31d8e509e7f2ccc63d8339190536766ce87e8863b19542ec831c9e7b0a4c0d54dd5816a375422e4f3b9b0635cc3294f398b9e383432946438c861172485c51f0a7923fe01688fe8ce70d5402c867291ff01b432b869c91eb24141d789008d371ac434d42b185620af415288fe856323d4158890a9de33bc40364f3782ae049a766c05906593a6e04a8f1084d307dc13446b587d21ad2362c37f0d89390e1f68e428c2b07cc30a45818b7e160236bc14f0dad392e0198ecc805f00bc74d49cd883a392a203c3ef139903e607c84069e6b123479a4e8b857e3792217c0391d1505660ac842e86d310cc1b44e09829e38226f4c4311bd11a560b086948ca7173c3294435889a10d279ac03906093cce16b8f3185b63cbe07f82a09d9712347654f2d89120d141834e2582ae3892716c5331c593cae24884930b713ca6277820d0a293c9e28f823c9e4b04042084f2382b21182721c06704ce390a790c141027a04a278fc43307913c760628128981b30340f381ff19ed30366068c369817302c0f481e7185d302e60581ff19e53c6e27981d28edb054407546d7883a116236ac6d50dae121a3b2c76507c61db24dac82f128202d43ea49a39346107441983af1059268e4d183af13693c6626584868d5b173c356451189de1442765c0391d9509362b481c7059e0a740a0824c9e2f055c0484f15829e045a789c6910ca235ba788c4e303853c3e0ff81eb14c53c361e78e689e17025c04a8aa29e1322fc1f088c29e0f112c2288f059166230c1d788c49d473a8c4244f03896e3bea357c6750d5d363e6c78a6303f22a6a6c7c1e703c6299a341c15d0d06363c34a4f01836e0a7a77fc3a9116d1fc61c787f09dfb049c22046b7889e114435b4efb8b22130273fc0971cfd3be61108ca682ff08840bf4ef792c23bd61f1895c9de7113c2288a1d1b862862778c61f0bc5278e01c89e28a9f153c6d44eef9dde076c0f68a9a9ddf2aac0f08a989ddb0e0474b49679dda259c3df4eed87c20fbc3de4eeb84de3ba6075860305d13b9e00d800d01813b962118ee3885227fa75fc1d701853a260eb80c49b6b0e5c6da42af855e3a22085c10b1d7d3b06092844b089a3b02755c44b089a3aaa770c4b703551ade5308dc314d5085e27782170d6d3b7e0aa85cf05da35cc6c14a039406282420e884c9dbb112c22783fa86a7113c22883529db700ec76cc05700e90286227844d01413b5e04f81d2865728941958ada9dab2a1c6e18ada9da712dc26043bd88020ef2746c2270301391e2468e8c9c0f) (ReplayFast.packedGroup 6 0x18aa350c6a11972313c0d88ba08d4331240d88b968c7331cc65c8c6a8a07137c2bb81d70326305428186199206205415488f88a0706cc0d68ba2879b00447d5404b89a615dc0eb82a30b2a081c10d804b1a76367c26f83cd1672140c30c848d09162dd230cc1790c36186432d866f060a3ed2281c5031a722de2281cb09035e2d2208ec4d304ae12c426183790aee075c263811d054618e464386f31672367c26f8502823b16bc2d484c70b2e105c462811d16ba3e2c44d411d8b96135435086a31ae2194422d8fa30239201e5e58c6f035e336a31cc4d30aee075c26382a30b2a081c10d86f30c720f32302c1b305e306b4581416197062cd2017c3f303763a7c68883dd066612c40eb85af0b6631e41298b0109a2134c0dc816502fa004c346804101223c540128487098605240ad815709be0de425283510a6e0fdc017816105e216541c88457060634e432a8b1516d62df45a8862903621a5222bcb0916ce2d246158b1e85e3075c2d785a90b2e083c22b86051a722c545a18b2705e22d52302cd391709115e5848b3d16e62c7c5a982f18222207a0b0cb651a722d62017c4b109860de4346857703ae131c5b884170b2a10c41188d6d16ee30ec22b8195005e34e45d68c9f1b5e2f42017ccc1196e32ec5fb8ba719360bc40278097005e01e40b08e8488af221c5ae85cb08ae0ebc22c888b112a22d43028806987732640ca8c15996a32e46584b7796ee305465c8c1b178a30ac66b4c15977630546688c2b821e2f460d8881496ef341465c8cfc96e315dc0eb85af0b52131c2cb82a3041e2dc45bb8c99032a30ac65c8bfb17a22eb2615cba717ee2f4608880e10ef92dde5e88cb9187633245bb8cfa97a332fc6158cef16ef0654070823b0f092dc60eb8b7117a232e46a68b7717892f465dd8c1516ef04443be884110923d9c4254b719a1a32e468c4b018b6606ec6888c7904a63a7c1ee8333096215dc0eb85af09a2134c0dc80911e2a05240ad81571602105c2ca8c5b046e08bc04f80c103aa009426f84c306f20e4425283510a6e2dc45bb8b371a722cb25b8cdb3188232e464e8b45832e064c6574b018b5e16a42cb82a307ba0ccc258857703ae129429b835706a2130c1bc839505f62dc45e88b3916022d140c88ecb16792d167658b5896732bfc59b8b2d006612246e6830496032d140c88b39035e2c025e8c4b109860e5417d8379098e1bd46438d9f09be140c7828b308a0710bc5e881770c36186432d866f1e6a140c5ba4b718962130c1bc82a303ae2dc46208c3d18f63b2a61ecc4103ae32841088c91032a311c61e84e3197132466348c5109c63242650cc41005a075c119816b1b3e137c69c8c9d992206546234c7b8326065c63d4b718962130c1bc84c70dea367c26f8c8716e2324464cc8871f161e1c44a8f67113532466348cb918c12dc65e88b70990f215c7c5886097a312342458ce1035e2f425a2cb05035e2d1263dcba5035e326263cc5571f01316e1c98f1897072c4c0d78b4e96f32c540d78b5096e31aec7d4898b009e06bc64e4b23835e2c623a1c7590e860ebc3a9490b924e24941d7891a9113391c24680391c311cb6624869518ed1a0e5998b4d17062de43418b228e57391c6fe8f348df308dc485822e8db708dc12082348c231b9c3a1872d0eb21d4c1d78df4893316bc2db85b300461cac6cf43f38a1e3e021e6c3cd1972126464a8bf119220fcc64b4499805a12347d486da879b0f345f38c7d18f231ec1f9c45501c61fe21e6c3cd1a5e33040c98f04879b122c2818fa90d5232f45fb8ca10bf6321a025c315098e006424c83cd0de6012c37c83f3166a2cc47db8b3287e73cd424686590cde18442858b83170a2e0422a83f28df32dcc5b78fb716e1012e02586f911123ee42448cb90d7e138c62d80e317c13ee664a8c911f6e325a65cc4890a06372434e488998fa31e47db8c7a8df300ac0c98cb91e6a123432c866f0a161b6e663888917f5012e02580650da21b641cd86da8de71be47c586f2997332f465f8cb91f6f11543a94b779f7200e479a8d390caa2ddc5a18b811f6e2df27dccb3d16de2d640c88f049f6f17646da4fb58a122dd25f5cdb517d536ce4048db3112d3ea60c98fa89f6726bc7d8c9ad075e26827d7c25304c92226183865d0bd6038c035800711113eb627085089f5700840b58ca9818208d2621cb6118ca064c6554b5d9136202c154888e967f2d746218b3f1661310e0ca819718852d766548c6303262d7259fc191167d3ea602686ba9f4f16a42d98f9c9f2f0f8c3f74ba997de038463246bb80561aec0bb498b809e01345d448fd806e34e2203c4f9080d05ce03c81af02e520c64c58830877f16cc7bc83d3077e367a29dc53b11f9262e4c582b312093e3620e89d89e2b0b3c14f48fd9f2e3e32028c5c900a20bb2414c5b7014a0f1240cc8fd10320a9c414473982a21b6239ac0f7083a3c52395c0a509f51b3e39586cf0e723d9c39a4fa58b5e16a410c82210b2d207e11d881e9f4717341764e0d8b9a136222bce1108ad35ce7068d6e9217027c06048fb9362242c3ea469b8d361352413c1550b9e11746b98de0902f23ec41382a7102d3e862e684d49f3f038c60949fb93f60f8c3fe4f9d8a1e15627c5c5cd09aa36ac6f148fd857e0aa447e48fb857e0aa447d45df8bbe3e2c3fc4133835e))) (q (q (ReplayFast.packedGroup 6 0x1cd6161873493172adc0a346698b9e0554176864b0d62147429e4117822e19a432482e4929f17340aa83b71ae524ee2928523090d24ce2cf857a925f14741f4853c9233172c6c04917863e0e9248ac0d107d23d822ccc59905d91596250856491c30c7c71b44db8b42136a45ac27d1add22b60ab8f370b2a04a20dac16f0369104e29383d8859b0b3420948a9896a0dda449cda1118d222e0b381bc90ff382c12a485b88fe1302152c85b10fe239415288f890ff0ae4153893a90b7240c69e8940906320c449e82c1129d20c615c82c7133920a623a84c080fb238403e88ec80a309ec028481f8966130240bc4c9075a136a09bc64b0c8e18ec31f8137047902f62ea8464816f17346f982e6800302f400080b68fdb129c24b84750892130c26084ab037a1fb46c58ec706220e523f6c5691e8606aa3cfc49506aa129a3c5c4750966362c252477f905a261c15b89a68ecb172c2e089bc8ec717144db46f384d63c9a36ec02d1e591b562ea8f868d9f14cc7ac43698ade0da2017c02f08911b162ca858f046d1ae613c827b0ff9198e331892f1265072e6988bdb070634ca017c02f03963e041ad8fa680eb003c00b80748d53177c4fd8a0887c30f843b286dc87c30f8436c83e90ec50f861f783e10da918ae3d38f73121d18663d3892507c62482308c915122e0ebc48c449983361894325442f9e8e356a0e5c1cb08910066008801900e90fce1d789f107de1fba0e5c02f1d52072a1dfc15103410e8618f8e2c839712c4248802f06aa0efc26183910742163c2ca8073087a3eac35485a91ca614ec62d841704ae16bc26383f3085e06e414d86b90396367c374872f0eba1264315442f8d5216a472982570b5e131c0dc829b0396367c3678edf03421daa1f9c3a10b52394c017853b098e16cc1f9808f0d8a08d47bb83d3085d12663bf8402885f100c3bf81a10bf626b2201c619140d0fce2d48e530a760ccc0eb84c703720fcc1e68edf135e1dfc2fd43f398de347c4038888877f16a42d783bf07e6165a1dfc02f00e601c435485a91ca60ccc258825700c615dc0eb85af098e0a8c1698591040e086c29d86f3050a14dc1aa83590986023c1ca84d305f60d7c1df842f0c2212646c884030d9a012c4258a07083a2802366c9ad105e10744d54403880611547c58a06885f12c426186cd186634ac2178d348d9b0bec26384d30c22126429d86cd0ff616bc2db8d910106100c0a382e5019637ea366c4d30a7616bc26381a10806364424c87330d9a3d9c3944403934626b21dfc4d30b5e131c2d986110932367c6c884fb10520efc69b8c35085e34b21dfc4d30a76131c2d983d3077218441df877f109626bc50082e501ee100a3bfc1a11f611cb66d183948de70a047c0403f807e3522362c03b1ef91ae62d785b31b723c547bb8e628c0703bc30182e48d57108421389fe8d5311241ad802e8d4306bc66c4695891a00e473e445788ae2182341c489060110be24480371b96142a098c131085e0ed477f462b829a012a0d0c1a11f4518667af87fa8c2f32cc5b4819318dd18166528b570326317a025c04b1f4517ee2e58d9308b517a63c788c707de230a281c78b1126098c43f44af90ae1e0413e8862826322e409888d488af185c42d442f915a0ebc45443cd902e20c20d0cdab1f4105e60ad809082e734447d741618096378a0afc06701dd00be0178448823b0edc45b404b9b563832017c3f3005e16a42d9804b0ab23e02025c5af0b52012c62d8597037212c4261838f1d3e021c26982d305460c2c1bc868d037600bc3bf8d111ca60ccc2bb81d70b66081c10d82551a760a1429b834d00c2057c0b9811d162a2e045938b8502221154424411d9a76047426f84850046024c0b08b2116322c9457e8b1708aa06bc49241618a0a1a94354865f0bf617cc05d817902222d3c0b087e882f32c3c5868b03095e2c2a03fc07f0fd905ce5998b11169a06bc341415f823a137c24280230126057c0bc81a117f62fc460281731725068607181a1079a04443be43cd992e33240b98ce483432f4c3f74179998e32545ee8ce302e7064c0b9415f82be068428286a50d521aac2ec85e90c3a0f340bc8be917da2fac5ef417989163ea40bc81af17e50f364c58b871712064c03641a18d723714282415f998606841e68bef02be2fe21e6c5050d5217ec2f480bb00da04445d58193173906866498cc502bf122c7d4411d898e18446cf404b837600bc3bf8e9f0b52394c19984b10aee075c2d7835d0922129426185370a1e3e9c1bc81b901223c540a48157009605940be82191b0a08247d28d9f004a0e4426f811d0c56115c69c8b15164e2d445aa810f0516209208ec11d02be32e421783cd03621fa42f686290d2a06841458cf4879b338c1e68c04885f2f745db8b9317660a2c07187cc82bf18640af81b119be30041e6c0e31d71057e5c7877d0f3e1f5208ecc1502be013408e82ef197233746148bcd19da01e41dd80951b29047668f8ceb1a3630745e3809505e601ec74286b8809712c4261837903ae16bc2d4811d0096165c1c883cd1b3e137c281842f166e2cb457f80331a7110be217862b0c0a1cac5ba8b6d16122d243628b6e8c732064483462b96ce34e45b5450389be15dc0eb85030c721a84315802d197232346278ba11b3a1a52315cc77172e1cb403d80271f32) (ReplayFast.packedGroup 6 0xb7c5c280f885bf1d7c17c82fd0b1503e639f82df01f22f6a21bc2f705f610dc1ca460d8eba1d443aa8b870c1a13243a2460d8ed61d7c17c82fd17b60ebc306858b8a3a147c2c5460d8ac2111416f873b0c1a1a147cd872e97b72e1c3a24bd58b820b046c18d571c652f4e7898f9a97a30ebc6ed40f1858a03c25e7ccd5171306bc5e04b7d81a21db23a6c27304fe259239dcb7d0e9a2e2436983e70e752e265e886d50ebd1d363a68b8907ba2f3c3a64b898da62e241f7875497130f745c4875e97a30fa43694b7d8eaa2df43694bcf9ef2169c17c82fd1eaa0f525e2cc6919ae06bc5e24bcd8b860b9a5e5c703179606cc0d68bb09797004c3818b9d036231325e3c1430b710ef601c848d07792ef62ca84c0877b0e046ba83bc976712347ab4bab8a52093a0e5c1cb175634a41c28bce975b339c0f48d16970710f45c14bab87020e2c5ea4ba78b5a16942ac4ba38ba23e720c5c48f03152e862188b8e96730bec17e8b3895ff1324567c3af0bf52b0e2168b8e8ee72b3c561476f88f2129a3b5c76b0ede172c3b9476b8b8a171c3b542f1960e0bc457f4b8f85f60bf474c4b898a4e3de25c3c4d305f20bec1cf4b85898e13241cf874497070bdc17d839508fe130a5bec3ef07c62df43af85270e992df61ee83e31ef21d3238dc2790ded17de0e385f689f7122427d458b8e3639143a6440d881a07ec561440d881a2fc40f28be0881b078c0fe8c5c816316e420680b08b0b162c2c285b896f30e443114b77838e0a1a5bac3af11412dce0a7841d18b124361d5896a89e313c44864b7182b602f243ec26f04ba21f2259c4b1096616e25b5c27710d113de24684f6885f14cc2174b6798722fbc0f48c0e96bb07d40f68d2696a7212c4d78a071e76283a055c0ab1ab52d46286848689ef00e427b830695f7020c0a34af7870e00cc1824af39b9614224f1c52707ad023603d808c88bf174c21b845e86df0dbc3114629891a278a0d1c03300f202342f685f50c5219740d1846906092bb65e486a118d92b961da84270bf50d2e1db8c570d12199c1a543f58baa0fd4729434b876e0d2a56dc5331ed524364868c7e816302c41e44acf83d207ec0ff8c0695872b0c0f381f919d92b0e61481e118210f9628e83e50a792ae61318e16954f113c70947eb89e607523f1c08b0231137668884dc89b71714325864d0d621a4c26d853c851f1fac3f140f58552379407a828e952b065429e4a879052129253ac4770a2d18f6313863c94bb16bc2db85a91e5635ea520c47709492896076891f82a2387a3f6c3790fd90a361468bbb177e0dec5de428d851a34241bf8d06851b0e1c14648a991520e52486c16d09e233c40f38c2c88733c8c21c8d870989222e23a84a49113348469283971a451fc623d84a48fdb11fc25f46a582d2222a2fbc52904a105de07e812682c720fc4f0842913b5026604c8a750bee2b3c3f68a41006605dc32e85fd0bea1a940be817b0082075c52e8b5102c6022405d41778bee2b3c52080330fda05dc18147ed95da0e1c52045f781321a3453a42159d5202420bbc333013229d40bb8045159d058e0eb82ef013229d45a8816315f612245a98d610caa197432c86310bfa19bc05c80bb0a0e043c561820f04322a9c55c826b1e21058e5a881d7013229d410a8227154e2b0c0b1810f017617dc2238af31d522892022c0451a8d05d62278451069a0ca204cc099148200c43f68acf091a05d4199830715da19741c385f50d4b02343f4807b152a3b1c5724175894e02640ba87ed159e1a9451284ab092e2a1c0c88ab90a9a05dc57d888903fe07a40eb8a5d1c3a2a9a3f6c4510d4a289404c867315b60d643f88aed15ca112c2288397123a24341db891e82eb1a94512817506222b3a0baca410062026424681750c36196c7258ae50fda0c22579c44f08a201340278ed48fdb0de475346a580c61a7609f80908c2738a434e4099813229020bbc45115da0cd41a18adb0ce6289204cc099035e06cc54a8f031585026604c8a95035e290204ccafb16a6122c7638ae5013207fc520807b096e05dc5678e4b0cb219bc284832b8aee13020bbc1ff006a2d44245815d0656184c0bb86a5036e2a1a352c1930322289455c83590fd90cae7638ae505e6111c0db8a8700a6013419544fb9c9637247d6409995f6122c5ae8a5d096e130c26085771d8e05a45a985b10b6a0e5417b8ead1cde2bcc57b8b6702de3eb4352860f16d62a9c27d8099090e0bd424a83cf15b52dae14882111dae06dc23b8a87094e064c1ac8a2496cf3c1c5764b5d8b6216ac2cb8ed296a3025c04a8b5096a7138c2708b51954e3adc579445b876a116a499c5c3126602da5a1c52707a513b626885b8820f35746b14103820e040a275c4eb09da3c9214ec1090ae60a72081c10300452cf670082e89673159c20a4b37821237e259ac56b0ade121a596c0431a8d0ca624a8328964b1e7c22483a49643004401080c087b734441ed4b158ba6394a295c52b1d252c3e1c884c4961701d40604b03892a129a580c043071e0c4a55bc02700d927ee1c78d7688b7172c22d49bd82aa37724dbc50d099d13d629485b889e313c40ff81e9181113c65f381eb18a902c627a84f10b7101a603480b11cc1269e10c817a89d313ac27485b8934708742a68d988c6b138c04c8f110c6a0bd24cec2c11a7d)) (q (ReplayFast.packedGroup 6 0x95c329864b0c020fe43d344018896106c492412b882e04fc0a1812a85d311342288ed113d50706225844f0a960ff209bc52104b2070409b82e886fb2b8c2008af086e30dc41be844b089a1bec4ed43718d560df437e86ff089e0dc4342854b01521c12342c6fd0e06105c1be86ff015a16c42d5844f0b2e0a8c34280a913ba275c3f2899f0b9603440a98eea877b29cc5668aa515e20ef457143719d5a0df4225844f089a11443f38da915e20dc474b8ae28e0b3ab4578844d1bb22b347768ea715c51c0e1be84170b6216ac225844f089a114416985971d5a0dc46ec850f0fce36a45668af11dda2b8a37fc44b13b51bf620b8143027e04a435546fb93c2106c4ec46f795ea07fc53846ef8dee297c52281e914951a16225845112aa254c4a886ef0d0a24fa37bcf0f1552079c53b46ef92aa0ebc4a846ab86fa11343558f8d107d0df675386ef070a0df451d46ef95be0e2451c46ed91b213fc46b46ab88962124225844d0d56276a20cc41908b510b62168d888b7f09ec1a742f78b7e0b2c17b46eb897a1aba372c3e3075e27a2371c09705e91b86246803915e51a460688eea86db0e541b684c0886710cc080869080bb01740a346df8942121a36cc42508b51a7e07e81288d23055c094468189920582305c6910ca222d223dcc7303d6314a1cec0f7058635ac1ce868101ca182a1cec0f71ad622bc34f432d871e12d424a834d061e002c006832d065e0dd41ce852b0da216e425185d108f51b4e2df8e328c43053c572418b8c42062a009c01316a11b460098b348a57004c29541038026040a0bbc01302ed03f600980fc8acb004c2b246af802624ea353c013136d133e00984ce8d4b004c71241c980260722350c0131b3d1a5e0098e22820b004c082466380261a9a31fc0131b19036600980d881b7004c06d40238026008a243c013090d18b6331816f12ce2592301c39106e10bbe1778af7006636522fbc1510c05168e01983028823053c208456b85822f32206c2a308190f962e283e489b30a042fb44858b9e3e6a23dc38f1ce111162e7876486df132c1b74009888a0022208c5c11c41097e12f85a281d709bc07543e189923d9a1bbc56b082109de13b8f4885f3120426042ad832a311205bc16b02ce2b6c242848108f62eac1f040218dea0084369404b898e012a010c48109820ab417c86a50b5e16a437086af02ca00bc21880210dbe0b542cb84fd016e1ca439b86fd0e661c340b78205875e31b205bc6df0d4a16cc370816b02ce0ddc05b825704da0984127870a816f1b7c35284c70dc21abc75880b70c96193431b869309b218b41d786ff040a1c3a316c7050e2608160b7820489b31b8435784d90d421bac38980b50db11366372870f016a1b421bbc1650ed21c2437787171bc205bc136864b0c9231c431b862d040a04440da402188621a940178020869f3e846d58eb08043055c0808020855b1a942d784c70dc21abc24086e302ae0ddc1a7871f0e521cdc37e87310e66172c1d784d90d2e130431f802f087a1c341568e3100421c1c38c434f8d4a16bc371837702ae024400e86af00220d3c20b86fb1151008601080111e390dde0b581691e5d0d3e35284c70dee1bb41a781551f150d3e35284c70dc61bdc37686e10e0a1d9c3928561069e1dc439c8e04869f1b84357874702ae024400e848106ee1a942638165005e10f438988a904da05bc05b8c8b075a0e5c39e834f19091bb637086af05461bb4381871b0e0a0a9c392471b82aa2b3a37bc71b05461bb437b471b8dc21da435787431bbd1b8e35284c70dbe1b8c38d87210eb2053435284c71f151c8637086af0dca1bac37783af1bbd1c6e37086e68dc71b8435787290e6e1b8c3988733075e10740a785fa8dcf1d4c373841d0e9d1bee1ac8d468dc312043698dff09811b7e15186ed0dbe1bf437182b30e3d1b7e37086df05521bea370c2a7057e1b82383c16b02ce05a40a0887e8e071bfc15387208def1c2439b82a70e4d1bb60b58169053616bc35246e9974a2e540c98b048da7120426146af89a61a92350c4c9075e3832342c4c90c8305540b0460d8d422f222c5c3b5084e377a17cc10905f114e626681bc89070fbc29c400389c6000c2834269806e1224134447f82aa0ebc264804a88f324bc357891487f30f8c5be42fd93aa20ec21189d285f710a435642f982d605a42b982a085ef10a42bf40f99d3e049a009c7030e5e004c3ae8479075e2f6a009c01301f21dbc1fc8754803f12241834013803e11fc17c81ab08fe130c42d873b00260bdc17d8bcb072a165440342f988fe130c42d873b05fa0bdc17c82fb170e1cbc6d28dff072a105c2ca8edf0dda1d2415f888888f30bf439d843b8b9e2f4a17ec2fd0da510de3208d68886b16bc2cb42fd8e361cba08cc52904a503e607c86e910b604645c1873e81f303e439182fd05f62cdc397875f0da609f421a873b0ea2107476f44358eaa216c21b873f02331c0c3af872f0b9204643b082fd05f603e43918b370ea21cec21a86e901fe0b4472f841708761d5437b827b1dbd10d607b8421057e1f8a08cc5770fd903e642d875f01f22b0c5d08b3901e62e3c20b84350e76120c23f84790e5e1724154811912f21d040458706886b03e417e84350dd10b7e0a88fa281f318342e98d890eba105c30684370ea21d7c17c82fb0b8a) (q (ReplayFast.packedGroup 6 0x942050c093013200941e181db04ae051422785b508a2031c0ef80a103ba07b40ec8ec1157e094c1e78dc31579077601283c3018e076c0ef80a103e6113c22881dd1b8629641e78a5283bf11440ca819114e2285c1e7867314d5031e0ed826d04e6113c3eb402583ae1bec0ef809f1c360092050ca71079e1ada012c6fb03be027c0ed827503ae024c04c850114ee285c0f8819514ce0494049809908961134220843f018e15dc1bc802500860dc4050450183ea065c51340a194ee29a4050850083b7075c049809903b61bec3488a7703e2375c533469183b61bec0fa81ed158a024c755809883bf077c3488aa883b70704049809904ae075c0a285b503b6094427786e7015a0ffc2c985168dcf095c2da814503b6094404980990dce085c52246e7889e114412b85b5028a076c1298dc304a213bc0eb81ed0a2e024c04c83c3089e164c5608abd157e0f3c45f41db83b60f0c227845103b207746e18d790dce296c52c8a53142a0f3c07487908dcf076c0ec81dd1af2095c1e1844f03e629cc53886b707960f3c3c841dd948e07cc53041db84ae075c04980990dce0ffc37d859303ba07cc0ed86fd1495077612b86e707fe024c04c86fb0b26075c52281dd14c61bf627785168df71bec53b81f714891bee0f981f514bd1b9e12b85b5028a060c12980930132076437381f503da3aac56246e783b2024c04c8a7703e23aac53341d984ae024c04c89e71d823bbc53181d914cd1aae0f58dc684d7358432a8631012a138c74d84891ac204a432c826b1afd0ffe1ff86ab149a07b452746ab83e607e455543ff94ca29140f78a66829f053c225844f01c20ffc1ad8a1c8cfb113c228867c877700dc74783ba8d2307d453141df83be076c53b467d892a0cc2316c3cf05d239dc73445b78b6e09cc13687ce8b6f1e2413788908ac329cc0f98a5a89bf35b456b40bf807602fa0f4c1e9158a078455443c5892e129a1dec33f0676287a1b8c6b7142e0ce4534436d948e064c50a40bb806e02ec6cb83028653288c50c8a2105d30f3c6a242238896113c31685e883d307a40fd8a9a82c30d6c0b04221889a113c3778d6d0dee29620b0c44b089e155c1ff414f889e11441a8832882571384271812b14e104de227844d153e35b457040a189be13840508a7082573adc53141299ac200dc747409d8d5229ca049c36d029e04ac049854d1af612ac24a809d0896113c1fe835c812704ac0a781370252051409f81430ac211342258129029e1b3404981830b6a0514129812b02c2286c0c9822102ff08ac532416184f63992095c14f013a0f0c094844b089e04ac2a78ef90a9a0ba47948515043a088c3548a5b077a2b040898ec702c104ae228867301263aa40c185b5028a094c04e814f026e04a41b8837908961134366817f04da09ec130812b0a1e26120bfc1830b6e2ab45598aaf14ca0cd42468f5d0caa17646da81bd1d8e2ac2049c14f026e112c22681290dce0dc40bf8093078a143c09584bd00261b3424b826d14f50f166d88093028a16d47d78a7a8127053c2a78ef90a9a0ba428a81d7044636c42558a61148e2a141998035012505fe0a7817f1de6286418a84971af6053c04e8a1b078a36dc0e0835c878b053c09b850f025609cc1e2417f829e04dc0948145027e050c0bf867d0ac3143c2a5812b01860f142b08273131519f60bf814f044208ac6d88a7b032e2982110c14f028a112c227813f028607041e286a914b603844c5417f829e153417485150442053c2a682e90a2a12ac1998223094a125c52381d714c200d40bf80938cfa024a174c14f08ee35ea049c14f0a9a3ca4049809d06e20de405c85f90cb20c0c6d88a7c82ff053c2a6809d0896113c22883fd150a370c1ae8db6813b053c0a2813f02860ba404e8311078a0db42b08a2314b603844c5854d02fe29cc0c98db115091586225844f0d5215341e58a4d01d228521e5c0e301ca286a1e2c1291d690db6094844b089a0db21bec44b089e3c24463409d80860ba40a783c3026e04a41b8844b089e113422880c30a1e1aa41c7809d06fa27aa1b6c8091186107446042e986ae3b720baca9f15420e5c54e409d82ea02745718aeb072e2b620b0c44b027e11444248841109620541d78a8f147606bc10a8a6e826f04a409b8ec8829f04a420b85b10b56112c2268451026e3b242cb82a3029e2124420884b075e132432086cc829f16c42d58417025204dc76485970546112c226845106da10740a789eb05d2280426481610d990db609481371d9216c42d584170b2e112c5038451089627b426482a3135a05347c541378252112c2268137108e212209bc44b089a3b92095c129089611344b0895f083a206a094c417027e050c09581288127113c2268093078a3c2a095c137025616ac225844f0b6a08942b081d705a6086c11483cb06da15643548a73035e3b4c549436d86e2105c22684511cde0db445443cb8896113c5158a4307961a4473783fd07f628d429b8333007234e2348c5ab0896113c2da8a3f0ab21aa2342cda9147d15861b88417089a114421b88a90a43003400d80c4886f04fc18880908803155c1fe42d182a21a4209bc44d124610044958417027e050c094812b0546240c227892105a6239422589250b9e0b4447c856102aa04dc47881450b6a02b42908251037e10da290c44f1242) (ReplayFast.packedGroup 6 0x39fc532412b8d3a3aa40b0814f0caa005405c811d027e04ac47e85370bb200e40498099089a11443018a6d1b6a36c453041618d3a016433e414f827e079453540b9823a00dc01c869d002a113c226845106660cd41a081d91d4a2b640b081c1155e2b742448d6104d6197432c8a9d0bfa19bc6b68ad7012e138405c85070a6e053a09fc039023a1a7400a844f08a22ecc30d865b027e0ccc19a83411d4a2b640ec81c11ac22b720ecc451089e1a741998ea50072047419a8093013211341bd860315a504fe00a8629023900e601c813f15d5042e32e86590bfa19bc085413f83c204fa085c11d006e00540498099089611346af810b1f5904fe01c8edd15d500e609f8039079e2ba409f8039023a0cdc00a83c31d5a3adc5778aa114ae138c02483e911f904fe34e84510ce62b5201cc13f0072024c04c8e0715bd04fe227845113d100e6225844f0d52076409f811d066e0f7434e85ab0896113c2da80390fea27dc0a981e90ab20a046bc81e283d3113c22589f7012613f428789fd1caa17042ae89a90d0e19ec2be82c11241078e08e8aef150212246a28d67060107661b0813f889e11344fa411d886e1a740ec8acd06a62b1c225813f08a22b2c0ef8ac9072e078c199821502c229a455684a7092e29f40c8811d11710796754869c83c71a740ec8acd06a62b1c56581df15920e5c09f845102c20d6c556821514d222842538191092e29f20f0c35b0d39077e0498e070131077623b84a683b32b2c228869d0ce62b1c049809903b20e5c7038ac883b3112c227845113d23e5c4f6418989c21b820c0c88b0985050e15984e7038903de07b8b72818f0d7424a84a4817f29c47568a4480730054225844f12c225741f18038814326641f187ce813b27244e283e30fc101be25b8bbc809312243554039802a1eea014c13f012602642258143089a3bf2012ceb71515005601280a1134e077401c806f03b2005450b8a4501c63af4537401583b200540378039089e114401480491b86077c75e8f0701c60db2024c18114a607fc56e4015830202840eb8093013200546eb8220802b01bc01c83bd002900a60c08a2703fe285200ac0a103ae024c04c8dd7005201bc17480c7007202fc0f083cf0302009437781e303be00541cb83190092013c0c44015804a024c04c844d08a202740ff8a4714aa0054748409d8302024c04c844d08a202745738015802a0e341b941e383022b440ff8a5083bf077c52b41e1879e0c5422782ff066e0d744e241899d220ca204ec181004a02745548e91151100a605081d7012602646eb86650bd601bc05f803903021bbc0c48a5f144e038c014804f067e01aa0c4c02503ae07fc50a81891d5e291a0c4c04f0cca17842478193031102fe03780c7030202840eb8093013229dc0958a71079e02fc33085dd05ea025c6eb8a44817f01bc01c8a17067e031c538809d14c600940eb82e91d5e2982037c0a1012602640f08eab14b500fe015806f1c9900e6050809d03ae024c04c81e500722a9452d809f024a02fa01cc1e903ca0604012845103b21bbc522867303b6294c5238053091e00fc52881e300720c74726403f812600fc04c41d983b202820f4c0a103ae024c04c8dd703ca296c0c0845104420f3c3398a5283cb031c0c084510dee078433981e5079e2b740ff8a6a83cb112c227845113d227dc0ef83af13f1078e227844b13ee0fb43fa41df8302077a0f0c18115f207fc53941df95de07fc537406f8cae01ba050c0a1030300942a681d70126146404c40a1814202740eb80930132060453b8aa9158a07e452f809f03ba2be40f08e1b144e077c0f18ecf15a1078e1a284f683c306cc52141df8302028453b8ac503f2297c04e8aa9004a075c2d881430326077c54441dd804a155c6d441818302027454d80a114ce07fc527809f03ae386c34e41db80ae3a42037c02b009a064c0374181814207ec0ed8a69013a298c01281e103c619542ec818114c23a4400581dc83c7122422886dd142e19cc5358337145600cc1834181814207ec0fe81e10302076c52281dd07ba002c01d867d14d631d417441e1804a112c227840114e5077605081dc83bf09047808e2e83bb07ec0fe8a45013a298c04f8e8883b707ec0fe8a45013a298c04f81d71c69060605080c714e22bd40fd8abe818f0ee41e18ead0441009601281d7018e2aec0c08aab03f607f45328d531499060601280c71576028453281ff03b229320bfc01b0355031e012844f013a2a640638a4d0286051409f81c1131613bc0eb80930132112c28b859315560ffc65383cb0faa0ae430c40c7804a027454c8093042e026204ec02503ae031c0f281e303c2060404e817f149906060ed8a5e813b15346d4817b0a9a112c227809c818f06fc0eb80c7030205ec6c74181818e079c0f581bf004a075c0a2813f028616d40ee8251157629940e0898b03be29ec0c086c283bf00940eb8ca714360f0c55a81e903be2aba0f4c1d70cfa0606005818083bf0cfc31641dd818e269c05681bf0126077404c40c7837e00940498099018e076452689a703bb268c37741db9576361453b41d9812602640928ebe818f00945558a4f018e07a46c28a66818f0094555854f1582112c227854d0d51009601280a183ae05ea012c025018e07040508560818f009412b8093013205142da81d9042e))))) (q (q (q (ReplayFast.packedGroup 6 0xbba15ac4370896208415a88348103020401142718f061e1c1388796889b124c29a444b854e0b044154437857e0b2c159898e86130d5c1ca430586120c12200c0811e790ffe1f7896086e30b6c1b882d8879f02040d54217842e2a1a1e5c78707c622621e1c5710ada1b7a10bc21709490ef60528d7a875b171429e438d896e3b4c78186af0b1a15621bec1c705b10dce2d985a90ab102ae0558d6286e3081c150436d828613021b0c5731e9d0d4e0a18574869712f41814005800a0cba1a2c30300490d0616c802f05a90cb605489da8657174405c407f80fe063a194caa70a5e121a18ec41b17a9079e5b381e71eea325218cc7d513520f8c4d64317834e008a184cb9115fa03945884097812e2f5a182cb9116090c0e298852d090d0a4e14980811dc10286050899a8603161c2c6802485ff151c2aa802484d703a413542f5805e3e0a174c143098200bc14d42e190660acc4c642af93923e5441b429b84421302135c0e1184909a65ab8f9f1a0109465a680e1180509065a58b4f07022d2211dc23b05820afc4274239805a013411c423b93660b2c417423980da23fc2f184671d0508ae2a98db081bf037c00a42239a0a07fc60942218d5e00f20fbc1f718e5087607e8014834b06943f442178b0e0292109c02f00790236018808c841b026c0e841e583ca08341d6890c841b07944ad83b712b1079e5b381ff03ce33e20f4c1e703e6339a0f2c94d128e0ebc4a541e38852106c41c41e1876e12120efc2a7104d076e798829a83b3182c7a041c582ae02620e1c15300ce0d2a0e0c77308f62f920c4c189038222941d28b7483830edc1d683a5116d062645388d507560e9445c4033807600ca0bac663103d05862c884c1103e3e0c01c888a80bb01740a7c14f01d2038c5f1414f9652039458b405d97522cca002c00500b9051e002832c828b001457d4143800a12ca058c005016104de0028584826300146a8412b800a1faa08ec00509d9042e0028f1a817f001427440bb800a1e2a05cc00509e902960028f2a813700142794099800a38ea04bc0050149025600286968127001470a4055800a015203fc005093501be00286c0809300146c5403d800a18fa01cc0051ab100ce0028d4e8053001404d4025800a16e200ac005028d00265bd8b6d07162c32002c02500520054228869d000a0024339811d00720e1c01980930132113430181e514d629cc05f8a6d06060f3c03d83970caa176432f8317006f11b41b1401588a21a7400280090ce6047401c8387006600540498099091a00dc5298335060a197430e8e47035e06cc524806f149d00de0128029007a047401c8009070e005476581af036600dc7568a8d157e2b1425b832b031100f608e803900120e1c00a8ecb035e06cc01b8033091a0c2432c866f01260264756803d15222a5c2ca84e10a0e130429b888a807b024c0378098806f024c04c8ec1151a163c769402988a21a743398039023a0cd41a08ad8804b1a74225844f06b60fea004c0050072047434e8015028a16d42288a291d5a28f40048a2b1b0a329c3398a330456084c51b8a4304a228c419a84891af228b411d863500060f3c29b8684801300e408e869d012602642268451091a180c51c867306f628dc7ae8335072e19542ec865f1b6a01fc51681b7145d001604980991c0e047400484510d3a19cc05c8039004a2b9c56e837b072e001457c835b1381009608e8039004a0e1c1bd8a38804b070408e802508a21a7433980b9006e005418186550cba176430785fd00522b8c5698e7f05d23c345588a7f03b62a7a014c015023a00dc012809701720c0c32e85fd0c3a195431880bb08a21a7433980291cfe0014557854d1df229ac7238223043a083455e81431539001608e8025006e02e418186550c1e197c2ec8039079e0e5c00286e28053047401b80b90606195432f85d90382114434e867300722b641cb8db500fe2a140db8a92804b002404980990052381c01240298012012405c811d0d3a00a457a8eb7155200f432a8f351d5229da01ec09500720024228869d0ce62b741cb80b9002a1764318865f1b6a0014544810b038500a6004804908a21a7433980b900720f0c56b8397005219542ec865f000a05840958aa2800b11c423780048053024c04c858f0786002402480b9023a02b434e8f3514e200f4746802882570254228869d0ce62b5c05c8039002a17643188db503862a0c085c2391af1012601c811d06f6077c012c13107862b82004c039023a0124012837b03be002409b4049823a122405c803702160c1a012c11d091202e401b83070caa197c2ec84510d3a19cc01c8093013211340b08009153a180c09b814f1b6a00940db8a788013047424480b9006e0c1c32c866f0cba17f432a863102561a7403180150896113c22684e3009202541348f110cfe071447e850905c20abc0a585bd00121af473c84111421058632f85d908a21a7433980b90072024c04c844f089a06fc6b68ad70c0604dc0a78db5004a06dc541414f8072113c226813700fe05d41cb84de800b0d8c002831a804b009454841318126026422684510c062b9a095c12b0172047401b83030072112c2288379026104fe13e8668825704ac34e814f1d5204fc53b837d038229ca0a7c12b0cba17f409f811d006e00540f28a770786152c2a68a7114e6) (ReplayFast.packedGroup 6 0x63452e81bc831b02041f48285031a35ea1f4c54d01010ea64ca82aa86b31f346f887f686ab033c4bf42e98a4e00bc2e882498aca0092123c3a913d909161fb8e2c843b26a44d883e90fa9035620186e51d750316493891b120611fc492408388ea127429c40818102020c01080c5096e06e406a80d9050d035625b82d3098103160408083004208740398071011e0314142828709ce086c1698b0f0d3d03160408083004208740388073004203f404782470506035412281bd0b5e142406288ac848f0b4c1408829093a084e29c84c081070204010842b043a020c25b81b902060a1414382490cae3b4a081c02101b1020e03980710042023c04081770052008c21580fd010e0e446bb408180e6023c0408021010612dc0dc80d9052600540108285086e091c0d382d88107085c01080bb09821b7c250854501b2084c0dd8341039a0a0a040c07300e2023c0108083096e06e406c8021050a0a1c04086e119510366250829a810701cc0478103050e1b8414280c10db6020c06c84c4810701cc0478103050e1b8414280c10db603641ad808281b300bc0de408380e6023c08182870dc20a1406086db010611942d481bc810701cc0388021011e040c14386e100460a1406082350486005404180d906b20e52152cb8d06fe3082081c54706b60d5471b86d50a7600840398257094202ec2a985450982121c174829b0aca040c14184c7037607342cb8391054a13e426f84ae89f3100c0d0831882072d0c7168e8709f208d414140d980420e442208103010e005401180d905061b8601480a304691036287836c838310340e042c3847624ac48182c3102919b6505866d13f91b4e1f189f4868b16242c183448d830ad457640818486028c0408014848f0c041248247002a0a4c0de46399d6627f22fbc1410bed048e0918121002910560818414842f222c10b858d0981029e23d8887075e098a051c0a3014d0b8640c82e10c71176e1cc85da866f1e1412c878683cf0cdc0f346bd84e621f235bc1430b061302355c96b0f820f8c4b442bd8fc227244e283e305791a96471879b04f2214234ec27304da1e8234bc27304da096c3e24691977e34240d18cd28d0f1f4c3ed83af0fb11a161e089e28d0302d4076467f92c23b7c4a045b79e7e1e022c7c87710de0ebc43c457d92c2258c4a7894088cf15f42db858f12790af64e78997138a25243f082bd08cd11be4ab8961075e258a138c46f04e219fc13e8f848cff2dac44f407f817201fa33ec0210079117e543888b08be130a339c529028512fe31a84be8cd3167c70246658d5e2e8a330c5d10b2d196e7b286a88caf00bc09b45478176130a0e4c529039113d62a384f48c7f241c3d6827910c118d623a84a68a8f151c47782670f4118c611b837d046515864928903129e249a131c78d1102098c44a43538ac2152c4b982670fa9049e0ab812d024e04dc1a945038a9e140a316caff0efd187668f872b18dd0aae412884f055620ba309c849108a0f8c3be42b7900a217c43282b710a9183e26783a48c1734745e481a319b1180e0c684868bfb0d2c0178300870b17f43018c7d070a2e5a301c38107062e7a2fecb9918ee0e2c64545f7827a049a2f0c3a90d0105de010817683870fb40e1441f883e1b4a2eec5cd102d10b62e9842c822f09e408b45c1805a184a2dec2c1126512c62e28d80827f0fa409f40bb896202ea215c0210d49072633c81c88823104421588488b7334545e0837f1a2516d66b1818d1eed16ce0fc81fb183512be444891a84f709ec257454f92de153a2d8c273128916ae13682730fbd164e2c9826f04da1e4a2c9c7bf04f221da2c7c2790f6d1616463889704fa1e3a2bec5b710d515c60098558814f029c00a456d87da019c5b0456191061e3a2a7c7d104c21f1a2a5c27904c21f22215c42b141514be2e18b3c87af036c1eb441188a638fc0b143299ee21ebc7c2890885630ca4012407d856201f215bc2b70821141e28388e889e314bc482433798160cdc278453184660b3c0ea452d8a5a1e821a9c10106a5071616d81c505ad0f7e1ee8e2d07bd142616d82d71e66090c04c43df8a120f7c29887aa8a8f09e4130879c8a6b09e421d453187be0f9c496452f9ede24d210ec15700e201cc10e452d8f620b0c3bb4353978e03fc1a942998532042a1efc50907be0fb43d441918322065c0ca8c3e83232cac0c88b3a8a332c745fa819317c90b9e2e482e68a131e8c48983e31221141e47188ed1e762042280cc4116b109ee13d890904f21eba13dc27b04fe1e8227bc03b161513d642b878104c6214a279c19703222d02276cb07035e2d1a274cd0118ca06cc5e044e78282021c06c44e19772317c0d78cce89bf201c26f8bb1035a2e7226fc1b103663132259cd01178206c466a449b846a38f40ea448f8b823592242c7f70ff2106c3ff447b8f26226c131888487970f2c44d40df919e1e641f188d880ab015406f4477976a06bc665446f8e9a11bc13682750fb911be237896488e333545c48c6488df09fc13d87b488db33445dd81af18c1119e06885f685fb110445441e385fa078c7ca883c88a30b6416d81c705410cfe1298b7704a90bbe1778c81191e0cfc598444f8686112a226c1f50c51112e24681931e990cee06d833a886f0364142433b81b21132177cf93068e0cec59740898112)) (q (ReplayFast.packedGroup 6 0x54c7288fa2838b07140f3418d920a24c42e681e480fb028405b818d00f907ae27982ac80fb05ec62181eb0a5219e425081bb007200f41e182d700fa34020f5cba706e60cac0db8171038223a40f3cd170382340447188ed0af23b7a0f2c8e90f56241449681fb03fe0b42062c2fd03ce1e6a05bc1e5016e063405084a10e0202fc26980c483cb0dcc05b818d0142186448b80c483a72d146344187899e188a0b8cf330496071205bc0b7014205c40c387bb04f2099c4a2893707c602ac4a1418782e2028405b826d04b609cc3e280ab063105c605b8ba706e605c40c387bf0f821ed413081550f660cac3e182c105d607947c5418784f225020b8c373174e05ec05b80a102de09b412d82730fb21f143ed832b0b560b1c0b880dd07421f4c0e2820482e302dc1368318816f07ac05b87ba81a735bc324867b058216f422a8580816f05c406981eb01420f8c05b850d0e2225044b1895d0a4e128436f803d08fe132c4ab40b781a615042a4836c815702dc3678d630156356c2da8ec3099a0f0c01c417181a607ac0508945030e25b42b586490cf605c44b541878e2614342b286a1007105c62e684fd12da0b042bd859f069d034e0e9817102ba02842508373174e07ac29b82070aee174419585590a36149c35582ff0f7e1b2c36487b50f661ef41108d6f01a6061a17fc5d10ab2149c77a85d10ab2146c5d38373065615dc0ae85370e261c544a28939044205447d180cf030f12b4325863b047e08f40c9818716ca142c2718472840f07ac17f87bf0f821ed43e18155040d07960f2864c85ff02841b981eb12c20f8c4ae89631282245c23f8956857b350c02d8412840f35bc160864d03420796349859f09ae115470241d383d60dcc0e985590a4e1aac01086af0a362e9c05c82070f7e1ed43d987bd08fe034c3dc81e50306352c25d81bc840f07ac1b981d30ab2149c77b41d382f617440e987bf0f821ed46e8847f18ce1ee45bc84c483d707ac01080a1094202fc2668013098102fe2a48541017d07ae0b7817b004231a405084a106e62e9c0ee82bd1ba2319c103803d0656149c18c82b90ca6317c3258dd70c762f8c0f587c91c561fd2103c20717c6375c62f82b9058e1f7a103c1fd040e317a15ec16f00420dcc3ec880105723ac462f864b0c4a06640c1838d037907960cc863d047d07760b781d382f6053c78b80c2814302840e9885f031a10ac42c41d383a602840c6817b05fd074e31580a18956077443881d307be02840ee832f02f60af40f2432f868a1e3a0eec1dd0141074e23380a1814205ec17f81d3082e0f7c19788771dbe21a2197c44902f6090c0e041d19a2e2eb405c81ff0136074404f8c1685ff0f1462140a1865e0bfc050432f8142074c20b817b07d20cbc0b787bf0f6a0fec1db86ac87d305ec1f68067165205bc4b040a1914625243f083df02f605bc0e9814f02de02840bd899b0572375c62f40a182de0f8c0bd80a10a4e15642e88831080a317a050c9d101420ae423f8c5f1386049471b87cb1cd5074e1f481d30952145221bcb63032632b2215c78110c20edc1f68d1487f725ac2b687c085df149c74040bf807a02fc28b41dd82f60bbc0ee846685df0bbc1e284f285df2ccc0ca83c5188907760c682ef03ba2582177c17b02de129c24a82ee87d3074c1efc5410a92112435b8024868b09bc1f6889a83a7074c255432f865e2ca20e9c2bd03a50cbe1a38c6285ff1e3c1f688c285fb0bf4139825b0f390bf63c0825d10a50af61b98242855b0ab459942438c6a13042538493060108d63ca87930f1a1e1c111c15509923e2a103cd110389079e13388de83a7074c25541e596ba31bc0f88c9483c7088c62f41d38c6a2e9c33084c08383319468081fb1a2d0636352869d0b6d049e5888b6903622d32040cb2916ae06cc5824075899e0e7a00acea9002901667d182ed0ec6284a00cc48507c618e200ac311002a020425540158a9a08d400c828301023d0c00a80591dc206e4037c5690655016622480490cc606f200ac08100ea006470d828304ae018c414801505b6071406e82431e420fec73a841703cd005604082ab098a20a403a80191c360a0c047825700de01641978ecd01ba134c6f38b79002a0f2409689e30a760f740c682ff0476078c0e0857c80df020415584c500ea006470d82831e86095c71b806f05fa049c15e8ee0824f380c0e981c103ca1b041ef850680df0a0c29480751c3604b42198f1f1c8a0fec093401980320a040408f4300de08d4103406f805e174416785871dc201bc0de4207898a081c1ca84b50981081e00c80810502081c10d834505b211047698360868b20a424e808f1e8638f47708449037900660408019068a08d62ab8b7080330a0404780751e86006401783e9046a025476d84f7037a03fc77043e98ba2158c095806f004a06f4293829500a90d16040808f00ea3d0c00c84c5068a08d401d809509ee008c080811f00b20ea671b88a8868b020415582811052023c03a8f430416126c0ea82bd164a3b320f1c9c703c6273c2af899685ff243c3158560857b131471b82fd1da6380a155c47d09810a661d482ab131226ca0f3c2bd03ce258433f81dd87da1eea0c6c55505320bfa093cb711e8607742248b250aa612fc09382fc810302041f4818d050a0a1c01084b71da60bd41a2418d8102) (q (ReplayFast.packedGroup 6 0x3c5c37c41c1801e01f402d820303f2053c0e086c503d204d2101c00f00fa2a1c2528f811b62124c09b813483f3003c02d81d703f2130426282f9055620a440f8ed31f0618d425a803900ea080c04f8211040a075405c85bb040e356c203836905321382103c3e302a619b420180b713510816701829f059a0f240a089e309c219b41658612840713141bc83ef07da035209acb3f08aa10dc63340d5978a04d423684890cb219bc733847718a101d6007807d00b60d3402180751e2e005c7438b3f168603520fcc05b17463e9c28785ad0a46149429481f9004219841178221013e12f425b81ff83aa380c0fdc2cd087d07e602d8ba30a4a149c7d3800f07c60a8c16989a90806184c3a5858b044212f419641c19da607020f4c05d036e07060e08bfc83cf1a3406341dd8616011a007c00f0956129424a81dd0d1a0d720eec05b001e222c3f88a8714821a840f284a5092604dc24a821703ba12aa0f2c5830b120ac435441dd86ba063e11b80430d521be44f28dac81cf2c640d88b1c814302845fe40179dce030400b81c9031d003e3fc800f01ce076631a84c081cf01f407382791359003e3fc805b1746149400784a683a3061c1ae81bd00be0cc20e2c68d00ba07060d7830481cf003c50384c11f06039c48b89ed135a13241df40e7896a0c640a88d4b0389003e03e805b174614a400782671301003e02d8ba30a52149c29185ad0a1e039c01086df097a12d4196828d0d1a0c4c11b800f0a61039e287857703ae0f1c0e087530dbe12d40738b6516be2d6c5ac84fb1609039e3a9840301ce061c0e2c4f9099227b20e0c50f008635246ec8661097a0b4c59086de8317142c2358504826b11b43418bc481bf13240d0407d8bd21e3c46188c50316016c03e82ef174501f646181c10f32037c1ae807d062a1e341cd83af099204d42fd8f1708521dd20e0c8c302a63a0446484dd11662bfc40f84c1082e106c21484b5118237b4404418b87da228a05bc2c1016d041e707864c81bf0d3474080c59a22104a050c1b104d101f626e8e8080b7016c03e8329014205b47ad80c48143016c03e83290142037c3c040ab875e0d7418f87a48143016c03e832901420ccc05580df820e016c03e8f5a8157218c428885f02a60fbc2528f811b6212546558d0f015609dc321818a81570e9422b407d81561eec0bd807d00b61d3406f81079b62310a06fc05b0156034e1ff8964815701f402d80ab01a61d3413a880281a702ac03e816f00b63d2c06240ab8156016c13840ab82f601f40b780c50156016c05080d30ff2318c2ef88e107e5034e03e816f018a02ac02d87fc818b05ec63240ab83ba01f602d827100b6028403e896510ee1e0c43481d9027e163c470887280fb01f40bd8c6500b6031405588db0f2a22740e285c705720b9c069864b01be18dc35884fd03ce074410188cd037e358a055c78f00b601f406281e502f602ac06980df09fa079c60b81070381079e0bd81e718c907060a985cb0d6a22fa06fc02118ca07045e081af19aa06e474a834b0601034e63280d303ce305c4f38f1701bd079e0fc85911a01034e6328d1703822eb40ff8c1701a638ba0f2c5cb113e3ce46b783b5075e193c45888bb1ae23c5c6f3880f0dae234a055c893015503160bd8c6511ae1e4c46a889b018a171415c82e702a2340432586b104be22140e888cb0a661b3c0dd830083a30b440ff8e40838b236c0a988dd058e0b2427f8483101a345c20b841b0a2613ac46840df83d2030c60b40c590ee1bb4055cdcf1a2d01f62f4805b80b60284250807d0156031406f88770de21e0c43c8153038a15040e8803d098e1a9c2c78dd283a3071443c87830de2128443d83e110de21a4269831d00721b4443a41c590f21e0c5d3837310ce21a419580b910f60b0418e83e1104e21d443783b506ca21b206fc05b01be03120a1c6bd066d037e3c7826f112d0316055807d014212840bd805b06663194062887710f221a421d858f076a38dc34a834d1a15031663280c50a9217440e08bad05ae034e1488bce818b3194062854106da050c0108012818b2e9c1b981d0815701f4050817b00b60ccc06280ab10ee1e0c43383e301d221cc1d082450b1e0d34598862916dd02ae06f80ab0f0e0964069878481571af413780ab0795037e06f878704b20ae43c2823507423a0206fc3330d7a03a413783cb113a226c1d08245112a0d341d78b6f1702113459840d381563a02062c0c50142016c06f80d3118a225c37a847f0aca22cc353803881a7016c46280df018a01f402d88c909fa034c44b40df80b6230a062c37300fa0284250805b018a1b1c3c187930f2a1e1c2e782b902aa02dc3cc82ef007903161b980a100b6031443b887910d20f8c23f8873122e21ba062c05b018a17441778558818b01f4050805b1186054c4628373112e111415c847f016e037c48b88bc816f35bc32686930c9219ec26b81a108aa389a03ec85d00b702dc02d80c500fa05c634b81710f6a09843d9417184f2099c49b407d8a5202dc0bd805b014203140f58167094206ec03e8373174e0cac0f581b702e2137a0c6c5930b621f62062c17b188631940db8bce80fb152401e836c80b701f4062807d014212840bd80b71886059c0c186c300b60af40dd8017017e345c632818d038a17441068bad0f3623ac47188df11ce) (ReplayFast.packedGroup 6 0x15d2002c4950009001e0d481bc8007017c02d804301420dcc5d380070006008401c80d90666128423e84b5030e06f40c1801702da1a346cd8dbf00ea02e4195820f038e16ec26283791e2e074400f853b056e2dfc004807d0c7d005e02d8003004200e402f804301420dcc06c84b508fa061c5d38017097a0cac27a8d150b72184200bc05b00be010c035809102ae001c0508373037a000c010803901b212d423e8187095a1284262805d06f20c2c00b86f91a7618c418282d909ea0a240d28cd480d7016c021805f000e02841b981bd0006008401c80d9096a11f40c38333174e075c1ae8e9f0122350c6e1814902ae0cac7b68451098a017415b8379072a01ac30e84170c7e09e431684f080bf129424a8f811b6212ac0218003074a09ec1ae8d150d1a017c22b407d84f223d2021c05b0006008401c8f5b0086016c001802100723d6c00382f5037a036423e84b5030e0d746e18d4305d2358c26283791e2e0df429d885d072a105c00f892700fa26b448e827901bd01f657f891a803f007c3d6405d8f5601743d0852d104d01ae632872b1a1501763d58e4f0f59010e30c834d0189007e19987ab0a5a02ac30540098d22115c0cc86270c9a0bb447a8906800f02841b9816901cd000e003868d00fa000c02d89fb01422e9c1b98009003e090c78b8471069a0e7c021805d065614ec0538263110e376c23d405d8206016c001807d000e02841b980090486010c4fd834d073e1284346801f08e23c5c15184c50616005c11a81c504a1010e05083730012090c1a684a106661a3400f84711e2e27ec02f802101b212b403f8b9d166631346448c83191e009c03c837f009e0e5c1b1866b0bd601ac02e8043002d01fe0cb8b11035e2d3202fc1eb1885001e03e800300b6075c0508ba706e6040c0b381b700720364199847d096a017c6df8d9b00ea071c195820f098a049c03f83791e2e0ad468f8d27184a04a424480070d7d017e02d810302ce00e403e800301420dcc06c84b508fa125c0db8ba708e2137c040805f042207e2040c4b5097a165419581cb0a05017e0b380391e2e02841b980d9096a11f424b81b702ce0dcc05b805f01020742081c05b00fa02841b98021037a039e01c84b701b10396132809f8606094a03fc4b3024e0c1413580e10362300a03ec4ab03ce000c6d884a50926085c0b984e8808f134c0de400f82320752005c0070775000e02d80210072011c063804700b6000c01080390016003c05084a106e60a6c25b84b500fa366c03f809f0faa1ffc1608d4b029d027e07480e501ce0c1203fc373174e0cac1a9407d804201f41b9829b096a12dc23e8ba70016003c02d8237045e01fc04f84bd1e2e14e40e882bd11c2071c15a8b2b01d2053a04fc021053612dc04f847d098a0cac0ff866081ab00b4035407f832e0bc40d984ec808f016c001802100721a34004888b150e06042528f8103ca0e4c0c740098d1a028411b804303d1000e005800f00fa016c10b801f01420dcc12181350012000c0b2820f00fd000e001821701420dcc12182a3008e08cc0b580d906ba053c1a9836f06460722004c05b00fa002c09a821701420dcc1218ba7003e366c1088009020604942ca80d50881040e1ca84b5020500262628595098a35dc195854f070a065c1208009035e2c241c08b128007085c050837304860ccc00f853703ae03a4072826702c20c1458f8b19164e06bc244805d0006083c58d4161842e02845d38373048612841f1827904ce058426084b505560be400f8211040a0d746a1853882c319f4195852712e904d603e821700b602841b982430942007c151800b001e27ec1a6839f026a053e3ea87fb04461fba09ac68d07c603a40728267026a0c14591814e826b08440218f17002e3a1c5d58b4312fd002e005802100b602844458f8103ca2a1a050c5410a921032005c05b0042002c01cc4ab0c6a1994260400b801600e402d82370d1a08c4050800f00fa031c0108ba706e6128414d84b70a720084250829b096a12dc23e868d02da060c6df81990656071c31381d10c9a238478b8d6f0fa60ad467f83af0fb503561b082d8816f18c4361400b80b6002c10b801f041e089c1b9824302ca01fe06c847d096a06f403ac4a10d1a05941028dbe8017085c005801f82d20e32005c2170a6e00e4050800f00b6075c69d816106e62f1412183331e2e002c236801f0cb219bc0c5857700e9002e03e8021042e05841b9824301b212d478b80a1001e0d341cf800b167e04d41c9828e80170dcc5d380b700160c2c03f85d1098902de18984bd00e9020612282bc80eb1ffc3ea87fb088a14ec05b40399b36080c6cd80d50042028402d81c1055613044148ed3103e3e0c31a84b5007201d429b81d701022f1423684e11e2e1b7432c866f03160b041658778838300845d185d10a1e19942d685230a4e14a42cb822f096e12d425e83c7013e075459b81fa81ab14dc02d81d7044a08a4108837304860ccc25081c105f20aac26084c51da612d41bc807501a907e61ae82051a850706167822906e6090c2508ba30a461acc5d3832b05a606f4361800b002d02860fc81c1060a1a340b2805b040e028476984b70cca083606384aa840f0704346816500b6085c0b0820f071a0dcc12184a101b211f425a82051b7e06f2102cd6303a107e66cd81c083d3)))) (q (q (ReplayFast.packedGroup 6 0x1ce003809080e315442a1836c807f00fc3c340699b620392018c031035e1fa2029c469034900fe44e889b07c2225201ac8e11d01004603381510b9a126401d4001800200d4679400b870e113a000c0711946001c5aa804d000231740c9802b001633dc19e801119e201b42f185d91b6a2c0467a4011800e2d5467b833d00e2328c0008c5d0022112a01ac0711946001c5aa804d000231740c98cf7006a33c42468343002223fa01ac00b069a2cb2008ccf7070e2eda005cc1119ee01c4651800118ba014c0088cf5000e2d540c9804d001633c401f8bb706fe00d40d78e95199900fe1a68cf5092a2edc1bc8071194601340008c5d032600d40d78ccd02d212dc76981b902d50046039801100160e3c678401180a6001c5aa800b19e20d341878011028d002e0388ca3009a000462e8193182233dc2468343007e185431480e319d2075c67c8557001500d6179803502ba01ec04685ed0bde17cc22385e50c3601a2029ccf300ea33c40408cf306222d5467b833d00e2328c029800118ba304401a8ef11d3902060388ca3000231740c9831116a901d60008c5d182233dc0388ca3066a01d40c9807280eb00d424683070caa187c74e4071892e06ec0b38071001f003c252407180e201ce0038b5480e3125c0dd8063000612940ba813080170a1c1388ce8800305ec5db81d700e6333403a81b119da19c47548b5500e233a4070868d19e2000467d8595161e33dc040834300160352000cea916aa01c467480e102220e2c00085f90cb2168c1998339160633ca03ac07119d23aa46cd8b550006304407082f50f0206546518497094a05d46df8551017101ce25b807319da10040be800d1dc23a84769407380e20a8c6cd823080e305ec10c8ced176e01c40d8813b199901c60bd821919da087c6088bb7021e001c07c881480bf0a1c7b1828480af001c1ed83fc80ab0fb40f0403b84f20bb2014c0d107ce057a00ec27d00bd00562e583af1afa12c2007c0bb0535001e3cf80071d2a131426181810ba219cc0414007862238dc003835b09563d0c2a1800f089204c409b85671151003e003835b03b1001e0078007111612947c08493026e1302003c021011e02f400e800f000e005431a84490d5e04dc2204015811e02f400e800f000e1284220801502e10076007801d00760dac2048b4307aa00a41e9403b803a003c21884c11da61204445863500e601d200ec01d001e10c4047803b098211f42408635012e01cc0388414805312ac52087f1005100ee1c8800e806702ec260402980e60cea00ec00f0862207a007c311072a12d42608311072a003c00a836b096a023c2b38021002e00742e884ab148204d4039853f012e051200ec02100d604742ac40178b4e047a007ce37062222a47a1801d072a12d47628015098204d42508170800f10e400384331c6e0c440478015001e329c00b8d79036e125c0148033087a00ec2fb824b05ae076c5d384a48077048c06288e508de036a019c3951e42040a014c1bb092e059c05f8db0802f0de40148021025a17dc0b08099082e005c6e78a751f0602fa00bc0c5002e09c406984e902d9005e08c8017014611bc0a1402980523c0c29c8efa805300a40de8293115a3b4a014c3731f01003e00a8007011e3aa400780211d520c440478d79036e125c0dd802902e60484049823301421292014c49700ae023c0bb8073094d003e00782d31da6084a007ce3d01f617dc0b08237045a1444277800e800f00540478029006600ec188817d004205fc17a809500e2008c06080fd1af201540de80070a5602140c58ed281fb008407e84b7010a3b4c181818b826e0e5207ec1bd012636c4050822e8183008401d80fd0181025617a8021007605f4047802909563d0c76c80a1012a06f411782951dc105fe010803b011e00a401983111cf605ce1ca82f5096a1304180858d0b0e047e375806a806738dc188808f004214840148033012a040408f88a882e3174437584bd0ae105b668b8d0b18ca3d4460b416b8442128a09dc17b02fa003477082091da63a8409d821482c310f409640a78436029a04dc2e1079a2f4404d40f982ae03e204cc5f70131026e0b0809b10460a9c416409b85660afc4c34009813600240124143981a050a0b2c9ef074e281a0b1c1631371016e782805a82c726941d789ba82c3240440982a911ed03560168e5b01a9053e24f81bd008e3e3a0a4c5ad0b4a1ada0a2ce591b4606ac2b7840e82872504356896082833ddc150407580ea104a08ec0130d5e047209ac4a51b6212440de412b8642183a093c423024d04a62e1899c81af035c3424117829a045a093c151073904962cd85671b223b8208ac429124901d60a080748227039c08a81131715040e0a288a881cf304c68181111771036e06d80e70c19034e06987ba81cf06cc0d68bae81b72e6c62581b118d9031606d80c501ce07dc5f240e783e207bc5f840db83c616cc63481fd17c503160f981ed03ea30a2051c0a3039d02de1a883a88157033c11e40a784160a72043c5a90869020667a8383176d01fe249813680fb171434d83ac80eb021c06d406b814a129202fc4db05bd0176208816280b7230c21d8896808738dc6a18046807312e414b817f0255002614b8008803f161435c87d504fe26c200bc1710286219a001c00316e2117c00140098972) (ReplayFast.packedGroup 6 0x20bc0a589af1362171447d89ad1ea6109c366899f021237a400a89a0804b26bc4a087d5120600dc41780c3136a0b1400082db05aa15a403a89ad0066265c0128fb3076a134c470899f06560c646a089730d9a09747c84025935e26b42e585690ba20b143ea80f7135600e4012832b0a4e25cc18c8dd4807304242b489af098e13442668621133e10c472c800d028100ce0a583ed076e315c3448601112e019c1398680806301d4010803113621f5401989af135a054c481803913423ecc6ed40398faa26b40a98033135e00e4026899f076a384462b404d89a626bc3ea83a5062a01344cb81c3112d013626983a50c460d9c19082208073134c4d68037135e26cc3ea8153105e08ec3458081133e35044d54033935e1f5401989ad0632054c1f6899711c20ba44d08fb31366132401b882f085217ea019c3dd16e100c629b84ab135e171429b87d5006208744d4851d003e11e418a8e371342132403e403191c2001c0bc89af134214dc3ea88fb007226b2015cea3139a3b8c502402782a22ae2009c0c30001003e06885cf07c63ba2000cc23171a000460e8387000e2c741a1800100ae304c58e8c1d0006014c007823917ea05d40dd8070801f065c0ca8be517ea36fc0ba8db103760caa000c311163a004c1a68c1f009e01643468be506ae30945c6802b000239746098c23004227ec2a3803318420a941c98087004e003c24b85188057004c611834d183e0d5c02c8311163a1a344fd814918420a940138519000608ac1de40139846016c7368c2706222c741e28bf5009a1a3428c8b8d00b22f94015838900da179c2f8803100262ffa02dc311163a0f145fa804d0d1a146402c8be50002016c6128e5d18262c0c25585530892025c611405b8d1a2f94000848b06222c741e28bf5009a146402c811b018a1aea02cc31106662c745818c1f067a308a02bcb1d00b230741e28b03183e0ce445180570a31016602c805b00ae2f9202dcc1d066600345ff8f350cba17d40188b8c80b3307402c8c2106f6308a02cc3791aed015e01f817a8093247c3b6404581a20d52020c7fb0fde1f5423f87f8807f00fc0208ea90d1a0832020c281027636fc17a81bc807f155c6d88f81001a06f201dcf43012100e60a98014804f013c013402d82a200ea00dcd6f00b100662298018802f05941da8246801b01d40038013008a3b4c01f82f5008212dc0b4801705021abc02485d10cae15a401c83cf1dc204ec72f800d003632a200bc04504ae3b4c020803f1d2a005c0b484a5095629046d88493092a031c78b802d0cae27ec346853b050a049474f8f630cb6026c30b805a808b005c0014041802e3a5425b803f02d206e40018ed3060217f43578284807f00fc00b8283000500fe74a81691da60d2c68884b702d206e40db809f04aa0a1c2e8832b0ad23b8400d810a802f12dc2618ed31bfe00fc00b81b703720f740b48007094a39cc2558a41092604ac09b83fd0e5a01041428287038e344472b40418d9e099402d403f802e3b4c0dc803707ba12dc0cf81690ba23a546ff86eb0a76088401284950942156c2b483a50312026c01f88271016235407a888e802f01042ab8ed3037206dc00380410262161c00b8ee1001a05f401b83dd096e05a426180d91bfe2c0c29d83a5013606443024041802e368c76981b9096e130c25284ab00fe0c2200bced3037215a409880170ba601aa00bc1b91da615a409880071a223a7c01b853b034e3b4c2b481b703720f7400984b702d2017c03484c3094a39cc00b84ab06a229040358057013e04dc180833302560ff403085bb016e2f641e081bf020a01e402280ad00822cfc374850100f626bc176864b0c021fec512876d03a6019406780cd091223cc38e808880f701ec17681a10c961684264863b0d6214f44be80ab0fe501ee343816300f625dc1d7897080f70aec37940798a76212c4178fa30342192c264863b10861dec379881c80e304c46d840458226039c5e1810f183100de0ab8072802712dc0b484c10b0616240528013094900b64fd81868017205408a892a80032e4c03d800b000e2c9c01b8c2d008a05ec0008c1b000601c4614802d180a06dc5fd8195047101c6029858d0b0e0b4c1678341026201aa029c071150d00b60d881a28003002c0bd8007164e011403d8037185a00b412b82091a9a04ec0008c05051601e40d880530b8101ee0038b27006e30b419983390129011601b8c2d06f20e0c26184b51861002e0038037185a30dc5f8848d164e011460d819700f62e4c005813317f606dc602407b806e02146164045964e00dc6168c37011e12340498bfb0a8e01340c9837911fd00de0038b27006e0ccc1a68c37185e013c022807b01262fec5c98ab70bc61764041407b806e0d5c0038002808b001c01b83570006001c593868d17e2064c0498bfa806f001c5938c37006e30e41a3804517e201ec253844909561e2424a80e91836154c04bce53031100de61b8037012b2c0c61740378236306c01b830d06f2001c593804f067a02546188027172500de0038b27032a00da04ac38f061901ee0038b27032600de1e28bfa804f01ec01380371e89024e0dd84970042003a047c343000e2c9a046c1310092000a042c3871725020e19989fb069a30c46da8c2e8103157420d848e806f197c2ec804f072e00dc18d407582b6)) (q (ReplayFast.packedGroup 6 0x2d40008be305aa0a0c0dc81bb0399003e0018005000e008400785650119003e0058009002a01d4001800f0022012a007c25704da152c13c87f9003a1eea001c0071e2e005400f8005001201d4008801b0c9a1a4c32586b10b9a001c007801700260f740018285074201041f789ed09921352009c015001201d400f80110036192c358864d0d26003c2e68012802f007c2e685df00270eb42d084d4801f005400f800b000a002403a80071412213415f858b13be003c1fe86a900063b7c21d828714060ebc0178d4113e1003e50488e108fe27c2004c00702f200543fd8279000a001c0058021140e35bc3258625001210ec1ee8f4b0806000c0098a0f05d215942e8828312c60294339800e80270bec01b884a801300543fd8279000a002c01080090026100c01b8b528027002c00a8021000a002450782c1140e1fec13c800711c2005c4ee8037004a2d4c1fb85270006009c193802305020b6c6dd80128047001400383f70006283c01b884b0852002c00a82c10ff609e46b7864f0c120084141803f0046045c6de873501e6264c50080a70ae6035c0008029062e0dc2011c005000e0fdc0018015050600fc0eb87fb1306033c01b884b0852002c160827902a21d6c3ab8021015a02cc0578029004601dc018859d0a5d00c66b786490cf6192c31d85cf047e08f40c285d70c6613942bf4029800e0772011c52700460f5c06b83b9024e2802013c3d9027a01ca004ca070ff609e40038009130600a401b802707ba3d2c00182e90505009e3fd80cf04f235bc32586b10c7618042e78027009236ec1748a0d1c92147c54a40298ff6033c5038d6f0c9619dc32785cf0886054416e840313f23b7c0248df7062a38dc4f78399027200dc086884a80131fec13c8a071ade192c35885cf0012146c29485330d5214f450640098ff609e45038d6f0c96189400483dd1e96100c71682e90aca0cac470832508de1334007c42f02de060c0cc40098ff609e45038d6f0c9e35c432586370cee173c76f800913de005c4ee803710960afc36b8a01005200bc2378dbb001e05bc4fc8201037606fc56d40298ace00dc42580071ade192c33b86010c8e1fec1958a0d005227e425e8e9f001a0ddc30181bc8053110c0a882dd01a20fe448a810d0bb500263fd84d311c238dc4fc83150642245401e8a0c800b0054002801100121fec50389cb04f2173c6b783ed00ce192c21d8edf144a18041d583b1015a390c01489ef13ba260c4fc84d31a8214cc500841b083a283c425830102c1002600a80050022002c004825704da152c35c82790f761fe43f083b7003a1ffc0838128803b14a45d18f8907ba077c3e6401182aa05443fc4009800a00547d1864d0d2600243fc87e1076e135a004c015000a002c00489c9002211fc4e0401193923e8c324867b0c9e35c42698011139e00744df83b508b6106421d8417084e271c1ee83eb013a20dc08080d71b82032429385d101610076322800d09a6188c1af8d41138e010c00e8037055d00764e48edf1be20fac037899080230b0436c8e39137e35044e34009802a3e8c32686930c9e35c4002801100aa17740c189ed001a011a002c00b002a056c002825704da152c35c82790f7614a42ea87fb0fc20074018864f0c9a1914349803909a60e8c1fa80b906be38dc231840b093e053c20b8359049a0024127403182523a2c3ff8d870ef9007613c87fb0d721754171814d0efa361c7bf87ff0fca0ecc26b86990cf6107c0ac87f6800b0014018801d02a2053401c877d0d46361c328856b0ffd00767d1864d0d2600e4019801d138200ee2648fa0803b3e8c32686930bba00e432586b10b9a0fd40d089f10b42007429e40398fc217743f740339f461934349864b0c0200cc06f89c08067177401489e880631fec4e581510066192c3008031005227e2019c2e502520afc5078d871095001626983a31c6e0c5400287fb13960544033803313f20fd45068f690b92355417689830c9614cc06e86250336060c023833f1b4500ce0a880d100520f9c2ff86010cea192c2cc83d0800b38dc18a815b09a60e8c1af85cd0062053c01d8da3097600140a882df0c96180433b84ab0baa00cc01c8f7f02b20dd201cc83700522112019c15102b617545b8846307ba105c0758033138a25246fb8def12f6018c68884d88067019c01480ef12ba032c26c8044800b0c540ad87e10fea00143be82bf1bca192c32786770d6219141f287fd0baa2dc423183dd082e37dc3e48529017204bc2ad868f0fed001607f800480630fd4255401d82b60f741f88b1508c2273c20b82c10cd216fa005c0150042249c42e87a70b9a00b413c81510c96193c32686010cce18946b886930016243c01885dd00ce00a402a891b033a248449283f51c6e3dec4948315003a0d2407683b31ea1002e42e800702f2249c2e687a7005a192c33b8279124a00cc01b82c300163b7c4de861911c2242a019c9250f4e00e44708921006604fc4944039924a249c23f891a806717443d384d311c238dc30c8921062a03441e8851b049100c649385cd0f4e00b43278d710c9618040a88279121e00a402a8921124a0fd47bd8051125100967a58b52802b00c40128903006e09c44a087d5105e030c4da82c500020b6c16a80151bfe267c045842d1356108407886070c5e06d444b40158faa) (q (ReplayFast.packedGroup 4 0x117401a88b2800b23143c788c302a2378c3278d7100aa228c32686930b9a00144598f051231001601b8809118623846f38e810dae2302001c8c30f1e054446285cd0aee0b04094864f044635c445986d900aa004c4514001802a002403a800100061fe413c82df0c9a1a4c002803b13d900160038d4b09a60d7c0028f17109100163fc827905be193c3228a0b1bd627fc6a084c48007000400a800b000a002403a80110b9a006400182bf0b16003c009c6490cf6238400b866d015238e46f386d30fed003e00a80090006002c00080190c9a1a4c324867b0c9e35c40078e090ffe27cc13c847e801f0ebc4f982f70b3e3e82001c001002a002c002800900ea004c00780028027000400480050016005400c8075002217344708013002d00662e6802d05d61ffa00bc0070c9e35c422c80171e2e017200bc0371bce00aa009c0370c25000e00b800311c2004c1608ddf104e00642128d410151004e3ff866d0a69000e00982230005005e26384d3001e1904009c0370585003e1d78003806e2102000c009000a001c0108003006e003c2b2808d00020ebc00984d31081004e0048003000a001c0108565011a131c00a800b00ea004415f8f8a8003000c002800700421594046802f02f600dc0618015001601d43fc8849031a258435082bf02de) (ReplayFast.packedGroup 1 0x54005800100ea000c4648005057e0a9c404888d001a369a002c8c30f1e054446285cd1bc6193c6b880551146001445583b50bc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19842 : (runProg 6 (evenMask 217) (s19842,get4 s19842 0) p19842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h42 h70 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u116 (R u88 Z2898 88) 116) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s19842 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5051 u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1309,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1309,Z1309⟩,⟨Z2300,Z7072,Z2300,Z2300⟩,Z3434⟩,⟨⟨(R u65 Z237 65),(R Z5239 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1424,(R Z6268 u104 104),Z1424,Z1424⟩,⟨(R u113 Z2536 113),(R Z7258 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3741⟩,⟨⟨(R u79 Z648 79),(R (R Z5365 u86 86) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1733 u42 42),(R Z6715 u70 70),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2986 u42 42),Z7638,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R (R Z4286 u42 42) u86 86) u106 106)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z5634 u42 42) u106 106),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1929,(R Z6868 u104 104),Z1929,Z1929⟩,(R Z3203 u54 54),(R (R (R Z4921 u76 76) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5127 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,Z6008,Z1329,Z1329⟩,⟨Z2357,Z7120,Z2357,Z2357⟩,Z3505⟩,⟨⟨(R u65 Z441 65),(R Z5269 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1499 u95 95),(R Z6424 u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u116 Z2681 116),Z7322,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3831⟩,⟨⟨Z707,(R (R (R Z5397 u42 42) u86 86) u106 106),Z707,Z707⟩,⟨Z1797,(R Z6741 u104 104),Z1797,Z1797⟩,⟨(R u63 Z3037 63),Z7700,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4482⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z2025 u71 71) u104 104),(R Z6916 u70 70),(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,(R u63 Z3241 63),(R (R (R Z4941 u76 76) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5165 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1369,(R Z6088 u70 70),Z1369,Z1369⟩,⟨(R Z2397 u106 106),Z7178,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3591⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5293 u42 42) u84 84) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1515,Z6516,Z1515,Z1515⟩,⟨(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120),Z7361,(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120)⟩,Z3880⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5535 u42 42) u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1829,Z6774,Z1829,Z1829⟩,(R u116 Z3099 116),Z4608⟩,⟨⟨Z1236,(R (R Z5761 u42 42) u106 106),Z1236,Z1236⟩,⟨Z2122,(R Z6977 u70 70),Z2122,Z2122⟩,(R u63 Z3267 63),(R (R Z4976 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R (R Z5205 u84 84) u86 86) u120 120),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1399,Z6172,Z1399,Z1399⟩,⟨(R Z2502 u104 104),Z7228,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3647⟩,⟨⟨Z579,(R Z5328 u86 86),Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6608,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2920 49),Z7452,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4142⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5568 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,Z6824,Z1873,Z1873⟩,(R u63 Z3140 63),(R (R Z4672 u42 42) u106 106)⟩,⟨⟨Z1293,(R (R Z5801 u42 42) u106 106),Z1293,Z1293⟩,⟨Z2248,Z7040,Z2248,Z2248⟩,Z3328,(R (R (R Z5014 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1316,(R (R Z5848 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2326,Z7097,Z2326,Z2326⟩,Z3456⟩,⟨⟨Z255,(R Z5245 u84 84),Z255,Z255⟩,⟨Z1447,Z6292,Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z7267,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3760⟩,⟨⟨(R u79 Z660 79),(R (R Z5371 u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u42 42),(R Z6721 u70 70),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2990 u42 42),(R Z7645 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5656 u42 42) u96 96) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1939,(R Z6885 u70 70),Z1939,Z1939⟩,(R u118 Z3214 118),(R (R Z4927 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5135 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1333,(R Z6032 u70 70),Z1333,Z1333⟩,⟨Z2364,Z7127,Z2364,Z2364⟩,Z3517⟩,⟨⟨(R u65 Z450 65),(R Z5277 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,Z6448,Z1503,Z1503⟩,⟨(R u116 (R (R Z2697 u84 84) u114 114) 116),(R Z7336 u104 104),(R u116 (R (R Z2697 u84 84) u114 114) 116),(R u116 (R (R Z2697 u84 84) u114 114) 116)⟩,Z3848⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5401 u42 42) u86 86) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1812,Z6752,Z1812,Z1812⟩,⟨(R u127 Z3051 127),Z7743,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4522 u96 96)⟩,⟨⟨(R u87 Z1065 87),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2033,(R Z6923 u70 70),Z2033,Z2033⟩,(R u127 Z3250 127),(R (R Z4946 u76 76) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5174 u42 42) u106 106),Z88,Z88⟩,⟨Z1377,Z6112,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7192,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3615⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z5297 u42 42) u84 84) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1519,Z6540,Z1519,Z1519⟩,⟨(R u63 Z2814 63),Z7394,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4066 u76 76)⟩,⟨⟨Z758,(R (R Z5544 u42 42) u106 106),Z758,Z758⟩,⟨(R Z1842 u52 52),Z6783,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z3108 116),Z4636⟩,⟨⟨Z1264,(R (R Z5770 u42 42) u106 106),Z1264,Z1264⟩,⟨(R Z2134 u106 106),(R (R Z6985 u70 70) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3271 63),(R (R (R Z4984 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5224 u84 84) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1403,Z6196,Z1403,Z1403⟩,⟨(R u49 Z2510 49),Z7237,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3661⟩,⟨⟨Z585,(R Z5336 u86 86),Z585,Z585⟩,⟨Z1629,(R Z6632 u104 104),Z1629,Z1629⟩,⟨(R u113 Z2940 113),Z7577,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5574 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z6834,Z1905,Z1905⟩,(R u127 Z3154 127),(R Z4710 u120 120)⟩,⟨⟨Z1297,(R (R Z5817 u42 42) u106 106),Z1297,Z1297⟩,⟨Z2252,Z7044,Z2252,Z2252⟩,Z3357,(R Z5025 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5074 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1320,Z5853,Z1320,Z1320⟩,⟨Z2344,Z7106,Z2344,Z2344⟩,Z3467⟩,⟨⟨(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104),(R (R Z5258 u84 84) u96 96),(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104),(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104)⟩,⟨Z1478,Z6328,Z1478,Z1478⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7277 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3764⟩,⟨⟨Z689,(R Z5376 u86 86),Z689,Z689⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6726 u70 70),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7660 u104 104),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,(R (R Z4394 u42 42) u106 106)⟩,⟨⟨Z972,(R (R Z5665 u42 42) u106 106),Z972,Z972⟩,⟨(R u118 Z1958 118),(R Z6896 u70 70),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u118 Z3221 118),(R (R Z4931 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5144 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1337,(R Z6052 u70 70),Z1337,Z1337⟩,⟨Z2382,Z7151,Z2382,Z2382⟩,Z3553⟩,⟨⟨Z462,(R Z5283 u84 84),Z462,Z462⟩,⟨Z1507,Z6464,Z1507,Z1507⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7343,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3860⟩,⟨⟨(R u15 Z726 15),(R (R Z5412 u86 86) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R Z6757 u104 104),Z1817,Z1817⟩,⟨(R u127 Z3062 127),Z7759,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4534 u96 96)⟩,⟨⟨Z1084,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1084,Z1084⟩,⟨Z2041,(R Z6941 u70 70),Z2041,Z2041⟩,(R u127 Z3255 127),(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5194 u84 84) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1390 u95 95),Z6132,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7215,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3619⟩,⟨⟨(R u15 Z519 15),(R (R Z5304 u84 84) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,Z6568,Z1536,Z1536⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7424,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,(R Z4090 u76 76)⟩,⟨⟨(R u15 Z764 15),Z5551,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u116 Z1852 116),Z6792,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z3114 116),(R (R Z4656 u42 42) u106 106)⟩,⟨⟨Z1285,(R Z5776 u120 120),Z1285,Z1285⟩,⟨Z2214,(R Z7000 u70 70),Z2214,Z2214⟩,(R u127 Z3291 127),(R (R Z5003 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1407,Z6212,Z1407,Z1407⟩,⟨(R u49 Z2518 49),Z7244,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3703⟩,⟨⟨Z591,(R (R (R Z5345 u42 42) u86 86) u106 106),Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6656,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2952 113),Z7596,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4198 u84 84)⟩,⟨⟨Z877,(R Z5600 u96 96),Z877,Z877⟩,⟨Z1918,Z6843,Z1918,Z1918⟩,(R u127 Z3165 127),Z4718⟩,⟨⟨Z1301,(R (R Z5821 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2262,Z7052,Z2262,Z2262⟩,Z3375,(R (R Z5033 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5085 u86 86) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1325,Z5968,Z1325,Z1325⟩,⟨Z2350,Z7114,Z2350,Z2350⟩,Z3493⟩,⟨⟨(R u1 Z426 1),(R (R Z5262 u84 84) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,Z6404,Z1492,Z1492⟩,⟨(R u113 Z2632 113),Z7295,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3827⟩,⟨⟨Z695,(R (R Z5387 u86 86) u120 120),Z695,Z695⟩,⟨Z1787,Z6733,Z1787,Z1787⟩,⟨(R (R Z3017 u106 106) u114 114),Z7684,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩,(R Z4426 u96 96)⟩,⟨⟨(R (R Z992 u24 24) u52 52),(R Z5711 u96 96),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1984,(R Z6909 u70 70),Z1984,Z1984⟩,(R u63 Z3233 63),(R (R Z4936 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5152,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R Z6072 u70 70),Z1341,Z1341⟩,⟨Z2389,Z7166,Z2389,Z2389⟩,Z3572⟩,⟨⟨(R Z483 u42 42),(R (R Z5289 u84 84) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1511,Z6480,Z1511,Z1511⟩,⟨(R u113 Z2744 113),(R Z7355 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3866⟩,⟨⟨(R u15 Z741 15),Z5517,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1822,Z6764,Z1822,Z1822⟩,Z3094,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u88 (R u87 Z1159 87) 88),(R Z5748 u96 96),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z2083,(R Z6971 u70 70),Z2083,Z2083⟩,(R u127 (R Z3263 u95 95) 127),(R Z4971 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5198 u84 84) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1395,Z6148,Z1395,Z1395⟩,⟨Z2477,(R Z7220 u104 104),Z2477,Z2477⟩,Z3637⟩,⟨⟨(R u79 Z555 79),(R Z5309 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6584,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7437 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u79 Z788 79),Z5562,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u116 Z1860 116),Z6819,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3120,(R (R (R Z4662 u42 42) u106 106) u120 120)⟩,⟨⟨Z1289,(R (R Z5797 u42 42) u106 106),Z1289,Z1289⟩,⟨Z2240,(R (R Z7021 u70 70) u104 104),Z2240,Z2240⟩,Z3318,(R (R Z5008 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5232 u84 84) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1411,Z6244,Z1411,Z1411⟩,⟨(R u113 Z2532 113),(R Z7250 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3729⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5356 u42 42) u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6688,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2958 113),Z7626,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨Z889,(R Z5606 u96 96),Z889,Z889⟩,⟨Z1924,Z6858,Z1924,Z1924⟩,Z3196,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1305,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1305,Z1305⟩,⟨Z2285,Z7063,Z2285,Z2285⟩,Z3417,(R (R (R Z5038 u42 42) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5054 u76 76) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1311,(R (R Z5845 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2317,Z7077,Z2317,Z2317⟩,Z3437⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6272,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2537 113),Z7260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3756⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1734 u42 42),(R Z6716 u70 70),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2987,Z7639,Z2987,Z2987⟩,(R (R (R Z4288 u42 42) u86 86) u106 106)⟩,⟨⟨Z917,(R (R (R Z5635 u42 42) u106 106) u120 120),Z917,Z917⟩,⟨Z1931,Z6877,Z1931,Z1931⟩,(R u118 Z3208 118),(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5130,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1330,Z6012,Z1330,Z1330⟩,⟨Z2358,(R Z7121 u104 104),Z2358,Z2358⟩,Z3506⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z6428,Z1500,Z1500⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),Z7331,(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩,Z3832⟩,⟨⟨Z713,(R (R (R Z5398 u42 42) u86 86) u106 106),Z713,Z713⟩,⟨Z1798,Z6743,Z1798,Z1798⟩,⟨(R u127 Z3045 127),Z7707,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4488 u42 42) u106 106)⟩,⟨⟨(R Z1046 u23 23),(R Z5727 u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z6917 u70 70),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,(R u63 Z3247 63),(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5170,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1370,(R Z6100 u70 70),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7181 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3596⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5294 u42 42) u84 84) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1516,Z6520,Z1516,Z1516⟩,⟨(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),Z7365,(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120)⟩,Z3881⟩,⟨⟨(R u79 Z750 79),(R Z5536 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1831,Z6778,Z1831,Z1831⟩,(R u116 Z3105 116),(R (R Z4622 u42 42) u106 106)⟩,⟨⟨Z1259,Z5762,Z1259,Z1259⟩,⟨(R Z2130 u106 106),(R Z6978 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3268 63),(R Z4978 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5206 u84 84) u86 86),Z141,Z141⟩,⟨Z1400,Z6184,Z1400,Z1400⟩,⟨(R Z2504 u104 104),(R Z7231 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3649⟩,⟨⟨Z580,(R (R Z5329 u86 86) u96 96),Z580,Z580⟩,⟨Z1618,Z6612,Z1618,Z1618⟩,⟨(R u49 Z2921 49),Z7482,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5569 u42 42) u106 106) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z6825,Z1894,Z1894⟩,(R u127 Z3151 127),Z4678⟩,⟨⟨Z1294,Z5803,Z1294,Z1294⟩,⟨Z2249,Z7041,Z2249,Z2249⟩,Z3351,(R Z5021 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5069 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1317,(R (R Z5849 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2329,Z7098,Z2329,Z2329⟩,Z3458⟩,⟨⟨Z267,(R Z5250 u84 84),Z267,Z267⟩,⟨Z1452,Z6300,Z1452,Z1452⟩,⟨(R u49 Z2550 49),Z7268,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3761⟩,⟨⟨Z671,(R (R Z5372 u86 86) u96 96),Z671,Z671⟩,⟨Z1751,(R Z6722 u70 70),Z1751,Z1751⟩,⟨(R Z2991 u42 42),Z7647,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4370⟩,⟨⟨Z941,(R Z5659 u96 96),Z941,Z941⟩,⟨Z1942,(R Z6889 u70 70),Z1942,Z1942⟩,(R u118 Z3217 118),(R (R Z4928 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5137,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1334,(R Z6036 u70 70),Z1334,Z1334⟩,⟨Z2368,Z7133,Z2368,Z2368⟩,Z3524⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,Z6452,Z1504,Z1504⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),Z7338,(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120)⟩,Z3849⟩,⟨⟨(R Z721 u70 70),(R (R (R Z5402 u42 42) u86 86) u106 106),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1813,Z6753,Z1813,Z1813⟩,⟨(R u127 Z3056 127),(R Z7749 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4524 u96 96)⟩,⟨⟨(R Z1074 u86 86),(R (R (R Z5733 u42 42) u96 96) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2035,(R Z6927 u70 70),Z2035,Z2035⟩,(R u127 Z3251 127),(R (R Z4948 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1381,Z6120,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7195 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3616⟩,⟨⟨Z512,(R Z5299 u84 84),Z512,Z512⟩,⟨Z1520,(R Z6544 u104 104),Z1520,Z1520⟩,⟨(R u127 Z2846 127),Z7411,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4067 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5547,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1843 u52 52),Z6785,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z3111 116),(R (R Z4650 u42 42) u106 106)⟩,⟨⟨Z1268,(R (R (R Z5771 u42 42) u106 106) u120 120),Z1268,Z1268⟩,⟨Z2135,(R Z6987 u70 70),Z2135,Z2135⟩,(R u63 Z3272 63),(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5225 u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1404,Z6200,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z7238,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3670⟩,⟨⟨Z588,(R (R Z5337 u86 86) u120 120),Z588,Z588⟩,⟨(R Z1630 u24 24),(R Z6636 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2943 113),Z7578,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4174⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5581 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z6838,Z1906,Z1906⟩,(R u127 Z3162 127),(R Z4712 u120 120)⟩,⟨⟨Z1298,(R (R Z5818 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2259,Z7045,Z2259,Z2259⟩,Z3359,(R (R Z5026 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5080 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,(R Z5869 u120 120),Z1322,Z1322⟩,⟨Z2345,Z7107,Z2345,Z2345⟩,Z3488⟩,⟨⟨Z406,(R (R Z5259 u84 84) u96 96),Z406,Z406⟩,⟨Z1481,Z6332,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7283,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3771⟩,⟨⟨Z690,(R Z5378 u86 86),Z690,Z690⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6727 u70 70),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z3013 u114 114),Z7662,(R Z3013 u114 114),(R Z3013 u114 114)⟩,Z4406⟩,⟨⟨Z973,(R (R (R Z5690 u42 42) u106 106) u120 120),Z973,Z973⟩,⟨(R u118 Z1967 118),(R Z6900 u70 70),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3222,(R (R Z4933 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5145 u96 96) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1338,(R Z6056 u70 70),Z1338,Z1338⟩,⟨Z2383,(R Z7153 u104 104),Z2383,Z2383⟩,Z3559⟩,⟨⟨Z470,(R (R (R Z5285 u42 42) u84 84) u106 106),Z470,Z470⟩,⟨Z1508,(R Z6468 u104 104),Z1508,Z1508⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7348,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3861⟩,⟨⟨(R u15 Z727 15),(R Z5413 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,Z6759,Z1818,Z1818⟩,⟨(R u127 Z3063 127),Z7808,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4538 u96 96)⟩,⟨⟨Z1093,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1093,Z1093⟩,⟨Z2042,(R Z6945 u70 70),Z2042,Z2042⟩,(R u127 Z3257 127),(R Z4966 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5195 u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1392 u95 95),Z6136,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,Z7216,Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u15 Z531 15),(R Z5305 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1545,Z6572,Z1545,Z1545⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7427 u104 104),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,(R (R (R Z4096 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z765 15),Z5555,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1853,Z6808,Z1853,Z1853⟩,(R u116 Z3115 116),(R (R Z4658 u42 42) u106 106)⟩,⟨⟨Z1286,Z5779,Z1286,Z1286⟩,⟨Z2236,(R Z7008 u70 70),Z2236,Z2236⟩,(R u127 Z3293 127),(R (R Z5004 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5229 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1408,Z6216,Z1408,Z1408⟩,⟨(R u49 Z2524 49),Z7247,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3704⟩,⟨⟨Z618,(R (R Z5349 u86 86) u120 120),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6660,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2953 113),Z7604,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨Z885,(R (R (R Z5601 u42 42) u96 96) u106 106),Z885,Z885⟩,⟨Z1919,Z6844,Z1919,Z1919⟩,(R u127 Z3166 127),(R Z4724 u120 120)⟩,⟨⟨Z1302,(R (R Z5822 u42 42) u106 106),Z1302,Z1302⟩,⟨(R Z2263 u42 42),Z7053,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3378,(R Z5034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5108 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1326,Z5984,Z1326,Z1326⟩,⟨Z2351,Z7117,Z2351,Z2351⟩,Z3495⟩,⟨⟨(R u65 Z434 65),(R (R Z5264 u84 84) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1495 u95 95),Z6408,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2633 113),Z7297,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3828⟩,⟨⟨Z696,(R (R (R Z5390 u42 42) u86 86) u106 106),Z696,Z696⟩,⟨Z1788,Z6735,Z1788,Z1788⟩,⟨Z3018,Z7689,Z3018,Z3018⟩,(R (R Z4444 u42 42) u106 106)⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z5713 u96 96),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2002,(R (R Z6910 u70 70) u104 104),Z2002,Z2002⟩,(R u63 Z3234 63),(R (R Z4938 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5153,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1343,(R (R Z6076 u70 70) u104 104),Z1343,Z1343⟩,⟨Z2390,Z7169,Z2390,Z2390⟩,Z3575⟩,⟨⟨(R Z484 u42 42),(R Z5290 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1512,Z6492,Z1512,Z1512⟩,⟨(R u113 Z2745 113),Z7356,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3868⟩,⟨⟨(R u79 Z742 79),(R (R Z5525 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1823,Z6768,Z1823,Z1823⟩,(R Z3095 u52 52),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R u88 (R u87 Z1162 87) 88),(R (R Z5750 u96 96) u120 120),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R Z2107 u42 42),(R Z6972 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3264,(R (R (R Z4972 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5200 u84 84) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1396,Z6152,Z1396,Z1396⟩,⟨Z2478,Z7222,Z2478,Z2478⟩,Z3639⟩,⟨⟨(R u79 Z556 79),(R (R Z5310 u84 84) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6588,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7439,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5563 u120 120),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u116 Z1864 116),Z6821,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3124,(R (R (R Z4663 u42 42) u106 106) u120 120)⟩,⟨⟨Z1290,(R (R Z5798 u42 42) u106 106),Z1290,Z1290⟩,⟨Z2241,(R Z7027 u70 70),Z2241,Z2241⟩,Z3323,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5234 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1412,Z6248,Z1412,Z1412⟩,⟨(R u113 Z2533 113),Z7252,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3735⟩,⟨⟨(R u79 Z645 79),(R Z5359 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2961,Z7629,Z2961,Z2961⟩,(R Z4266 u86 86)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R (R Z5610 u42 42) u106 106),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1925,Z6859,Z1925,Z1925⟩,(R Z3199 u54 54),(R Z4913 u76 76)⟩,⟨⟨Z1306,(R (R Z5841 u42 42) u106 106),Z1306,Z1306⟩,⟨(R (R Z2290 u76 76) u106 106),Z7067,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3418,(R (R (R (R Z5039 u42 42) u76 76) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5057 u84 84) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1314,(R (R Z5846 u42 42) u106 106),Z1314,Z1314⟩,⟨Z2318,Z7081,Z2318,Z2318⟩,Z3452⟩,⟨⟨(R u65 Z239 65),(R Z5243 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6276,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z7261,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3758⟩,⟨⟨(R u79 Z658 79),(R (R Z5369 u86 86) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1735,(R Z6719 u70 70),Z1735,Z1735⟩,⟨(R Z2988 u42 42),Z7642,(R Z2988 u42 42),(R Z2988 u42 42)⟩,(R Z4298 u86 86)⟩,⟨⟨Z925,(R (R Z5636 u42 42) u106 106),Z925,Z925⟩,⟨Z1933,Z6880,Z1933,Z1933⟩,(R u118 Z3211 118),(R (R Z4924 u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5131 u42 42) u106 106),Z35,Z35⟩,⟨Z1331,Z6016,Z1331,Z1331⟩,⟨Z2362,Z7123,Z2362,Z2362⟩,Z3510⟩,⟨⟨(R u65 Z447 65),(R Z5273 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,Z6432,Z1501,Z1501⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),Z7332,(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120)⟩,Z3842⟩,⟨⟨Z716,(R (R (R Z5399 u42 42) u86 86) u106 106),Z716,Z716⟩,⟨Z1799,Z6744,Z1799,Z1799⟩,⟨(R u127 Z3049 127),(R Z7713 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4498⟩,⟨⟨Z1048,(R Z5730 u96 96),Z1048,Z1048⟩,⟨(R (R Z2028 u71 71) u104 104),(R Z6920 u70 70),(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,(R u127 Z3248 127),(R (R Z4944 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5172 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,Z6104,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7183,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3613⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R (R Z5295 u42 42) u84 84) u106 106) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1517,Z6532,Z1517,Z1517⟩,⟨(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120),Z7388,(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120)⟩,Z3882⟩,⟨⟨(R u79 Z753 79),(R Z5538 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1833,Z6781,Z1833,Z1833⟩,(R u116 Z3106 116),(R (R Z4624 u42 42) u106 106)⟩,⟨⟨Z1260,(R (R Z5768 u42 42) u106 106),Z1260,Z1260⟩,⟨(R Z2131 u106 106),(R Z6981 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3269 63),(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨Z149,(R (R Z5207 u84 84) u86 86),Z149,Z149⟩,⟨Z1401,Z6188,Z1401,Z1401⟩,⟨(R Z2505 u104 104),Z7233,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3651⟩,⟨⟨Z581,(R (R (R Z5333 u42 42) u86 86) u106 106),Z581,Z581⟩,⟨(R Z1627 u24 24),Z6616,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2930 49),Z7485,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4158⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5570 u42 42) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1899,Z6828,Z1899,Z1899⟩,(R u127 Z3152 127),Z4686⟩,⟨⟨Z1295,Z5805,Z1295,Z1295⟩,⟨Z2250,Z7042,Z2250,Z2250⟩,Z3352,(R (R (R Z5022 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5070 u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1318,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1318,Z1318⟩,⟨Z2338,(R Z7100 u104 104),Z2338,Z2338⟩,Z3460⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5251 u42 42) u84 84) u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1470,Z6308,Z1470,Z1470⟩,⟨(R u49 Z2551 49),Z7271,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3762⟩,⟨⟨Z678,(R Z5374 u86 86),Z678,Z678⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z6723 u70 70),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2992,Z7648,Z2992,Z2992⟩,(R Z4378 u96 96)⟩,⟨⟨(R u87 Z961 87),(R (R Z5660 u96 96) u120 120),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1955,(R Z6890 u70 70),Z1955,Z1955⟩,(R u118 Z3218 118),(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5140 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1335,(R Z6040 u70 70),Z1335,Z1335⟩,⟨Z2377,Z7136,Z2377,Z2377⟩,Z3528⟩,⟨⟨Z459,(R Z5281 u84 84),Z459,Z459⟩,⟨Z1505,Z6456,Z1505,Z1505⟩,⟨Z2700,Z7339,Z2700,Z2700⟩,Z3854⟩,⟨⟨(R Z722 u70 70),(R Z5404 u86 86),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1814,Z6754,Z1814,Z1814⟩,⟨(R u127 Z3057 127),(R Z7750 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4526 u42 42) u96 96) u106 106)⟩,⟨⟨Z1081,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1081,Z1081⟩,⟨Z2036,(R Z6931 u70 70),Z2036,Z2036⟩,(R u127 Z3253 127),(R (R (R Z4949 u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5176 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1388 u95 95),Z6124,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7197,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3617⟩,⟨⟨(R u15 Z513 15),(R (R Z5300 u84 84) u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1532,Z6552,Z1532,Z1532⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7422,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u15 Z761 15),(R Z5548 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u116 Z1847 116),Z6788,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z3112 116),(R (R Z4652 u42 42) u106 106)⟩,⟨⟨Z1274,(R (R Z5772 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2189,(R Z6991 u70 70),Z2189,Z2189⟩,(R u63 Z3273 63),(R (R (R Z4995 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5226 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1405,Z6204,Z1405,Z1405⟩,⟨(R u49 Z2514 49),(R Z7241 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3680⟩,⟨⟨Z589,(R Z5339 u86 86),Z589,Z589⟩,⟨(R Z1631 u24 24),(R Z6640 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2946 113),Z7587,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4176⟩,⟨⟨Z864,Z5583,Z864,Z864⟩,⟨Z1907,Z6840,Z1907,Z1907⟩,(R u127 Z3163 127),Z4714⟩,⟨⟨Z1299,(R (R Z5819 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2260,(R Z7046 u104 104),Z2260,Z2260⟩,Z3372,(R Z5027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1323,Z5960,Z1323,Z1323⟩,⟨Z2347,Z7108,Z2347,Z2347⟩,Z3489⟩,⟨⟨(R u1 Z414 1),(R (R Z5260 u84 84) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z6336,Z1490,Z1490⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7286,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3823⟩,⟨⟨Z691,(R Z5382 u86 86),Z691,Z691⟩,⟨Z1765,(R Z6730 u70 70),Z1765,Z1765⟩,⟨(R (R Z3015 u106 106) u114 114),(R Z7668 u104 104),(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩,Z4407⟩,⟨⟨Z978,(R (R Z5692 u42 42) u106 106),Z978,Z978⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6905 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u118 Z3223 118),(R (R (R Z4934 u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5147 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1339,(R Z6064 u70 70),Z1339,Z1339⟩,⟨Z2384,(R Z7154 u104 104),Z2384,Z2384⟩,Z3560⟩,⟨⟨Z471,(R Z5287 u84 84),Z471,Z471⟩,⟨Z1509,Z6472,Z1509,Z1509⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7352,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3863⟩,⟨⟨(R u15 Z728 15),(R Z5414 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1819,Z6760,Z1819,Z1819⟩,⟨Z3068,(R Z7826 u104 104),Z3068,Z3068⟩,(R Z4540 u96 96)⟩,⟨⟨(R (R Z1102 u24 24) u54 54),(R (R Z5744 u96 96) u120 120),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2044,(R Z6959 u70 70),Z2044,Z2044⟩,(R u127 Z3258 127),(R (R Z4968 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5196 u84 84) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1393 u95 95),Z6140,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2465,Z7217,Z2465,Z2465⟩,Z3632⟩,⟨⟨(R u79 Z550 79),(R (R Z5307 u84 84) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6576 u104 104),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R (R Z2881 u24 24) u52 52) u54 54),Z7429,(R (R (R Z2881 u24 24) u52 52) u54 54),(R (R (R Z2881 u24 24) u52 52) u54 54)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z768 15),(R Z5556 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u116 Z1854 116),Z6817,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3116,(R (R Z4660 u42 42) u106 106)⟩,⟨⟨Z1287,Z5785,Z1287,Z1287⟩,⟨Z2237,(R Z7011 u70 70),Z2237,Z2237⟩,(R u127 Z3296 127),(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5230 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1409,Z6220,Z1409,Z1409⟩,⟨(R u113 Z2530 113),Z7248,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3716⟩,⟨⟨(R u15 Z621 15),(R (R Z5352 u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6672,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2955 113),Z7611,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R (R Z4226 u42 42) u84 84) u106 106)⟩,⟨⟨Z887,(R Z5602 u96 96),Z887,Z887⟩,⟨Z1922,Z6847,Z1922,Z1922⟩,Z3175,(R (R Z4904 u76 76) u84 84)⟩,⟨⟨Z1303,(R (R Z5838 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2274,Z7057,Z2274,Z2274⟩,Z3380,(R (R (R Z5036 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5119,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,Z5996,Z1327,Z1327⟩,⟨Z2352,Z7118,Z2352,Z2352⟩,Z3496⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5265 u84 84) u96 96) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1496 u95 95),Z6416,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2635 113),Z7298,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3829⟩,⟨⟨Z697,(R Z5393 u86 86),Z697,Z697⟩,⟨Z1789,Z6737,Z1789,Z1789⟩,⟨(R u63 Z3024 63),(R Z7690 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4457 u120 120)⟩,⟨⟨(R (R Z996 u24 24) u52 52),(R Z5716 u96 96),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2015,(R Z6912 u70 70),Z2015,Z2015⟩,(R u63 Z3237 63),(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5156,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1364,(R Z6080 u70 70),Z1364,Z1364⟩,⟨Z2394,Z7175,Z2394,Z2394⟩,Z3577⟩,⟨⟨(R Z485 u42 42),(R Z5291 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1513,Z6500,Z1513,Z1513⟩,⟨(R u118 Z2787 118),Z7357,(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3874⟩,⟨⟨(R u79 Z743 79),(R Z5532 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1825,Z6769,Z1825,Z1825⟩,(R Z3096 u52 52),Z4574⟩,⟨⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R Z5751 u96 96) u120 120),(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨(R Z2108 u42 42),(R Z6974 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3265 63),(R Z4973 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1397,Z6156,Z1397,Z1397⟩,⟨Z2479,Z7226,Z2479,Z2479⟩,Z3641⟩,⟨⟨(R u79 Z557 79),(R (R Z5311 u84 84) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6600,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2885 u24 24) u52 52) u54 54),Z7443,(R (R (R Z2885 u24 24) u52 52) u54 54),(R (R (R Z2885 u24 24) u52 52) u54 54)⟩,(R Z4114 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5566 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1866 u104 104),(R Z6822 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u63 Z3127 63),(R (R (R Z4664 u42 42) u106 106) u120 120)⟩,⟨⟨Z1291,(R (R (R Z5799 u42 42) u106 106) u120 120),Z1291,Z1291⟩,⟨Z2242,(R Z7030 u70 70),Z2242,Z2242⟩,Z3324,(R (R Z5010 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5236 u84 84) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,Z6256,Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z7253,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3737⟩,⟨⟨(R u79 Z646 79),(R (R Z5360 u86 86) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6713 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2965,Z7633,Z2965,Z2965⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z5630,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1926,Z6862,Z1926,Z1926⟩,Z3200,(R (R (R Z4914 u42 42) u76 76) u106 106)⟩,⟨⟨Z1307,(R (R Z5842 u42 42) u106 106),Z1307,Z1307⟩,⟨(R (R Z2291 u76 76) u106 106),Z7070,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3420,(R (R (R Z5040 u42 42) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5065 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1315,(R (R (R Z5847 u42 42) u106 106) u120 120),Z1315,Z1315⟩,⟨Z2319,Z7096,Z2319,Z2319⟩,Z3455⟩,⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z5244 u84 84) u120 120),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6280,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R u113 Z2540 113) u114 114),Z7264,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3759⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u42 42),(R Z6720 u70 70),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2989 u42 42),Z7644,(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4300 u86 86)⟩,⟨⟨Z926,(R Z5655 u96 96),Z926,Z926⟩,⟨Z1937,(R Z6884 u70 70),Z1937,Z1937⟩,(R u118 Z3212 118),(R (R (R Z4926 u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5134,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1332,Z6028,Z1332,Z1332⟩,⟨Z2363,Z7124,Z2363,Z2363⟩,Z3512⟩,⟨⟨(R u65 Z449 65),(R (R Z5274 u84 84) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1502,Z6436,Z1502,Z1502⟩,⟨(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),Z7333,(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120)⟩,Z3847⟩,⟨⟨(R Z718 u70 70),(R (R (R (R Z5400 u42 42) u86 86) u106 106) u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1800,Z6747,Z1800,Z1800⟩,⟨(R u127 Z3050 127),Z7726,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4502 u120 120)⟩,⟨⟨(R u87 Z1063 87),(R Z5731 u96 96),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2032,(R Z6922 u70 70),Z2032,Z2032⟩,(R u127 Z3249 127),(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5173 u42 42) u106 106),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1376,Z6108,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7187,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3614⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1518,Z6536,Z1518,Z1518⟩,⟨Z2806,Z7391,Z2806,Z2806⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),Z5543,(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨Z1836,Z6782,Z1836,Z1836⟩,Z3107,Z4634⟩,⟨⟨Z1262,(R (R Z5769 u42 42) u106 106),Z1262,Z1262⟩,⟨(R Z2133 u106 106),(R Z6982 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3270 63),(R Z4982 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z5222 u84 84),Z161,Z161⟩,⟨Z1402,Z6192,Z1402,Z1402⟩,⟨(R u49 Z2509 49),Z7234,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3654⟩,⟨⟨Z583,(R Z5334 u86 86),Z583,Z583⟩,⟨(R Z1628 u24 24),Z6628,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2932 49),Z7573,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4162 u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5573,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,Z6829,Z1900,Z1900⟩,(R u127 Z3153 127),Z4694⟩,⟨⟨Z1296,Z5812,Z1296,Z1296⟩,⟨Z2251,Z7043,Z2251,Z2251⟩,Z3353,(R Z5023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5071 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1319,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1319,Z1319⟩,⟨Z2342,Z7102,Z2342,Z2342⟩,Z3465⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z5254 u84 84),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1471,(R Z6324 u104 104),Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R Z7273 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3763⟩,⟨⟨Z688,(R (R (R Z5375 u42 42) u86 86) u106 106),Z688,Z688⟩,⟨(R Z1760 u106 106),(R (R Z6724 u70 70) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z3004,Z7655,Z3004,Z3004⟩,Z4390⟩,⟨⟨(R Z967 u84 84),(R Z5662 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u118 Z1956 118),(R Z6891 u70 70),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u118 Z3220 118),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1336,(R Z6044 u70 70),Z1336,Z1336⟩,⟨Z2378,Z7144,Z2378,Z2378⟩,Z3531⟩,⟨⟨Z460,(R (R Z5282 u84 84) u120 120),Z460,Z460⟩,⟨Z1506,Z6460,Z1506,Z1506⟩,⟨(R u49 Z2719 49),Z7342,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3858⟩,⟨⟨(R Z723 u70 70),(R Z5406 u86 86),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1815,Z6755,Z1815,Z1815⟩,⟨(R u127 Z3061 127),(R Z7753 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4528 u42 42) u96 96) u106 106)⟩,⟨⟨Z1082,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1082,Z1082⟩,⟨Z2038,(R (R Z6939 u70 70) u104 104),Z2038,Z2038⟩,(R u127 Z3254 127),(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5177 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1389 u95 95),Z6128,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7201,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3618⟩,⟨⟨(R u15 Z518 15),(R Z5302 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1533,Z6556,Z1533,Z1533⟩,⟨(R u127 Z2849 127),Z7423,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R u15 Z762 15),Z5550,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,Z6789,Z1848,Z1848⟩,Z3113,(R (R Z4654 u42 42) u106 106)⟩,⟨⟨Z1282,(R (R Z5773 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2191,(R Z6996 u70 70),Z2191,Z2191⟩,(R u63 Z3274 63),(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨Z165,(R Z5227 u84 84),Z165,Z165⟩,⟨Z1406,(R Z6208 u104 104),Z1406,Z1406⟩,⟨(R u49 Z2515 49),Z7243,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3697⟩,⟨⟨Z590,(R (R Z5341 u86 86) u96 96),Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6652 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2947 113),Z7593,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4178 u120 120)⟩,⟨⟨Z875,(R Z5599 u96 96),Z875,Z875⟩,⟨Z1913,(R Z6841 u104 104),Z1913,Z1913⟩,(R u127 Z3164 127),Z4716⟩,⟨⟨Z1300,(R (R (R Z5820 u42 42) u106 106) u120 120),Z1300,Z1300⟩,⟨Z2261,Z7048,Z2261,Z2261⟩,Z3373,(R (R (R Z5029 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5084 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1324,Z5964,Z1324,Z1324⟩,⟨Z2348,Z7113,Z2348,Z2348⟩,Z3491⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,Z6348,Z1491,Z1491⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7289,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3826⟩,⟨⟨Z694,(R Z5386 u86 86),Z694,Z694⟩,⟨Z1786,Z6731,Z1786,Z1786⟩,⟨(R (R Z3016 u106 106) u114 114),Z7681,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R Z4410 u120 120)⟩,⟨⟨Z984,(R (R (R Z5710 u42 42) u96 96) u106 106),Z984,Z984⟩,⟨Z1978,(R Z6907 u70 70),Z1978,Z1978⟩,Z3226,(R (R Z4935 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5150 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1340,(R Z6068 u70 70),Z1340,Z1340⟩,⟨Z2388,(R Z7157 u104 104),Z2388,Z2388⟩,Z3566⟩,⟨⟨(R Z482 u42 42),(R Z5288 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1510,Z6476,Z1510,Z1510⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7353,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3864⟩,⟨⟨(R u15 Z731 15),(R Z5510 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1820,Z6763,Z1820,Z1820⟩,⟨Z3071,(R Z7829 u104 104),Z3071,Z3071⟩,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u88 (R u87 Z1156 87) 88),(R (R Z5747 u96 96) u120 120),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2047,(R Z6970 u70 70),Z2047,Z2047⟩,(R u127 Z3260 127),(R Z4969 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,(R Z6144 u104 104),Z1394,Z1394⟩,⟨Z2475,Z7218,Z2475,Z2475⟩,Z3633⟩,⟨⟨(R u79 Z551 79),(R Z5308 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6580,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R (R Z2882 u24 24) u52 52) u54 54),Z7433,(R (R (R Z2882 u24 24) u52 52) u54 54),(R (R (R Z2882 u24 24) u52 52) u54 54)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R (R Z5559 u42 42) u106 106),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u116 Z1858 116),Z6818,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z3117 116),(R (R (R Z4661 u42 42) u106 106) u120 120)⟩,⟨⟨Z1288,(R (R Z5796 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2238,(R Z7015 u70 70),Z2238,Z2238⟩,Z3317,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5231 u84 84),Z194,Z194⟩,⟨Z1410,Z6232,Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z7249,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3719⟩,⟨⟨(R u15 Z622 15),(R Z5355 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6676,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2956 113),(R Z7617 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4228 u42 42) u84 84) u106 106)⟩,⟨⟨Z888,(R Z5604 u96 96),Z888,Z888⟩,⟨Z1923,Z6855,Z1923,Z1923⟩,Z3177,(R (R Z4905 u76 76) u86 86)⟩,⟨⟨Z1304,(R (R Z5839 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2276,Z7058,Z2276,Z2276⟩,Z3412,(R (R (R Z5037 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5120 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,(R Z6004 u104 104),Z1328,Z1328⟩,⟨Z2356,Z7119,Z2356,Z2356⟩,Z3498⟩,⟨⟨(R u65 Z440 65),(R (R Z5266 u84 84) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1497 u95 95),Z6420,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2636 113),Z7306,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3830⟩,⟨⟨Z704,(R (R Z5394 u86 86) u120 120),Z704,Z704⟩,⟨Z1796,Z6738,Z1796,Z1796⟩,⟨(R u63 Z3025 63),Z7692,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4470 u96 96)⟩,⟨⟨Z1023,(R (R (R Z5718 u42 42) u96 96) u106 106),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z6913 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3238 63),(R (R Z4940 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5158 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1366,(R Z6084 u70 70),Z1366,Z1366⟩,⟨(R Z2396 u106 106),Z7177,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3589⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1514,Z6512,Z1514,Z1514⟩,⟨(R (R u118 (R Z2800 u114 114) 118) u120 120),Z7358,(R (R u118 (R Z2800 u114 114) 118) u120 120),(R (R u118 (R Z2800 u114 114) 118) u120 120)⟩,Z3875⟩,⟨⟨(R u79 Z746 79),(R Z5533 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1827,(R Z6772 u104 104),Z1827,Z1827⟩,(R Z3097 u52 52),(R (R Z4596 u42 42) u106 106)⟩,⟨⟨Z1235,(R (R Z5754 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2121,(R (R Z6975 u70 70) u104 104),Z2121,Z2121⟩,(R u63 Z3266 63),(R Z4975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5204 u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,Z6168,Z1398,Z1398⟩,⟨(R Z2501 u104 104),Z7227,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3642⟩,⟨⟨(R Z562 u76 76),(R Z5327 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2912,Z7448,Z2912,Z2912⟩,(R Z4126 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5567 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z6823,Z1871,Z1871⟩,(R u63 Z3128 63),(R (R Z4668 u42 42) u106 106)⟩,⟨⟨Z1292,(R (R Z5800 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2247,Z7037,Z2247,Z2247⟩,Z3327,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5238 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1414,Z6264,Z1414,Z1414⟩,⟨(R u113 Z2535 113),Z7256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3739⟩,⟨⟨(R u79 Z647 79),(R Z5362 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z6714 u70 70),Z1712,Z1712⟩,⟨Z2978,(R Z7636 u104 104),Z2978,Z2978⟩,(R Z4282 u86 86)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R (R Z5632 u42 42) u106 106),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1928,(R Z6864 u104 104),Z1928,Z1928⟩,(R Z3201 u54 54),(R Z4917 u76 76)⟩,⟨⟨Z1308,(R (R Z5843 u42 42) u106 106),Z1308,Z1308⟩,⟨(R Z2293 u76 76),Z7071,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3432,(R (R (R Z5041 u42 42) u76 76) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19842 ok19842)
