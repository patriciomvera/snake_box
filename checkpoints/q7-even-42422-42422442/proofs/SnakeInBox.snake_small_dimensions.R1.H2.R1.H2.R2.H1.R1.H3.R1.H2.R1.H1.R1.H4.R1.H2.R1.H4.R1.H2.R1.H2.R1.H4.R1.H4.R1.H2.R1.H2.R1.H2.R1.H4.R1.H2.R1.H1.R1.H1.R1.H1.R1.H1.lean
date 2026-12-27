import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s27016 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 878288798419763216) (lf 155659) (lf 155659)) (node (lf 1288081174635470870) (lf 105563317338136) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581121) (lf 1163278) (lf 1581121) (lf 1581121)) (lf 16040927463)) (node (node (lf 92919001325703) (lf 1008893184392585246) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 1008898686111711262) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044949476249747652) (lf 1949806) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2007221)) (node (node (lf 11745222795) (lf 963877535526600768) (lf 11745222795) (lf 11745222795)) (node (lf 131404458745999) (lf 819749695282135084) (lf 131404458745999) (lf 131404458745999)) (lf 134704470204565) (lf 3162383)) (node (node (lf 117110136348821) (lf 6715389541134645952528) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258023) (lf 12214435894) (lf 65424633258023) (lf 65424633258023)) (lf 12987084341976450695248) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 819744752580083736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 774711505353801756) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 127553281785876) (lf 1630403) (lf 1630403)) (lf 15638257833)) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 98966650126366) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 134151425392676) (lf 59928820162629) (lf 59928820162629)) (lf 16577650871)) (node (node (lf 10035389090457605750796) (lf 622659) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751783081) (lf 117659287601196) (lf 106114751783081) (lf 106114751783081)) (lf 135804116066455) (lf 3359007)) (node (node (lf 84023517546404981246148614) (lf 819734302119346192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 171528109326360) (lf 123158187999296) (lf 171528109326360) (lf 171528109326360)) (lf 843843) (lf 3391835))) (node (node (node (lf 11074117765) (lf 774708756574732316) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 783712102170083356) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 130852890460196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1639370194860933164)) (node (node (lf 81000834017446539126980612) (lf 11678277678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 123155906297886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624729743) (lf 127556503011396) (lf 13624729743) (lf 13624729743)) (lf 140753864851676)) (node (node (lf 936845489248239752) (lf 6715299469142098378768) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282405043) (lf 954858784151928878) (lf 12282405043) (lf 12282405043)) (lf 1810635) (lf 3309867)) (node (node (lf 118209782145159) (lf 7084252369413516525592) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 82472499068936) (lf 4362575901) (lf 4362575901)) (lf 1925283) (lf 3211625))) (node (node (node (lf 10134610055) (lf 1008892084880957468) (lf 10134610055) (lf 10134610055)) (node (lf 127005875314855) (lf 105563585773596) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 140749300564016) (lf 57729259987013) (lf 57729259987013)) (lf 16443662515)) (node (node (lf 25840603766799) (lf 864791188510081078) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060971) (lf 123156577386572) (lf 61026184060971) (lf 61026184060971)) (lf 15101206673) (lf 17248821441)) (node (node (lf 46731190509573) (lf 756691608480759824) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025196665124454420) (lf 8265006135112823734324) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14832803997) (lf 3522875)) (node (node (lf 10268868744) (lf 8264916047727113371672) (lf 10268868744) (lf 10268868744)) (node (lf 4362592303) (lf 96766418878476) (lf 4362592303) (lf 4362592303)) (lf 15638241445) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (node (lf 104464276177038) (lf 1008889885857775640) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115624304816) (lf 7674593210272011567118) (lf 106115624304816) (lf 106115624304816)) (lf 16577847527)) (node (node (lf 110510650499205) (lf 94569275613228) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044931881915957412) (lf 6715389548831227346974) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044949476249731208) (lf 130857453863016) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443547861)) (node (node (lf 11745353871) (lf 12885426211) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 100067101294636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1098995421161226388) (lf 3375377)) (node (node (lf 7822230220957885309074) (lf 94567664025616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 123157516910646) (lf 135801968320663) (lf 135801968320663)) (lf 1585337444088922192) (lf 3539277))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 6420241642551826022428) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 134150351650836) (lf 55531042086981) (lf 55531042086981)) (lf 1049465172316979368)) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 100066161770526) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 107763280150566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896681)) (node (node (lf 97316511015049) (lf 14227767363) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390276241) (lf 7084369475098456277038) (lf 97318390276241) (lf 97318390276241)) (lf 1108003719927611542) (lf 3490079)) (node (node (lf 87421443301511) (lf 7822284257551779889168) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 123158724870216) (lf 516147) (lf 516147)) (lf 942115) (lf 3318163))) (node (node (node (lf 13221798021) (lf 819740898585133084) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 95667980976156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 1359910) (lf 14430052551) (lf 14430052551)) (lf 130307833233580)) (node (node (lf 86321394720901) (lf 878301994975412276) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 963864889532268588) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480043151502) (lf 140750642741316) (lf 999913480043151502) (lf 999913480043151502)) (lf 134156258083004)) (node (node (lf 12013707411) (lf 7895891089861657165840) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 116559910174766) (lf 16308953267) (lf 16308953267)) (lf 122060556353738) (lf 3506477)) (node (node (lf 7896026205551422750854) (lf 6346391613663047041048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 130851011411976) (lf 12953559221) (lf 12953559221)) (lf 1876069) (lf 3244399))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (node (lf 127005875298439) (lf 10469605404) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 130855037943876) (lf 44535120437257) (lf 44535120437257)) (lf 1108019665060905138)) (node (node (lf 9961448981879698046982) (lf 12214255651) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 25841409253391) (lf 15033761888) (lf 25841409253391) (lf 25841409253391)) (lf 14430150867) (lf 3227907)) (node (node (lf 99516071190675) (lf 6715326490739862650896) (lf 99516071190675) (lf 99516071190675)) (node (lf 846776247694688404) (lf 116560312827956) (lf 846776247694688404) (lf 846776247694688404)) (lf 794719) (lf 3473729)) (node (node (lf 1279072875734867988) (lf 7084333434206809341976) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4228309023) (lf 1146892) (lf 4228309023) (lf 4228309023)) (lf 16443547845) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 878287699444989976) (lf 1204359) (lf 1204359)) (node (lf 999903581552427150) (lf 117657945423896) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140750441922736) (lf 135249460641806) (lf 140750441922736) (lf 140750441922736)) (lf 16577781927)) (node (node (lf 92919001391241) (lf 100066833752118) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915941000) (lf 94568603549726) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12175328511995280900106) (lf 134156391448686) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 7986896983)) (node (node (lf 26939175854093) (lf 954873085252239432) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (lf 65426781003799) (lf 3162391)) (node (node (lf 1237015) (lf 783705505100316688) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 963875879145537600) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1153045214564942032) (lf 3473749))) (node (node (node (lf 2483200005) (lf 963877532842246168) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 774704902915325980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 127553416003606) (lf 117111478853765) (lf 117111478853765)) (lf 15906726091)) (node (node (lf 42332338626565) (lf 13087637548) (lf 42332338626565) (lf 42332338626565)) (node (lf 59926672416805) (lf 8265006123018195828766) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 135251071254566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17181884660)) (node (node (lf 114908697043081) (lf 15033720928) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446912544912) (lf 100067235512366) (lf 864788446912544912) (lf 864788446912544912)) (lf 761939) (lf 3227941)) (node (node (lf 118207768879239) (lf 9664299024) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 14362001484) (lf 1548467) (lf 1548467)) (lf 1876163) (lf 3473761))) (node (node (node (lf 2617319431) (lf 878307490923020316) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 7084369465202851627036) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 108863462883376) (lf 118210990497927) (lf 118210990497927)) (lf 1648378493627318318)) (node (node (lf 702640716170477700) (lf 954870335466537012) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739076749) (lf 11678318638) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 130855843250256) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1720445433782452286)) (node (node (lf 945853788350218387) (lf 6346382602065745772560) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3557187605) (lf 7084369478396991160372) (lf 3557187605) (lf 3557187605)) (lf 6510321693) (lf 3178801)) (node (node (lf 1677910025) (lf 7822131139562495524888) (lf 1677910025) (lf 1677910025)) (node (lf 12685058221) (lf 127552476479496) (lf 12685058221) (lf 12685058221)) (lf 7852630117) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 810734798842003486) (lf 40133852209157) (lf 40133852209157)) (node (lf 8486322021408760414342) (lf 117658213859356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 140750776959046) (lf 128106595147973) (lf 128106595147973)) (lf 13724904574675183108148)) (node (node (lf 87420906365063) (lf 900827140743299136) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 8264925065921484406828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14430134419) (lf 3391749)) (node (node (lf 86321931657349) (lf 86871082516496) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 7379562420672666271798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778271) (lf 3195205)) (node (node (lf 121506572181645) (lf 810731500911099928) (lf 121506572181645) (lf 121506572181645)) (node (lf 516127) (lf 140746884644876) (lf 516127) (lf 516127)) (lf 7986815079) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 783709901133471768) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 7084261378811794538524) (lf 352291) (lf 352291)) (node (lf 581699) (lf 96766955749396) (lf 581699) (lf 581699)) (lf 197919140266084)) (node (node (lf 6198790635083801870468) (lf 123156577386563) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7181017131) (lf 95668115193886) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921869) (lf 96768029491236) (lf 44535388921869) (lf 44535388921869)) (lf 16577880279)) (node (node (lf 26939175837705) (lf 116561319460940) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227842879504) (lf 963864884029259820) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 12618104422856248672278) (lf 3440925)) (node (node (lf 47832447000599) (lf 7084360451406527102992) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421721) (lf 8265096213702441074752) (lf 3691421721) (lf 3691421721)) (lf 140752589668560) (lf 3424599))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 94568469331996) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026930679425286276) (lf 96768029491236) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1071986469458493610)) (node (node (lf 24740957888517) (lf 864786796906020910) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403915789) (lf 10603823134) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966988999) (lf 135251742343216) (lf 14966988999) (lf 14966988999)) (lf 17248985325)) (node (node (lf 936828446616682632) (lf 5829855753602429288464) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3691421747) (lf 8265006131814288850990) (lf 3691421747) (lf 3691421747)) (lf 680011) (lf 3211559)) (node (node (lf 118209782145171) (lf 756690509505986584) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 123159664394326) (lf 1466539) (lf 1466539)) (lf 1892547) (lf 3195235))) (node (node (node (lf 4765048839) (lf 954848888547205148) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 100066027552796) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 129754184122416) (lf 127008023044231) (lf 127008023044231)) (lf 7986913395)) (node (node (lf 774704907479523460) (lf 12080930868) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709976289488486540) (lf 12215189558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395921) (lf 134156257230956) (lf 53331750395921) (lf 53331750395921)) (lf 211114890362944)) (node (node (lf 29139004497941) (lf 7084252365015470014480) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 7379562419573154644020) (lf 3557072917) (lf 3557072917)) (lf 15101305045) (lf 3359035)) (node (node (lf 84122707067016) (lf 6420241640352802766872) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548461) (lf 78074720927756) (lf 1548461) (lf 1548461)) (lf 6778560549) (lf 3162487))) (node (node (node (lf 9740205143286557491204) (lf 878307491057238046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318121824393) (lf 810740302507048990) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 130855843250256) (lf 128107132035269) (lf 128107132035269)) (lf 16443662517)) (node (node (lf 10671497359) (lf 954868679756480547) (lf 10671497359) (lf 10671497359)) (node (lf 131404458762415) (lf 810742496027377708) (lf 131404458762415) (lf 131404458762415)) (lf 12544200348022960848916) (lf 3547567)) (node (node (lf 117108257235077) (lf 864783497096069136) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691307031) (lf 8265006136212335362102) (lf 3691307031) (lf 3691307031)) (lf 1827031) (lf 3293511)) (node (node (lf 120958896808076) (lf 7822239225953552613400) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819292335) (lf 129751768203276) (lf 12819292335) (lf 12819292335)) (lf 7449927719) (lf 98966985793588))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810727101253836816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081174635470862) (lf 109961363914776) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8657575999) (lf 130851414065166) (lf 8657575999) (lf 8657575999)) (lf 16577798375)) (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 11275583518) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 1998964) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443547861)) (node (node (lf 96217938911367) (lf 1008911880586788928) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 7822239236948668891180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1098999269653364932) (lf 3211535)) (node (node (lf 117110136283269) (lf 7084324422609508073488) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 7896161326730020814902) (lf 100617327796375) (lf 100617327796375)) (lf 1585320401457348688) (lf 3391821))) (node (node (node (lf 1089541) (lf 878301993096364056) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 963862689703706652) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 130851816718356) (lf 1663171) (lf 1663171)) (lf 15638241481)) (node (node (lf 11476770955) (lf 864785697394393132) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 7084369466302363254814) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 135250937036836) (lf 44535388872717) (lf 44535388872717)) (lf 135805189939383)) (node (node (lf 10035389090457605734408) (lf 1597516) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524493969) (lf 123156845821996) (lf 97318524493969) (lf 97318524493969)) (lf 1108007568553951430) (lf 3408159)) (node (node (lf 87421443301523) (lf 7822239221555506102288) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 13422395464) (lf 516157) (lf 516157)) (lf 942187) (lf 3440987))) (node (node (node (lf 13221601413) (lf 783712100156727324) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 7822203199355556839452) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027664485213765386246) (lf 134151425392676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 13429720636300764741676)) (node (node (lf 86321394720907) (lf 13087653934) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307602444) (lf 783720904437121068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966907023) (lf 129755526299716) (lf 14966907023) (lf 14966907023)) (lf 140753864851644)) (node (node (lf 1543675923) (lf 7084234350616960499728) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1008901980485681198) (lf 12148170899) (lf 12148170899)) (lf 1827027) (lf 3375405)) (node (node (lf 6715326495144419672198) (lf 702645109854011416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 7674521149379438624776) (lf 4094074925) (lf 4094074925)) (lf 1990851) (lf 3309929))) (node (node (node (lf 11208351879) (lf 1008913529384468508) (lf 11208351879) (lf 11208351879)) (node (lf 127004935774343) (lf 109961632350236) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 108864805060676) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275)) (node (node (lf 25840603750411) (lf 954863182198366262) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189316623) (lf 1376332) (lf 26941189316623) (lf 26941189316623)) (lf 123159329702032) (lf 3162371)) (node (node (lf 46732801187861) (lf 6346391609265000529936) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (lf 1810589) (lf 3350935)) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 107761535320076) (lf 4362592287) (lf 4362592287)) (lf 16443613413) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 9664225296) (lf 1335429) (lf 1335429)) (node (lf 122056462221454) (lf 10201169944) (lf 122056462221454) (lf 122056462221454)) (node (lf 1153027620231151792) (lf 91268994875406) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16040911047)) (node (node (lf 92919001325701) (lf 95668787241006) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 774706002426953758) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 130857722298476) (lf 1663051) (lf 1663051)) (lf 16443547829)) (node (node (lf 6420178585566483398790) (lf 12886237248) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 864785691555921964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9003002017000365523092) (lf 3408145)) (node (node (lf 7822230218758660702340) (lf 6641611572038928285712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 7822320312737077985344) (lf 855784546461073558) (lf 855784546461073558)) (lf 1585337444088905808) (lf 3375445))) (node (node (node (lf 1409392645) (lf 83567984533528) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 6641602571436743295004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412128261) (lf 91269531746326) (lf 46734412128261) (lf 46734412128261)) (lf 7449976939)) (node (node (lf 909820592747806859) (lf 1008913530458210348) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941055131661) (lf 7379562407478526738462) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 129753513033766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17249001705)) (node (node (lf 114908697059465) (lf 14228676692) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 7822239238048180518958) (lf 106114751766673) (lf 106114751766673)) (lf 1108007568553853078) (lf 3522847)) (node (node (lf 100615985504407) (lf 105562780467216) (lf 100615985504407) (lf 100615985504407)) (node (lf 417835) (lf 963886874261880908) (lf 417835) (lf 417835)) (lf 106994141370981130044981282) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 878301993364799516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 6715425576528734748700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 130853024677926) (lf 15503794375) (lf 15503794375)) (lf 1957999)) (node (node (lf 95117487743109) (lf 864790095440904244) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 1008900885806055468) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074081079438) (lf 127556637229126) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8658018415)) (node (node (lf 14161191059) (lf 83572547584016) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 8265105211006091182126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810525) (lf 3522861)) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 140746616209416) (lf 12953559213) (lf 12953559213)) (lf 7852597349) (lf 3285391))) (node (node (node (lf 13356032135) (lf 92369916772382) (lf 13356032135) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 8265096193911231774748) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 114362497499206) (lf 57729259970569) (lf 57729259970569)) (lf 2007157)) (node (node (lf 87420906365067) (lf 12215148598) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 783720898263105580) (lf 61026049777679) (lf 61026049777679)) (lf 16309199059) (lf 3260675)) (node (node (lf 117108257235091) (lf 7084261372214724771856) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319574692) (lf 8265105214304626065460) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6510338079) (lf 3506497)) (node (node (lf 1279072875734867980) (lf 783709903146827800) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 516151) (lf 129751768203276) (lf 516151) (lf 516151)) (lf 16443547813) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 107213659242520) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (node (lf 140750441906352) (lf 140747018862606) (lf 140750441906352) (lf 140750441906352)) (lf 15503777959)) (node (node (lf 110511187435657) (lf 107214598897718) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 6641611579735509680158) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 135255903092846) (lf 1925323) (lf 1925323)) (lf 7986798679)) (node (node (lf 44531361898509) (lf 13422362691) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365777) (lf 105564659515436) (lf 26941189365777) (lf 26941189365777)) (lf 65426780905495) (lf 3277079)) (node (node (lf 17044108140563) (lf 7822203192758487072784) (lf 17044108140563) (lf 17044108140563)) (node (lf 1107989974220062870) (lf 1008911876090331200) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123709958095056) (lf 3539285))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 7822194192156302082076) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 130851950936086) (lf 125907571875973) (lf 125907571875973)) (lf 15906726059)) (node (node (lf 24740957921293) (lf 810743601377476654) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 105563719991326) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 140748629475366) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16510779624)) (node (node (lf 114910844559501) (lf 15033172035) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446912512144) (lf 864786791067549742) (lf 864788446912512144) (lf 864788446912512144)) (lf 761931) (lf 3260709)) (node (node (lf 118209782161559) (lf 116557896908816) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 15033172044) (lf 1548459) (lf 1548459)) (lf 1876131) (lf 3490145))) (node (node (node (lf 1543626759) (lf 900827138327379996) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 819740899189112860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 114361021104176) (lf 15503909063) (lf 15503909063)) (lf 16040943791)) (node (node (lf 774698310208405636) (lf 963869282075697204) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 98967321411636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 135253889826896) (lf 1712209) (lf 1712209)) (lf 1720439936224313406)) (node (node (lf 1220629) (lf 6420169578360718196752) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 819754093328646196) (lf 29140480991253) (lf 29140480991253)) (lf 6241820749) (lf 3424565)) (node (node (lf 1677893641) (lf 86871619387416) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 129751499767816) (lf 12685058205) (lf 12685058205)) (lf 7315693637) (lf 3195253))) (node (node (node (lf 40133852274697) (lf 878300893987373086) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 123155772080156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 1704016) (lf 110514274869385) (lf 110514274869385)) (lf 1675403389523623988)) (node (node (lf 96216999387271) (lf 105564055633984) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510351) (lf 95669054717996) (lf 97318524510351) (lf 97318524510351)) (lf 8929188018558074372242) (lf 3449251)) (node (node (lf 99516339658901) (lf 774711504548495376) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319459988) (lf 864791189114060854) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15101321431) (lf 3162439)) (node (node (lf 103364630315148) (lf 98966247473176) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575607) (lf 107761535320076) (lf 12953575607) (lf 12953575607)) (lf 7047274567) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 783715955561054232) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 711654508132024348) (lf 417827) (lf 417827)) (node (lf 614467) (lf 107762072190996) (lf 614467) (lf 614467)) (lf 1621353597059760200)) (node (node (lf 7379382255801213173892) (lf 1376419) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 6715425577628246376478) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 107763145932836) (lf 59928551710789) (lf 59928551710789)) (lf 16577880247)) (node (node (lf 44533509398541) (lf 117653516156995) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526761) (lf 1008900880974053420) (lf 97318524526761) (lf 97318524526761)) (lf 12618104422856248573974) (lf 3473693)) (node (node (lf 47830836371475) (lf 7822230214356251344912) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362526745) (lf 116561118134336) (lf 4362526745) (lf 4362526745)) (lf 140752589652176) (lf 3490135))) (node (node (node (lf 11074084997) (lf 711654507528044572) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 6641611578635998052380) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 114360215797796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941613)) (node (node (lf 42333143932933) (lf 95668450983982) (lf 42333143932933) (lf 42333143932933)) (node (lf 90671650296583557193433100) (lf 8265096195010743402526) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040730823) (lf 108864805060676) (lf 16040730823) (lf 16040730823)) (lf 17248985277)) (node (node (lf 7674638247921714299016) (lf 6346364587667236257808) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3557187603) (lf 105564793733166) (lf 3557187603) (lf 3557187603)) (lf 1558297154291384394) (lf 3260711)) (node (node (lf 100615985488007) (lf 6346382606463792283672) (lf 100615985488007) (lf 100615985488007)) (node (lf 104466222563498) (lf 76974940848136) (lf 104466222563498) (lf 104466222563498)) (lf 1892515) (lf 3309923))) (node (node (node (lf 9597689991) (lf 954870333855924252) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 864776895462899740) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 130853695766576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852679219)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1008911880922333248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 140753327095916) (lf 53331750363153) (lf 53331750363153)) (lf 2105569)) (node (node (lf 46731190542357) (lf 702640711807500304) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171301) (lf 864790089602433076) (lf 7852171301) (lf 7852171301)) (lf 1843421) (lf 3391803)) (node (node (lf 10268885140) (lf 6715389545532692463640) (lf 10268885140) (lf 10268885140)) (node (lf 1548445) (lf 81373255860236) (lf 1548445) (lf 1548445)) (lf 15906709733) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 107212987531294) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289447) (lf 864783498035593246) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 134154378182736) (lf 114912455598217) (lf 114912455598217)) (lf 16443662549)) (node (node (lf 11745239183) (lf 954868679756505152) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 7822230229749414133804) (lf 131403384971407) (lf 131403384971407)) (lf 12544308438262509879316) (lf 3211529)) (node (node (lf 117110136316053) (lf 11275468816) (lf 117110136316053) (lf 117110136316053)) (node (lf 7986405415) (lf 105565330604086) (lf 7986405415) (lf 7986405415)) (lf 14967038111) (lf 3342663)) (node (node (lf 990895282651824268) (lf 100065759117336) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819292319) (lf 140746884644876) (lf 12819292319) (lf 12819292319)) (lf 7986798663) (lf 1335363))))) (node (node (node (node (node (lf 1106053) (lf 878307490117713936) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777367054) (lf 954846689524023320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8657575985) (lf 140747018862606) (lf 8657575985) (lf 8657575985)) (lf 15638257863)) (node (node (lf 110512261111943) (lf 10603749406) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289417) (lf 6420241643651337650206) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044945627757707400) (lf 2015350) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547829)) (node (node (lf 10671480967) (lf 1008911876090257472) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 7896026213243641315372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 990909030104334484) (lf 3244303)) (node (node (lf 6641530511650192507012) (lf 774698305845559312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 116560447045686) (lf 135801968418967) (lf 135801968418967)) (lf 1585337444088922204) (lf 3440973))) (node (node (node (lf 872488965) (lf 864780748853870616) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 1008898685977493532) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 140747421515796) (lf 1728707) (lf 1728707)) (lf 15638241449)) (node (node (lf 13624254603) (lf 94568939356204) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 7822239229252087496734) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 140748495257636) (lf 59928820162573) (lf 59928820162573)) (lf 1112522164304265398)) (node (node (lf 79724190736521) (lf 963886881576763476) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 6715425586424339398702) (lf 106114751783057) (lf 106114751783057)) (lf 999917328870719638) (lf 3440927)) (node (node (lf 100615582834835) (lf 100065222246416) (lf 100615582834835) (lf 100615582834835)) (node (lf 499763) (lf 116561655005256) (lf 499763) (lf 499763)) (lf 876611) (lf 3473755))) (node (node (node (lf 11074183301) (lf 810737553593761820) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 7895990175650529263644) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736542807803314182) (lf 140748495257636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906726061)) (node (node (lf 95117487743115) (lf 819754099167117364) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 864785697729937452) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 130855037943876) (lf 16040648847) (lf 16040648847)) (lf 140753864720572)) (node (node (lf 3422724115) (lf 684626313297985552) (lf 3422724115) (lf 3422724115)) (node (lf 16308936883) (lf 11677564974) (lf 16308936883) (lf 16308936883)) (lf 1827019) (lf 3391789)) (node (node (lf 7895918115861830975622) (lf 7895909108658213191704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 96766150443016) (lf 4094074909) (lf 4094074909)) (lf 1990819) (lf 3244397))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 954848888547278876) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 114362363281476) (lf 57729259986953) (lf 57729259986953)) (lf 16577880243)) (node (node (lf 25840603750407) (lf 954870335600754742) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060967) (lf 14228455508) (lf 61026184060967) (lf 61026184060967)) (lf 1728595) (lf 3195139)) (node (node (lf 46732801122309) (lf 6420178585559972954128) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702322573461) (lf 109963242962996) (lf 134702322573461) (lf 134702322573461)) (lf 1826911) (lf 3375425)) (node (node (lf 1279055281468375052) (lf 6641611576436974796824) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 532543) (lf 108861046964236) (lf 532543) (lf 532543)) (lf 15906676933) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (node (lf 122058542669974) (lf 116558433779736) (lf 122058542669974) (lf 122058542669974)) (node (lf 140750441922748) (lf 96766553096206) (lf 140750441922748) (lf 140750441922748)) (lf 16040911015)) (node (node (lf 110511187370117) (lf 98967322124340) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044928033423917192) (lf 7822194193255813709854) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7181279307) (lf 135255768875116) (lf 7181279307) (lf 7181279307)) (lf 16443416757)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 7822284272944942678060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1098999269653250196) (lf 3457297)) (node (node (lf 7822230220957683957892) (lf 6715398548333900709904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 109964048269376) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 141302345490641) (lf 3391829))) (node (node (node (lf 2483134469) (lf 954852741401444376) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 6715389547731715719196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150469) (lf 107762206408726) (lf 55530505150469) (lf 55530505150469)) (lf 7449960523)) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 864777994974527518) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 130853024677926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17248985321)) (node (node (lf 114910844559503) (lf 14362001475) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751733905) (lf 7896026214343152943150) (lf 106114751733905) (lf 106114751733905)) (lf 9076798001593970114710) (lf 3178789)) (node (node (lf 118208171548823) (lf 109960827043856) (lf 118208171548823) (lf 118208171548823)) (node (lf 1414164371881738282) (lf 1008922871206674508) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1892581) (lf 3408225))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 8264952078723155656732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 140748629475366) (lf 13490512007) (lf 13490512007)) (lf 7449960495)) (node (node (lf 95118293082253) (lf 98961147322420) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 11544100908) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159822) (lf 129755660517446) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1720445434319454302)) (node (node (lf 12013723795) (lf 5829873768000938803216) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 117659421818926) (lf 1482805) (lf 1482805)) (lf 6510321749) (lf 3359023)) (node (node (lf 13745439023113) (lf 6715326495137909162008) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 107761266884616) (lf 12953559197) (lf 12953559197)) (lf 7047258181) (lf 3309935))) (node (node (node (lf 7305658333200028598407) (lf 774708756708950046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 116558702215196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101532530700077023300) (lf 1622086) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1675403390463279156)) (node (node (lf 96216999387275) (lf 12214362166) (lf 96216999387275) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 7822203208151649861676) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 14295916691) (lf 3293443)) (node (node (lf 99516339626131) (lf 711647911062257680) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574676) (lf 117659824472116) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 778327) (lf 3522881)) (node (node (lf 10478164998020038557708) (lf 8264925054926368129048) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4228243487) (lf 130851279847436) (lf 4228243487) (lf 4228243487)) (lf 15369543845) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 774708756306296856) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 6346391615862070296604) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7674521155976508391444) (lf 1597507) (lf 1597507)) (lf 9076870068535266164902)) (node (node (lf 110512261177481) (lf 105564391891008) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154485291) (lf 7822203200455068467230) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 140753461313646) (lf 1663115) (lf 1663115)) (lf 7986667575)) (node (node (lf 26939175854089) (lf 13423370312) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622097) (lf 7822320301741961707564) (lf 35737416622097) (lf 35737416622097)) (lf 12618104422856248672326) (lf 3375389)) (node (node (lf 30238650343447) (lf 95667175669776) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 12885524544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140752589668572) (lf 3359063))) (node (node (node (lf 78582687194285503361908741) (lf 10939990040) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 95119098552453) (lf 7895981168451274506268) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276696404162) (lf 140747555733526) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040943819)) (node (node (lf 42333143965709) (lf 878301994572759086) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124849165) (lf 109961766567966) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027415751) (lf 107763951239216) (lf 14027415751) (lf 14027415751)) (lf 17181884648)) (node (node (lf 114910844559497) (lf 15033983072) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446778294416) (lf 7822284274044454305838) (lf 864788446778294416) (lf 864788446778294416)) (lf 778323) (lf 3309861)) (node (node (lf 100615985488019) (lf 117657408552976) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 117661971955796) (lf 1564851) (lf 1564851)) (lf 1925351) (lf 3514795))) (node (node (node (lf 2617368583) (lf 107212853313564) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 7822239228152575868956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430036103) (lf 1441840) (lf 14430036103) (lf 14430036103)) (lf 16040911023)) (node (node (lf 774704907479523466) (lf 963877534721294388) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 1008905283852566580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 140751448047696) (lf 53331750395977) (lf 53331750395977)) (lf 2105473)) (node (node (lf 29139004465171) (lf 6641530507245635469328) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412517) (lf 8264961099116549947444) (lf 64324987412517) (lf 64324987412517)) (lf 6241820701) (lf 3211577)) (node (node (lf 84122774184073) (lf 783718704340123672) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548469) (lf 130851011411976) (lf 1548469) (lf 1548469)) (lf 7315693605) (lf 3228021))) (node (node (node (lf 9739988966106397196292) (lf 864780749256523806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824421) (lf 774711505488019486) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 127557308317776) (lf 128107132035271) (lf 128107132035271)) (lf 2007283)) (node (node (lf 9731956871) (lf 105558217089088) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221931) (lf 6715425585324827770924) (lf 131403519221931) (lf 131403519221931)) (lf 1744981) (lf 3482023)) (node (node (lf 117108525703317) (lf 783718703803252752) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (lf 1843423) (lf 3211591)) (node (node (lf 120956816359564) (lf 7084369463003828371480) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575599) (lf 114358605185036) (lf 12953575599) (lf 12953575599)) (lf 7047274535) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 810737553325326360) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 8264852999531353325596) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 114359142055956) (lf 680003) (lf 680003)) (lf 1621353597059760200)) (node (node (lf 1006739467) (lf 1597608) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 810734799445983262) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 129753378816036) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975)) (node (node (lf 10035244958226898321416) (lf 123151745384515) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751783085) (lf 11543347244) (lf 106114751783085) (lf 106114751783085)) (lf 118211661586583) (lf 3490077)) (node (node (lf 47830836371463) (lf 98965710602256) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362510361) (lf 8265105220901695832128) (lf 4362510361) (lf 4362510361)) (lf 942181) (lf 3539287))) (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 6715398554930970476572) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 1343524) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 59930162339885)) (node (node (lf 42334217805837) (lf 963877534318641198) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 116558836432926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730767) (lf 114362363281476) (lf 16040730767) (lf 16040730767)) (lf 17248919773)) (node (node (lf 936845489248256140) (lf 6420151563962208682000) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7717953587) (lf 8265042160611307880494) (lf 7717953587) (lf 7717953587)) (lf 1827037) (lf 3326247)) (node (node (lf 118208171532423) (lf 6420169582758764707864) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 78074452492296) (lf 4362575925) (lf 4362575925)) (lf 1990891) (lf 3342691))) (node (node (node (lf 10134560903) (lf 963856087936163868) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 7822284264148849655836) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 134152230699056) (lf 1646665) (lf 1646665)) (lf 16577896691)) (node (node (lf 17043571204107) (lf 13087703092) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709976289488437388) (lf 12886278208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 135255903092846) (lf 15101206729) (lf 15101206729)) (lf 2105537)) (node (node (lf 46732801155093) (lf 7822122127965194256400) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852171285) (lf 7822284277342989189172) (lf 7852171285) (lf 7852171285)) (lf 15101304989) (lf 3473723)) (node (node (lf 84122707067016) (lf 7084324427007554584600) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564735) (lf 90169349013516) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 3277175))) (node (node (node (lf 92918464454791) (lf 954849988058832926) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 92369580556318) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 1900648) (lf 128106595131529) (lf 128106595131529)) (lf 2007269)) (node (node (lf 96217938911371) (lf 954870336271843392) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 98967589650476) (lf 105015105872015) (lf 105015105872015)) (lf 102762974726246480931749908) (lf 3293449)) (node (node (lf 99516339626117) (lf 6420241635954756255760) (lf 99516339626117) (lf 99516339626117)) (node (lf 7986405399) (lf 109963377180726) (lf 7986405399) (lf 7986405399)) (lf 1826975) (lf 3457353)) (node (node (lf 1302559) (lf 864774696439644184) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 96766553096206) (lf 12819226783) (lf 12819226783)) (lf 7986798631) (lf 878285499884830736))))) (node (node (node (node (node (lf 1138821) (lf 9663963152) (lf 1138821) (lf 1138821)) (node (lf 105014031999119) (lf 963853888912982040) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705601584) (lf 90169483231246) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15638257831)) (node (node (lf 84122371432581) (lf 13087522846) (lf 84122371432581) (lf 84122371432581)) (node (lf 792726454291169416) (lf 6641602572536254922782) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1044949476249747592) (lf 2097280) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443416757)) (node (node (lf 11745222791) (lf 1008913531800387648) (lf 11745222791) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 8264961094718503436332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1098999269653364884) (lf 3326223)) (node (node (lf 7822122132367603810436) (lf 7822194185559232315408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 117659958689846) (lf 105015642742935) (lf 105015642742935)) (lf 12987084341976450695248) (lf 3457357))) (node (node (node (lf 2483101701) (lf 878307490654584856) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 11275567132) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 107762072190996) (lf 46734412161093) (lf 46734412161093)) (lf 15638012073)) (node (node (lf 11476787339) (lf 107213927055404) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 8264961087021922041886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 96768163708966) (lf 59928551661581) (lf 59928551661581)) (lf 17249001717)) (node (node (lf 97316511015053) (lf 1008922871206674499) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766697) (lf 98967723868206) (lf 106114751766697) (lf 106114751766697)) (lf 1108007568553951382) (lf 3473695)) (node (node (lf 118207768879251) (lf 864770298393133072) (lf 118207768879251) (lf 118207768879251)) (node (lf 499755) (lf 117661166649416) (lf 499755) (lf 499755)) (lf 942147) (lf 3539291))) (node (node (node (lf 13221666949) (lf 810733699330375708) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 8264925057125391384604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 96768163708966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676909)) (node (node (lf 95118293049483) (lf 819754092724666420) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125901) (lf 94569274900524) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978771065159878) (lf 134153572876356) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 140753327849660)) (node (node (lf 10134659219) (lf 7822104113566684741648) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 7896161322331974303790) (lf 12282388627) (lf 12282388627)) (lf 1728715) (lf 3457325)) (node (node (lf 7896026202252887867526) (lf 85772107743256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 1114120) (lf 4094009373) (lf 4094009373)) (lf 8929278100447367282850) (lf 3211631))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 963856087936237596) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1605700) (lf 57729796874309) (lf 57729796874309)) (lf 16309182643)) (node (node (lf 9961448974183116652550) (lf 1008906378532118582) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060943) (lf 14362673238) (lf 61026184060943) (lf 61026184060943)) (lf 5839167571) (lf 3219847)) (node (node (lf 86321931657363) (lf 6641539514444890226704) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 12080218164) (lf 103915996881045) (lf 103915996881045)) (lf 6510338135) (lf 3408193)) (node (node (lf 1279072873654419468) (lf 6715398552731947221016) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228309039) (lf 114358605185036) (lf 4228309039) (lf 4228309039)) (lf 15906676901) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 734172511369134104) (lf 1138823) (lf 1138823)) (node (lf 122058542669966) (lf 8265105198911463276568) (lf 122058542669966) (lf 122058542669966)) (node (lf 1153027620231151792) (lf 130851414065166) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577781959)) (node (node (lf 110512261111941) (lf 107214464679988) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044931881915957384) (lf 8264916051025648255006) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5167996939) (lf 140753327095916) (lf 5167996939) (lf 5167996939)) (lf 2023543)) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 7896071249239915102252) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 3522833)) (node (node (lf 7822230220957885309060) (lf 7084333429808762830864) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220161174) (lf 954868679756578880) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 141302345474257) (lf 3424597))) (node (node (node (lf 4630618117) (lf 954870333587488792) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 7084324429206577840156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 1228822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040960235)) (node (node (lf 42333143932939) (lf 11543273516) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055082509) (lf 7822284265248361283614) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 134151559610406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140753999134952)) (node (node (lf 97316510998665) (lf 14362894422) (lf 97316510998665) (lf 97316510998665)) (node (lf 797232803100295312) (lf 8264961095818015064110) (lf 797232803100295312) (lf 797232803100295312)) (lf 778333) (lf 3195173)) (node (node (lf 100615582834823) (lf 954842291477512208) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 14227767372) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 3440993))) (node (node (node (lf 1006706695) (lf 864776894858919964) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 107763951239216) (lf 127008023060679) (lf 127008023060679)) (lf 7449927727)) (node (node (lf 95118293049477) (lf 954862087988478004) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 864786797241565230) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978771065127054) (lf 129756331606096) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1720445434319323198)) (node (node (lf 14161207443) (lf 756690508969115664) (lf 14161207443) (lf 14161207443)) (node (lf 3557187621) (lf 123156980039726) (lf 3557187621) (lf 3557187621)) (lf 6510321741) (lf 3457327)) (node (node (lf 1677910037) (lf 7084261376612771282968) (lf 1677910037) (lf 1677910037)) (node (lf 1581245) (lf 108860778528776) (lf 1581245) (lf 1581245)) (lf 7047258149) (lf 3342703))) (node (node (node (lf 1122313) (lf 783715955963707422) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 8265105201110486532124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101424440460528091144) (lf 130855172161606) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1675403390463148084)) (node (node (lf 9731956875) (lf 13087719478) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169894) (lf 7895990184446622285868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 16309215443) (lf 3326211)) (node (node (lf 117108525670547) (lf 7822131135164449013776) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 123157382692916) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6376054815) (lf 3547567)) (node (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 134149814779916) (lf 516143) (lf 516143)) (lf 9003074085041038983332) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 878296495538143256) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 6715326497336932417564) (lf 319523) (lf 319523)) (node (lf 565315) (lf 91269397528596) (lf 565315) (lf 565315)) (lf 1621353597059760200)) (node (node (lf 110512261243017) (lf 123156577386531) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020251147) (lf 8264925058224903012382) (lf 3020251147) (lf 3020251147)) (node (lf 44535388921925) (lf 91270471270436) (lf 44535388921925) (lf 44535388921925)) (lf 13798700558169410289718)) (node (node (lf 44533509398543) (lf 116553870311491) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 109962706092076) (lf 35737416605713) (lf 35737416605713)) (lf 12617996332616565440534) (lf 3391773)) (node (node (lf 47830836387863) (lf 6715425569931664982032) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362526773) (lf 7896161332227578953792) (lf 4362526773) (lf 4362526773)) (lf 1153045214564942032) (lf 3408215))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 8264916049926136627228) (lf 125905692598437) (lf 125905692598437)) (node (lf 954873085387358340) (lf 134150485868566) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040943787)) (node (node (lf 42334217707533) (lf 864786790262095907) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723173) (lf 954849988058906654) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027415695) (lf 134152230699056) (lf 14027415695) (lf 14027415695)) (lf 17181868264)) (node (node (lf 792713258540826760) (lf 5756068777307456864272) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 7896071250339426730030) (lf 1466419) (lf 1466419)) (lf 778315) (lf 3162407)) (node (node (lf 118208171532435) (lf 123154966773776) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 123159530176596) (lf 1564843) (lf 1564843)) (lf 1990887) (lf 3539297))) (node (node (node (lf 4764852231) (lf 954852741669879836) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 127555160834096) (lf 15503777927) (lf 15503777927)) (lf 131407344877742)) (node (node (lf 774704907278172292) (lf 1008905279020490804) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 12080971828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388905489) (lf 9445795929609149972560) (lf 44535388905489) (lf 44535388905489)) (lf 8657838145)) (node (node (lf 46731190509587) (lf 6715317483540607893520) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 100067638165556) (lf 64324987412501) (lf 64324987412501)) (lf 6241755165) (lf 3277113)) (node (node (lf 84122707067016) (lf 11275534360) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 140746616209416) (lf 12684992669) (lf 12684992669)) (lf 7852564517) (lf 3277173))) (node (node (node (lf 9740205138888510980100) (lf 864777994370547742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402149) (lf 783718704742776862) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 129756331606096) (lf 128106595147913) (lf 128106595147913)) (lf 16443662549)) (node (node (lf 96217938927759) (lf 107215269232704) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 7084360466799689891884) (lf 105015240155279) (lf 105015240155279)) (lf 12544308438262509879364) (lf 3514795)) (node (node (lf 99516071190661) (lf 819747500822282256) (lf 99516071190661) (lf 99516071190661)) (node (lf 7986405427) (lf 7896071254737473241142) (lf 7986405427) (lf 7986405427)) (lf 15101321375) (lf 3260743)) (node (node (lf 120958896808084) (lf 819738700165857304) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953575583) (lf 9445669791436188024844) (lf 12953575583) (lf 12953575583)) (lf 7986864231) (lf 3178881)))) (node (node (node (node (lf 1597587) (lf 878300893584719896) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 86871887822876) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1212436) (lf 1614019) (lf 1614019)) (lf 15638257865)) (node (node (lf 2885787659) (lf 783720904101576748) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 8264952079822667284510) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 130852890460196) (lf 59928551710733) (lf 59928551710733)) (lf 16577781943)) (node (node (lf 10035389073414974177288) (lf 1335372) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318524526737) (lf 116559775957036) (lf 97318524526737) (lf 97318524526737)) (lf 135804116164759) (lf 3522845)) (node (node (lf 47832447049751) (lf 7084369458605781860368) (lf 47832447049751) (lf 47832447049751)) (node (lf 171528109342744) (lf 117660629778496) (lf 171528109342744) (lf 171528109342744)) (lf 827459) (lf 3359067))) (node (node (node (lf 10000375941) (lf 107213659275292) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 7084333436405832597532) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 129753378816036) (lf 1630279) (lf 1630279)) (lf 1639370194860933196)) (node (node (lf 81000833945388945089052676) (lf 11677319203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421184014633310388236) (lf 117658348077086) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040681671) (lf 9445669822222513602628) (lf 16040681671) (lf 16040681671)) (lf 17248788669)) (node (node (lf 936845489248256136) (lf 6641512492847125954576) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7717937171) (lf 109962840309806) (lf 7717937171) (lf 7717937171)) (lf 1810643) (lf 3195179)) (node (node (lf 118209782210711) (lf 6715317487938654404632) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 7674512142180183867400) (lf 4362575917) (lf 4362575917)) (lf 1925315) (lf 3178857))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 8265006121918684200988) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 135251742343216) (lf 44535120453701) (lf 44535120453701)) (lf 16443662547)) (node (node (lf 17043571204103) (lf 864791194952532022) (lf 17043571204103) (lf 17043571204103)) (node (lf 1433647) (lf 13423149128) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 140753461313646) (lf 14027399313) (lf 14027399313)) (lf 17248821441)) (node (node (lf 29139004465157) (lf 85771570872336) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325524299797) (lf 7896071253637961613364) (lf 64325524299797) (lf 64325524299797)) (lf 1810645) (lf 3506491)) (node (node (lf 10268885128) (lf 7895981166252251250712) (lf 10268885128) (lf 10268885128)) (node (lf 4362592311) (lf 91268860657676) (lf 4362592311) (lf 4362592311)) (lf 15638241477) (lf 3342711))) (node (node (node (lf 110510650499207) (lf 963857187447791646) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 954855490583167006) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 1933420) (lf 128107132035209) (lf 128107132035209)) (lf 2007253)) (node (node (lf 10671480971) (lf 963875879145463872) (lf 10671480971) (lf 10671480971)) (node (lf 131404458746023) (lf 7084369473998944649260) (lf 131404458746023) (lf 131404458746023)) (lf 12544308438262509764628) (lf 3244301)) (node (node (lf 117108525670533) (lf 6641602564839673528336) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 954863182198439990) (lf 30239992635415) (lf 30239992635415)) (lf 1843297) (lf 3293515)) (node (node (lf 1288081172555022350) (lf 8265006119719660945432) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 864796144030826654) (lf 114358739402766) (lf 864796144030826654) (lf 864796144030826654)) (lf 6912794663) (lf 702640711203520528))))))
set_option maxRecDepth 524288 in
private def p27016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6e3a0829a8dd71cfc14d40358de200d2001c6eb00051ba637480028dc71b8c00146ed8dda000a377c6ef000509ce10f82729b4708746d1422d8baa08b26bcc0591af1354e20f8d529a970fd46a54d498c0e3522153c221054d09be10f826e84db087c136424d843a0932125c21d0495091e10e824684930874124426b843e09aa21bc41f086d10f620f843c88b7108422d434b84460d2a279c42509e510e620f8438886b107c21a45218c1e1482695c06b1a55350620f8d409b4b0ee41db838c8fb300842dc826e888317cc20c8dbf08810b760d1802085af0b5c1d982dc8dcb150426645a98f821efc3f287e30dca1f6400185a90d2d1d5e29e8541099109562f982550eae3692683c5e51bb11dce1fc8d068e7b05340e3471d8e3a0eb43da875e8e6f1eb42c144478ec61cf212ac21708321cdc3b98255088e0dd428781c69bdb18bc6704deb8a8e14b26f4c4f70f1b1eb432fc7e70f19053e32f8549029e13ca6f3c14b0a91379610b82549b1f043c03b438980ce087c1c48d8e9aeb04040104d51842e35d23edc0a50a911ef639e85ab0ec61ef2261c4c30a91148621080690a42116a000c00101cd17f602885fc899f15a46a844cb8996151426747018fc61c023e4c7db0f911d663f587590759371610b8dc49bc7176c6e744438832110a6e3c3d506d1370e1bc8dc69a5301646e18dc68fbf087c69445fd8bfa35fc32c86970fbe1cf2286c6a107211426284853f0a19370e6e1873c9bc31a84294443b883e10ea6efc56103e937762a385450a451c463f187109bb7151c2914dd9883e010c21c4d7f842e35fa6ebc59b1b2d1f7e3b187de8f731f943dc85aa84e3087c1384dd58fc61f626e9c7710b8d374600b80d69aff17f46bf4dcf8c5e19226e6c7170e45372e15283ba8ee3124c31c46fb8df61dc26e4c1ef0319371e10b85ff04a9371617182529b871d8c3bd8d789b8316f432b4dbf8c3a35bc3df4d7585ca094a295c42108e635d2294c5290a8614aa37ec4e90a4d0e4e3d486fc87230e441da83929b7b00dc0928d928e0b1f6c3824713801200140e143738f961c4a0c1c23903060dbe1b983b106dd36ee2b483f11b731b3c6dbccf1040136d62bc84490a4534a60358d289b6706b42bd85269b6305d42b085069b5f15d42cb4dad83a6307a6d5c3e30ad6356a6d4cc1f039e30ba6d3c14703091d1e3e887468153133c26380a902151d2e3b7874a9b4b17cc30e4da38bda09326d0c62f0cad367e07f802084e70fec1fe82729b3b0fe41c545af8b5a16bc32b422d842a00b415c822c9b37051c0c54d9983020db26cbc0a1021536562bc85489b2702840694d91843e363e308827289670fd42594d8d8a7a15042634d8b864e10422cdc57d041916662cd853d0b311d861d6876f0ec1362620f85e9087a158428081f69b0f0b5416e829f01a134b61fe8d2c9b0b02840684d8389d619a23e9c7e50fa53606110829f004135fe1bd82549afb0fd42044d7b8026171a6bcc5ff088b106422242f985f2195a3ebc7cb0fad35de1a083ba8c1b087c30685c68df71f9437d478f8fc21e3a6bac03d087510be20b842e9ae710642204d718e5a35be3f187729adb08541164949929225040cf89389ad7105c2e68467085d35a637f87308b2715d42c9465f8cbe15226b3c29d014e042a5ffcd67023604445ff4d6797b2045c5f34d658d1a1b126b1c147030d35860d680d98af6084206ac0d5000e03626afc4d9024133f61fd8cfc9ab7356c2c2468987d20654100467b8d1219ec2e34d5d8b0e356e20387b30f6a1daa259c29d063a0c22256c4ad0a6612ca6acc54d0b01355e2af867f0d91355628c84138de61c920c7c6c50d8e19742f185c683130624004818e8823104c1d784109aa7011c21b46e780061b9c3724d518b0e353e3688d4d8fd21eaa6a5c31d1a2d35262f082770c51173e2e7822c84f7087c303827b04dd351e1a483ba9a8b108423a860508b5350e1a0838c8eaf1f8c3df44b98f961d5a25ac4b5097214742a44d418bda012421c472f8fca1cba698c0b5016e28e237cc72b0b0e1be43db47219a621c8269fc64b061134f63d585869a77179c3244d39843e09ca69bc14d038534d60a381c29a670a7418d83089a631fac3d5416f82fe05bc0104d2f82d605e40104ce78ac2339a696c57d0212083a695c21f0c2609ca37fc7db0dfd1f163ed87c49a53184c13847958fd61e523cdc7170f591d163f387448f331ed43cd46f38de61e62693c3cd03f13496190840a9a47189c2444d1d8ac63472690c6270d69347e30e87710fca1f0268ec3db03f1346e19084089a330a741824d17879610221cac3951a2b0ee41864d138442088c1dd4d11853a0b6237ac6f50e1a0482687c7670e2f1f9c38b4d0d84660f441694d0b884610942a44d0989ce1462683c3411a0b0a741e883ba9a070f4c0b981f69a0307e40fa83d3031533fe0bd81e099fb06ac1064cfb8e5a1fc63f187368edb1be43b6474f8fe21f443a7474d8fd61d3267cc147004133de274850699eb1d94679c7eb0e4133c63f987298f6a1ca23f4c7eb0fd133be1e4840899db0f4416a4ceb8fd21fac3b246f787c20f04188840701661dac0f586f70e3933a605981eb02421c5c3f3870a99cf05d40fb4ce58aa20f040f44ce38ad60f8c100458b812e07822c4c58b0a5e1622670c493098d) (q (ReplayFast.packedGroup 6 0x17e6340837088cf0b2c75e402f8bf2119c0174f3b8ae2080a309c06b0c251da63a387689e731b74207461b88c217cc30d4f2d83663cb279bc62f1e6b180432b4f338b621922798c6750d893cbe33a86689e5b1a841c74f2b932a26ac6b4c311131103066b480c09e5302f44be4da7808e369a37dc62f0c19050626f8140885f08fc1694077885e1bec03b4f278ad63bea320c7310f8a1902792c60704dd35962af83d51ac93c8e05e81ea9e4305ec0ee4f1f8bca178c2814f1d8442087c1814f1b8aa2393a78ccd1d007e3b4278bc1b7037a008278ac5690aa21d02789c2a306113c461fd857b037e0832787c3fb03560822786c57b035a082a785c57b035a0832784c3fb03760822783c5511de93c162a88ef51e071e6c2c24f018aa23bd43cd85869dff1624090870f8e1e1eda77ec5470a8a149a77dc20305871c842c242bf85860e9c15f4ef98fd233cc1f88ec30406192c77bc0db09a137ae2bc8deb09a136ee34781911b753bd61e380b303d53bce2b086db0cfe3bc61ed86c49ddf139c27d4eaf8ac63aba768c5631da13bb61918ee49dd705cc1b74edd877e0c4476e4ee98bd60932773c5631a053b9612d82869dc714e424b84f8861715e422a84d0860f0c2c1db83069dc315e40d385269dbf05d46ef4ebf87a63afa76ec29505813b6e12c8390840b064406d82049db305d42824ed784b23b566d283049da706c40ef4ed187b607da136c61104d93b3e27881509d9b0fd41974ecb8dba103268dc3f51a353b261e786c69cb7156c1e78e5a9d8f1b842064ec58fbe132a761c3f10ae21b42760c49501553afe0b981f29d7b179c1244eb187ea3ac26e0c5b71b81198e33184f29a7f036c69f4e6d8aba39b275dc3cd1c393ae61e6840c9d6f17ac2f386c89d6b19fc3624eb3879e1b747224eb1864a33ba757c3db0d8d3ab636d85949d570f6c6734ea982a613e2753c6db1d4b1a043624dcf8bc6373a745c4951d153a8e127868f07213a861328d9c9d3f0f943674e9d8aba1b6c72f4e9b865639da74cc3f308113a5e07d83029d2b1e6428c4e938dba3a461e58e7908213a3e1e586dd1cf13a3606580c500413a2e07780aa9d130ca411982869d0f0d041b64e85892e13da21dc5e508753a0e347819107213a0612f838a9cff1b6c7344e7d89da054273dc55d1cbd39e668e8563059a1b1a73bc6dd082139d61198e730d720b52739c23306d5390e1e5831d1c8539c627485249cdf033468e4e6d89c236ba735c6e11cd3156c72f4e678ab638f2732c17b06d9398e03180209cc315743708e5f8aea165272ec6e10b2f15d4270855b0b2d396e37086c69cb30fcc72bc3cf081939561e78e449c730ff471c4e5387e21b3c728ccf10405393e0ac81e89c9b0dc4725c3b905a939261db82d49c8f06040fb4e45864a390e1fa840e9c831a5436745598dc2156271fc3390eb138f62b985949c6738cc2554e3b8786154c05e816303d938e607b87a28ab315642ca4e37865a104271ac0f7061138ce3c3871a8f331e643f94e318d1e1b3a717c0cd03f138b62748e2b8a0e38a628180470f75389e1f98cee9c4b0644711c68f071d178612c8302848f17841234e218aba349a70fc55d03f138761f9840c9abf02dc07083130406357c38687269c1717647054e1b8bc200ec1244e19807e06340f8854899f3018467c461d87261f0c2fa861c9c2f1d6470ac7430581384e2bd820e9adf35bc22146618cc20d2a6e4c03f1b9137f63cb85149b1f010c21b45ed8bda012421e46378c6e0a9a03cc02900f10096012804f1b1d130e13b8dfc898313042614d518bf23542708c35b0bae08ba707c341071d38360a3820c8c27184c1374e0b805a0abc6b6475f8f1e1d7a704c5eb0495381e1a083f9071d381629e85269c0705ec67b4e01834e05426ffc5e1049136562748d949bfb181c2f0827104de092c3b982489bf717b412442538bfe016417282529bf30fec1c74df78cea171a163c3bb058e028e31980a29beb1d1c39f4df38b0a1d043d64df186820da26f7c3491b05370e15285c69b7f150c2a384cc9ad70b9c3284d1f8a0210f2051c0a3054d33a634385028fd71c5c67247bf876607e2222c5f3088a35bc3df861a8c6b152431a86568e0b1c1407347e7807a177c21c47e5879a07da3f1c3f704111f861fd82088fbb0d0c0a847058e0a1ba21cac3f907291f462be820a8c37173430d47cb8c16116a32ec6b70cba1ad23d2c0570f49094e1298d788f77179421c47b5828e1e823d9c5430a8e13223d4c3f907191e9e06180208f4b35e42ff82e304a51e8e2bb820e805f128c01785cd1a3e35aa129c77b088e094a3d0c1c5038e0fec2be820e8f3f184c22d414f9a16053a3b7c3c719d117f61bd85fc8b9f01646e14215842a173a115c215045508c610a8230845f08541174257842e095a129c21704a5094610b82508e571dbc395471f8ede1c7a387c76f0e1d1d8e3da87b28ddf1d8c37747078ec61c1a248c7a909211bb63d486ec8ef31ea43bc47878fa21e1a3bec7d10ef91c363e8870c8ea71f843a947418fce1d02378c7e70de100d63f380348f071f9c3c1475b8fd61d6a3bfc7cb0fb91bae3f286ea8dc71f8c37145ab8f7616aa29dc7a70a751d7e3d1853a8ebb1e9429d475b8f3e14ea3a0c7a10a7512463bf8490875b1d7c1d6473f8eba0eb2378c75b0759) (ReplayFast.packedGroup 6 0xeea137c1ab1e9e0e3c308826f00c6082280dc3d1047e05f41b450158c4e0a32805c6ad05193ec634786d299e30a741818d1901b6192c6788f3a9f2309047254cf199e23b0a740c1bb1d013dae35081bf071d3c4e0c8820c963715847d84abb8ae21a22431c7b30a4909b61368d2b04d6019c294460d9dce18347da860d10c60f541f2810d1636035455d86d51e9235947a68b23126224d453986810a8218ec059900b0e361d1c16082bf052608941b7836b02d205dc1da8d750156008480a8ae89577218c55d4b1b90c60f94789855f16361d9c20386d51e9a2c8c5398b4f0c7602cc7f3900a9e273c4c7a4c3d50daa3a92789c86307ca2aee2038b1b0ecd2a3e3478f7a946f2a3c7ba8aba90c70f041df8a368c1b218c187810d1fb22ba47c88931126a0a7432386451a1a1a047f48e731b0a0ed41a2860d1ed5218e1ea83e50d02218c36a86c514e62ecc29e83c11e8a1c5467987e91e262b042b88bad1e7608045a780db053a1dcc5c4837d15d21b4c739831b0c960ed41844f13926a24c47f48ae91ce62b861da8343148f367c10748638d023fa41ea810d10c60a7457082331ce60c6c1da83451e920b4c323864501a2361400d8f130c1b183418148638d023fa457082331ce60dbc11183b506820d0c0a9817b203a0f9420387650ece33cc38b8a4714d62eb480d886314392b86570901d878229ca570c3e5080e1d9c38b8ae0a03715540f450198d0e05ec1b750178d1e192c3694f9d87a23e741b4501584b602041868de30519404e15287709f973f2c29250118892120a807cfe11e89403611c83689f3708941b54b1b8e8a1c5c1ea8fb5164629cc80580b316361a340bd8f9aa0172c8c7ba8bb69637157c58d4f9b8d920dbc31d8f9aa01305dc1b44b1b878229ac7a28f751635401e1e08f44a00b016c03081d8a007189c35b500185460eea7ffc44909953ff63ef85289ff706c422885289ed70ed41dc8f6a9c4b3dec71282009ff31c5c18b8ff49fef08941b74ff58ece101a7e7c2231f9d34fe7618d3f1e7529be0d68dd090c70f9420387650fd2295c4318e4114de367c6b04ff385420eea7f8c3d104821a141b54bad8ae22eb216ec1a905b93f6e7ed8b4e9fdf0904342836e8deb1bd43934d9f820a367a7f6c4e91b613fae1f682029aeb041c6ba4d0586863412081c6230d0a1aca07ec10301f93fa611f817706dd3f9e76e8b438e8e1c6a523ca471e8a2d0a7f2c23f1b09364e6cb80051b253f8e0b6817d00413f8668784069fbf06ac6e84cf599ea101a6ccc3d31b313f7667a82029fb703845604dff8c4e37fa7ecc315169d3f5e1dc83b31b85021612d808505193f561dc83b306d503f607e8020960f05a40104669868a19a2455c36b06da011412448a9915222ac2e349e1960e0e6c4f04fd397120e6c5094fd1926224d42e34fcf868600827e6ccf304052b2e18b8aca9f97151c2634fc3860a3f0c1844dc39a26370c1dd4fc987c60f7c5534fc7862a0c5c5784fc5808237fa7dfc3e11f7d3f0e03182709f8307e40fb803f1b252ffe5ff8be118a6044c5fe4fbf87be2cba5d6c0e1040529ae5358f4517593ef67ce83709f771f143984ae195c23d145124fb9808610f27dbc33118c10a9e05382a69f6b0c5c5914fb3847e0b5a7c8c3d1061e0c545748b4f04663e427d8c18103f53e062b08f809f5f13ac2814fad87c6080a7d5c7171e893ea61fd83ba9f4f06440ed4e4787a6391a7d2c19f0ade08027d1c17b0a113e862e38f9904ce0e327cfc3411ce53e761dc82da9f37089415f4f998d361a7c2e34f97866e0db26fcc3411bf13e5611982909f2715e42664f91853a0b52771c4490a51357e1f68d5e8a6714cc771444588c211127bec6871ef93d6e1fb8f5a9f1f159c6844d69862a35a2770c4f11dc13e361e78eca9ca715c47294e7987b239e2727c3c51c9d39ce1e88e729b8b01546e2429b84320a6a375c2190dd5124620d84909f170f1c7914f7b8ae23dea720c3eb1c813d361ea8f4c9c5f0f5c7174e478ac2391a3d1c3f70f453dc61e68ce69ba315f47b846618bce37421b2c3650cc1347e2f48d1e9bf701246fd4ef18ac63bc270dc2831c351f9e23e87e68f3f01ac3cf4da38092368a7c3c3f119e61fa47c34f8987ee3c2a7c3c5711ef6080434781910a4d3c8e2ab8f229f0b350468382d29f0707e478c80d29f0307dc0fc80a102dd3dfe0bf81fa9efb0d046cc4f7b87e21b3a7bcc3d51eef05ec346836c9b3b09646ce4e418ada39027bac5551de93dce2b88cf30fd208041be86ce9e8b155c7a24f7187fa04241084f6f8dae3db62b485849ed70d0c7314f69819a3afa7b3c7ab0b093d962b38f638aa216127b0c1bf0fc135566aa82009ebf0f4c6734f5d8ade065c100413981f204e27adc32b081d3d6606d82029eaf15f47aac0f9041d3d4e2c28f519a9a1b3a2f0c3f90bc13d3e0d583fb07153d3634086c29e970f3c1fb8eca9e930ee41d8823305a9398e18283090142398a725c3d11c960daa7a3c3d10466392c7394d9180c636427a2c0b503d509fe01d827f08cd374602082d1049909ce139820c9b9300fc0f78dd11b9119860a486609a3f011c68f4f43806617646b64d7b802a35ea49fcf43127e056c4aa4f4382c6057449b4f418c12368279fc44d090511d623a84cc800300040d04f3d8366076a75ec1d50131))) (q (q (ReplayFast.packedGroup 6 0x7941a982ba872b09641ca4aa78c4e0a3a3a3c7470bc12a7e54f8397154d1d1e1dc8d9c85f70d1c6ce40a785f6029a1a7c7150e361d643a3834e9fa700ec774434f87560d3c15d4d83868e0eea33bc6771b053e966e6907c9e7733cc3f48e25077219ba765c6a10366143430985289d4b06cc69fc5790df9240e1e2855502c607a2337c3f11a7d180e1f48fa485e713a46d9423b8c061a9211cc71703d1060e00c800b01a1028e0c183d50472028c33783f906820eec7688dcb1dce3a946ce825912060e34340836b1f6a08ec350869b0d3e31546bd82f30f693a960c182390ac619bc1a0860d8d02423211cc0a30cde0fe41a083d50c1a2ba46ce8259071a1a041b6836b043a08ec11c8d630abe0fe46e58f99084a107c281490787aa3a92481c3211c4d183605183d50cde0d041fc8ae91a363674804860d035e06944838903200200825f7c041007e0da2337c0a31a5a19bc7e9909717412c461fa867387aa3b2a337d099212e18345588b79030618345888ee714be02cc0e583d5069a04343408bef1f6a2f8419a83a10eaa1f4c3378f751e761c52337c6730b3a19ba79dc57107d233cc3f48f7304023cec36a837d033e036c36290030da62e742a084e30c963e4a84ccee7021a060c06a5097814642561fa8f8c857b0efc15e50938afa342a848c4d1211f1124271508d87aa412c364508b86da01141b55089801e00140695087a0961b0a804c239201142161f58f730e29420e2b883f1040142061ea868d0abe1b2283fc3f11ee541f61f88f3a9f373e6c01d8368a0af036c82b830ca0ef1124431c57910c53ed67da8ba095972b2c56d50758c96036c1834ec59d8a0c1a122c17d048a0dba833c2a31d814036110821f06093e6e1b485eb04912d2e34a86d296730d0434286791f412cbe32986550b8d2bc63258ec2952f06ec0da802093db09c403383028c6f00fc020836e84e309c418440a7814e18da4f0c4f10a911cfe1e9817d2019028e0c1907d1f8e2a5c39f856320ee1b541e986810d9227b47738d1d015a028c7d483ef13c20a545a58ba093c3278458849ed8e7e0f4c2b186810d9218ec83e818320ee3f1c54b86d515e22ce430683e5077e2cf44f687670e8a3e6c1cd8b2e9f370d048334a478afa342c5234a978e7e41f468e80ad03063f1c83b86d507a62a5c1f79075052a2e843408b4b877e2cf47cd8766967b0efc2034a97821a1cfc83e81831f8e41dc36a8af1152e2ce41f885710c1a0efc20389ed0eca3c6467987e91e763d7410086cf1d86036c5a581910d1e192c6f5844908aa2cf404d8073178d41f636e90768717093c1c54f6b87f63daa675cceb1c814196343856120c938962b883f119e61fa471245eb86d217ac1b6507b8d1e14b283cc3fb071941ce24a84d0a0cf0fec8334ae18afa2b82740c3fb1d013ea61a08fa89f371d147cd86f09f8f3f1c8398b38a0ef1cfc837c6811de141b60a98ed0a0cf0dac1dd822505260af2832c18119ed0eb639483aca0970dac2f388aa9fef14e4254473f94e60f54340818320da41bc82586d520e641d41e380b3052a3fdc833833720ee1b2431d82c10e8e41941f0873ea0ef0a541e3854b0dee419283ac183164541ce18a8313162141c606a8be0a0df41b459c810d03062bc40598fc701aa0cc45f0506d8dba412e0c18b4f07aa1a046b286c30c762c8c1e380b306260a548258b4396860b02835c06103853fde1e387150e8607947fb82baa0cf0f1c1b5836d044a054c8335069852a0aea7cdc3371f360aea833cfbf03c93fde0a98ff6a0cb0cdc1a0875907ce2de2830c28d0c4e2ea282fc57b037e084282ec57d19f9412e1e38f7514d541261898b229f7f2d0c15d4d3387de33cc5d6418383061a04574823320823bac73983411fa62e82504ce7918c1060e539905f0c8e1a04574810d14123efc1e8829d04660c6c1698e7303060ed41a28d8501a241246994fbf94122ba418d83d1053a08cc1698681209608cc739836f06864172504ca091aca1b548308fd907821a045748e7306823efc20387670e2e418e7a28bb29413418482f8fd907821914323868120962ba450487170ece08cc739836f04460d141a08343208a061c2e38fbf00721884203828d0daa18443575061a0822e8277bc7830e1a12bc090848b1ded417e340904b15d20f44364855f04660f44739836f1faa0d0c16d905d807e061a82dc53909f53556273856f1aa9416614e831b05a941362aa904c94130f04504855514d5415e3ef84d0a0ab06a43e84a09878229ac0f48f4502b62822829c5631a3a0b34364505180ba34da827c555078241360ad81e884e319541388302a09741043068ba09d4306bc75050498606006c37d4e499c92102a823c43d0bda010c1695045801a007c0c3504387ee1032345c3d10d16191c36150418dba39dc1e8840d076a0f443408f4d05960daa6dcc68f032236e281fc0b503cd11d623a84d0a07b151481dc0c7015540e66cf87d08cd313bc34c86790cd136de1f885711b6e3b0a678c3f119e140de2138cbca06b0834030820ea0670f440be80cf03e540c63f48e40a05f311c5fe902d85d6316a6ebcdd7041100de01b8098a05714f42a084d0a05301740e15027889240962bc84c69f9715e47e550238fda3902810c71300ba026280fc06f03b940762b783f11c82067c6db436386c6) (ReplayFast.packedGroup 6 0x5c008810a97ff35ec00d810a8ccb191c33e86c2829b0534332834a975b041c18342519da2059c1288f0e9753157c281434f8672385a17dc1a505f50aee2be8f1283db0d3c15d81ec973315841eb80cf1efd2e4e1fb859a86a70fac1a94b7987de2eb25b0c3cb1c3924c61fc8f3a823b047457447bd9d9a10321d6c3f51d710e561e78e98854b0f3c1ae428981b62a7a08ec3ad0146047480b415f8af23e1a08ec39502be3bc433a867d07f20f6c6898eaf014624d408e8b7907f209641448fd31fae378c182411d976624d431d83f907b6344c12c830f06362c8c32480b70c5e0a946e5830d068e036c1288ac120fa1c8c39387450e1a0afc090811d044a135c037906084a33c6407e4217842e1ef41284395875a028c1ca901680db11540364395875a057c1ca8ef10cea19f4757893512622d3c5b08b798c8a3f447cc86210d692d86757863b07ca2c8c5d980b71dba1d0c6798bad20ba2b021cac40107292d2e34c84ef0a452b6e6cf905500412b5626b8122959705747774a6b852a0f0c37843ad94d62e840af8d8b07592ac62498648875b0f6c6928ebb07592a7e2bc90911f250eb60518b6f17120ce40518b23169e3f6c5b78ac107860a541f783ad20f92a067688f19031529ae0af8a5f17410a263108261051e0a2401d824c94bf0f6c8214a5787f209641f885711b3a36e41c64a4d87b23cc250ec3d90775199e00c801302150e2e1d5833707160bb2297c3e71c7d097e33384f10695057e0af8ae884bb1b54721415f84be057c2978a1d01462dbc12e8a4d1e462e82526c4031581225e1a4838c88070c6c12c83f919e109761ca86d5021a0c6c14e80a316de24d41ec835d0806036c12e8a5705a6293444b4a5787b20c6c0868a6a912f194c32a83d906360a7482c82d30c8e060c06885c7001e19d436290030a7a225c3e586990d6109761ec86d506ba100c06d8935021a0c6c14e80a304ba0b4c52b8a4d811600fc0f0425d86360c1c12e821f07b2043411b8a5f0c8a19842e38bff0cea2932201cac114e63e942014a6b843a08dc59786750d8619845268bfe8dcb14f43724a5f8d86404c6fb4a5786360c1c12e821f053a416416986450c8e03442e380a50cea1b1429e84cd149b400c2714a25863609641fc8d18912f029444b4a1d9a5a097a4ffc01701a1226667987e90cdd225e27184c88d9b192c366425f95d229cc621815f04be225c5a7452f8a5e057a44bc3c507b20fbc2978897062a2b045d6872319e61c5c3b284070daa0d742014897878a2ac45d687230e2e3d145c9452f864e39da201c3c5120629aa1a9c56d1695097e12f8ae884ef0f04807425f84ee097c051901684f71c5c481427786a62e8212fcb4f06a6097c201889884bf057c1ec835d04be0d4c1fd8d1308062e8444b81ab07f609ec49a905f1ed6143429783b9068e09f413b8d9f03ba00fc169425f86a60c3c12f88999742028c5b786d507de0ef420387670e2e418c539425f82be0c3c1a983d906ba2e8444b81ab04be09ee0518b6f077a29cc5d98bb71772155c05a8f4502c61c5438d87190e1a1e3c44c425f8a1a14bc12f827a913306ac1fd856d09ce1d6c10480db0242135c24b8ba909fa19ac801489786a60e5605183948ddf087410f82888a5f1a8435a44039fb22e821cad09916dd0d4e1a98ae886bb157c75a435382be0c9c1fb8d1683cb0d1c1c7415f964637d4051909708061b540af8a25149a297c1e18317209228741f184070eca33cc3f48a1d07c615c47bd907d1d86080434780db0c9606441ca839714ad057e20186d5212e37d405183c701660d7444c8ad5112e2b2c56d904915020f8c20387650ece33cc38b83531dea079414c82970a5e05540af820301be1bbc3e787e905be3dec76185f70ca10d76201909706ba41245b080b3078e1b5418b8fc9080e1d9c38b81e502a63bd4297876519e6028c4ff8a9f1f4e08025b0cb790daa2ac480e8b9d078e02cc1f48f730e2a3dd477a81e51732152c0a98a378cfe33da1aed0491bea100c84b8b611f6a0fe412c83c70daa310c84c835d07c6101c3b2876706a60a4c5aa435d9f6a02cc1e386d507ca101c3b287670fd21c5c77a81e5146e14bc0a9835d0cfe317436a8a371d3e19fc34781e1050a1aca621c0a316dd2d8684b90491bea100c55880a316c23ed41fc825901660f1c36a83f11f8e0a4c5aa87151eea07945cc815306ba0d6433f8c431b4614225aaccf30fd241f476180db2135100e5748a73212e100c0518b6f17420e5c0518f2316a927fe05983c7014627fc80bcf2316dd27fe5588b6116f227fc55d81590e461c5c0f24f23872e2e22201c0b3212e100c08680d51f6a2f82201c0a316de425c0868df5016603546968bf1061e0fe412c83c71742100c7e38ac117660a4c2b88f230e2a33cc3f4907d0402036c0c8830d202e3b6a7e9c2891fa60a3a84dc64b061942665d0839d1425425e36e8df5079e349457450499a5a37d2692c3f51a4937d66fa8b22a0130fcc2054df5a01237d45395009a0922d3a6fac0a316de2d3c14a8df507de0d4c3918bad158137d66fa8b22a00319fc35b46c18cfe1b027e3c0b3069e3f1a1a9c0b306a53f1e05983c7057607926fac0a316de3d2c5398b4f1f8e400215dc35906a237d415d500187de0a5405983c320c60d3e1e1834e86a70f1c38b87450de2)) (q (ReplayFast.packedGroup 6 0x4ac2319105050609f435686ab0b1a17fc6e287390e5e107c87385d5056208ac65890d4a1cf44042319105050630f2658c2b121d1163620f8ca9192e32ac6578cb10bb200cc873835b0cb243e2098c1310135118629e81f6825704ac22e858c8257440c8808463083e04ac6338c3d08c20a0c63e412b88c604d462a9103083e43fc23185bf0b62192409591010552440c20f8c7d18ce300413e90e9189116362c684e2a20b107c633910308c231f2881c42118d944062108c6d08ba16e42d88629083e31f487fc46118cd117e22f8c729eeb22c44348f75101943f636b890e8c83174c01982b10c82439a734c67f1cd143ee19180fb1af543e639987d70cd939a620f84251751118e210841f18ce31b42318bc68b1b1634734485f884a15a41f585870f561fa472086cf10be1a3c6d94bbb8ad60fa45dd50f787fa083a2c7c5750a91163621184250b1a163c2a44cfb99f6384210dc15b183d086610c821b0de143c626f90f09c6702d471950f58842107c879c627012e1212878c421084615f407c84c8881f0f2420750ef8b5a16d43244075821e01d2876c5770b2943ae6408d1f03f53af63468e648d8b0f347c044478ab61b12222c05d1d79015e02b844484af111c12b407988d601e230cc5cb0c3118ae34e8522842f0b943158216a1d317fc6e28cfb1e851b161e786c4a1cf0ac46b650e58dae3a7a140c28108cd190e31582b90c85438e1f1856b1ab93a9e1ea855b1d4d43862bb83f70419437e3558c8699bf12f466f4fc58e2a07a2446c891112a0e5c44642c985020b247e250dd86b60ac411550db993a336486cc0331c21435e21384f8a1ab0d6c6634231806608c2869cfe119c9309e31285df0bb6188c35486ab184d37265618e9e984f3abc7a686c10cca1b0c56f8a2715ae2b945668ae302c602f42138c271b922fca868d0d1135a13544d850d189b613645d1440b8792428c20550cf9416278c05e89c69ea315a47a850cd826a1042724c3cb1c91432e0f390c98f36160a863c3cf0d851e362a685671dde1e342c150c5832a0fa416150c38db63bc2362c6df0d8943067278dcd1eb9164e26e85929ccb0d0473250bf8dba3b22833c68121490a9636e82a4a0a715444af503f878a07a2031c0631e49374e6e984caa05b0fbc7a9501387b2414a806c557207d3b662b08ed88ccb0f643324f7d87a63df27adc3cb1eb53c6e1e28f1a9f2304048334ef98ca6404a12ac05904a9398e8068e629ceb15c477c4d4f87a239d2594c3eb1651303e2ee8f90981b1a842914c0b8ad2353c2c242e385c6302c60782e518190b8e171902d194d42f61e381ea9bc306cc6f050bb8d4a1aca85cce4115451f6610f87d8a16f3e2c57f4b3382d22cca85ac5e908793ed60708fb4a1670f8c7ae50b19652407459b4feb81c23faa857c5790a493e962a18fa4977b01a422d4bbb9f7a161a562c56b0e2a1c5c67987ad0406045c2c3424b84462b1208cc24b17762ef408c8bd89ba73e4c22d4ac587720d146e946858d0a42ba21bcac5086d42be12085eea15b15a46ae50ab87823572854c5ad08b5429e1e381e8a14b0f543644ac395861fca7a8cf510b0d428e1da83af06d5376e6ed84d0a1430efc6ae509f802e00240694bc5843a2f127f2c3d105aa3f9416c509d8ac61b2284dc3e5099d35f61e48d7c96370f4c58d444b8896185284cc18706dd425e1688eeaa1233f8c0fb506b8ad2161a831c3c103d52f1611082d49683153c2a68b8e94f7153c2a68b40930b29ec4c289608bfb31745e285fd188d2cce2788b32945f418c51783151451418e18b8313147d26be2a7854d135d354e6a084351aa617a41b749a78ac63f024bcc979134d41862a8854f0a9a2992562c049158924662a7854d12313d4e2b48f52a0bf0f4c7e7836d06d608747f150558712148a824c17b0b15403e807896284e718441c482729faf08747eb500f929a3e2c4b64fdb816a2852700c56b0df207fa599c3431c01042e5998a3f1e8a263a003c007000a042a7ecc095027d2c1e01f8b069faf087c1434fd38e2e3e2a726c3d11c9917ce63e85f318d93ee62f28434990317947dc425398aa3204624825318d92eee08a811117753ef63908200858715ac1618200995b2bfc4cf8f0514a12b3e0bb81691b3d2b161e88043008e3ef253ac1ad0a49261618b8a7492f32644188898492eb25d44bc4ac38ec6161a4bccacf12f22b12171c2e705c632b24bacac312e929de4b08a7b062a29da4b2c965150a0c544b1496586220c5c4b24fc98ad60f8c7e3c5870e42080a7dac3ed1e4d25e618989789f4f14fc0a84efb8ad60f8c77d4fa58a8e13427bfc7630b1125d67bf897495870c5c18a8ac28a2b159c28a4f7f862225ca337c7e919e60a7418f83f90cdd0a3e0488621051d3d564818dcd0c053cee07c8f0c9e6303e47874d0f9f16343c59e46c18abe1b02751c57119e61fa43a682010da60bbc0c88ea29e270fec7ab4dcf9de2373c7574e3f9c7e2ba2766cd2f03c13aee229852c9d6b15f41fb8f549c7f38fc2084e9784b23a5a71fc11d065a26da704c33914d537de0d78265072137d60d783909b7305d40fd428f84c20a3a5ffc66717fe171a6bdc2591b4a178268cc0671a71345e621906a870b033c0b881f2829b0e140a6424b97c22f140878bfc8133382412585e70d8500ee01d80989887) (ReplayFast.packedGroup 6 0x3eb4487401b8036034c19585b10812034c00d812b126a152c2a88e2f10d11026204888707e204ac49a856b0b72006c069832b074610842c384cf0f5633cc3f4820304023dec06d81910d1e12cc46182e71bd624bc2898c508b73102400d80d306560f2c1d184210846134c2638579110e24bc2dc901d1d3223ba2dcc01b01a60cac2d8c6d50821034e00d83cb025624d41d185bf0b7216c421085c31876102406986d5195e15a43aa82a518522ffc42d902b1c3a241c43940d38eaa102436e80d28eab1d5400d440987ee006c1e5840900360c9c44e4755863a1b743aa4c3b995643d444e4c298dba30a25fbc3f31c1d237606682d28eab006c1e59009074616e41fa829d1a4a3f0a1cfc569073d107e3878582803704ac49a875510d2154400d841f09a62fdc41c8cb911b92fde65a892292570f1c82649258e2e1eb483549238dba3d32417cf1b120620ba3aac5bf0b62158c3aa47d987e23d723dec9251c822392383cbed18820ae4645401b80361c1c1e786dd02631ef4208401b80361f62069c5b90b7e170c2d88bff0262301200dc707001a006c0698d1c8fb31f64383841f09a604ac49a83a30b7e16e42d884210846170c1528f4b10b62ffc26885650b061eb438b8f751255229e44c8d3c8fb30f3c68d47078e0e1cee36e8e368e0f107c73b8133026a16c41e78d1d1f1a0ed40f087070e7512e61e68e98883f04ac49a841f0972248c48a44b9897232d463b44b98c760e8c2108d8d217d107e20f842109021f6420f84210906386c61d85bf0b6219241d186dd218e12e43548cd10d96334a25cc00d083e006c7578cd701ae12e44538bf68fb304ac49a8caf07461084265841f0906117400f8015001a006c07d8129012a1f6412948a78572229a664c4e702b6331e299875a90e7160c3d587ad19e61c5c439882f1022240c40f4873998e21cc34488c8998f3c6c1cc884a91fb1b5c84d48f781b63c9a42ac3eb099d117e22f8f1a90a3215442888f711fa209c65fc0b5050532e62b48c8c996f03dc87b4cb58b7e3cca659c3e1080d1dee18a8efe84af095c3bd492389aa248a658c153015a079a654c15b201921ee1fa86d51cad217e1e78f38884b217c42543a3825624d42df85b90cae0e8c21283db0daa1b5c48783f50819109632585bf0b72195c1d18d2d084920f61e688018dba3872212c12b126a16342bc84251d86221a212c8870fe61ca420f842507e224bc7ae88391db2246460543a38b7e16e432b812b126a32ac65483a30dae425448743a3995e16fc2dc86571a5a192c42a8569099e161c1d183f10f5a200441e8fab10f532be40684d9124532ae01989149953107c2dc85bf0cae03ec21084df0eae120c0498ca91a5a108c2648579003e00540e28da9107132a600f800d083e10948228ce9030904c6098880c994f15446464ca58aa20f048714ca3a192240a42dc5510a9a216a650c7870f61327e39090b2993b3f4c3d64c9b8b0632663cd904c992f15443b74c8d8b061e6c78d47218e42160a42ac5510a9e215261bc32f082130a675785bf0b623a443244c138d021b747784c1187f606ac7074c078d0e3e8a2ffce6f0bfd2ea62be858c94eb108421285928f9f1a3c70747558c9242fa39dc01f001a107c212818d0cfe2ea239cc3410b9d1c1e34088aa8c830fdc33945ff8c923aba2e9c3c91d0d173e34085a387aa0db22c9c57b14e916362b18d0a897332fc2538bf688c708cc1b7445f8f36162220ac3ef18150e860c8868f0a510e7e26c858686f71a3c1adc56921c90a0e0ad90ca84571574756412b8aea04aa10bc55b0b2504c644380e1118504ae2ad8d0a81cf0fdc709409b8f9e1c1c0734033883e319c881845f0b1a085c8808463220a0a0c1428033194a101404d4033a20608ac02c858d042e04ac20f80331992336c66e8cb10e5a304c3f88d5119bd00ce2c682172202118c8828283050a04ac20280330562243c72488b0806716342029103045601640198463220a04ac22e8015001a107c66186a9191a35fc1bd87390e761cbc25c8e0b073e2fe40e581308457163410b84632202441413e8cb3080a0a1404dc411121d00ce2c6910108c6441413e82830256107c0198ca9192e32ac65785d306b6026c39986410fae168c33640338b1a085c8808463220a04ac88180590bfe08ac39c8dc500663042115c283083e1cbc04d822b1949026e61b8415013508ae20290c7121d026e86c8cc28067441486f91030bfe44042c68dc500b2354410b8463220a0a0c095845d002a003420f84050b9e326404d8033180e12f464f4033839630a41d087550e5e30dc2eb8e11045600cc1588cc2986f331c66e8cd898530d641ad8c2903aa30da64cd0cd121d16368808463220a0a1462a4217a202118c882827d05060a14881841f0d5a1aac10b8cb51932329c65b8cb90066016467d4217a20a1aac356910108c609f4141812b2206107c2c690d500b2327460887390e5e085c64d8cc7082b175486e4217a202118c882827d0d56440c09582830d5a16342ff90d500b2304439c872f083e327420a85d319ba301c6508ca30cb20dec25e8217193d33761588f42982335446bf8cdd097a304264eccc3193a323466c803319f733ec6bf50d5a20644040958463220a0a0c13e86ad0d5616342ff841f1b8a1ce439790d521b6330a86ad1032202)))) (q (q (ReplayFast.packedGroup 6 0x38bc4d284d90ad6052c5bd83e30dae426c2c38fc90c961eac3d88cf30e1a080405890e302460ef40e88b571a0627ea058c0db061e02c22aec42708dd0b0643184cb032207fe3258db6833b15cc756414b8dba2b644888aa9079a10342b883f516621044196832712222aa44d280e11612052c5c48d5f1701052e0a583cd0aba3f04602414b82962e2475386d5079a103436a841107ea2cc436a8eaf02962e247108b57015a18ec1878e7916120f0c14a82c10e8633cc3a68b310daa052c5c48e7916120a541878911155215c41f88563080238f436c8b870fee1fc430e89a501c207fc17882ed033a193c6f2461d865a2b620a5c6d50296269471b8ad88297347405686d51d5e18ec2b189111552052c4fd8d0316ae3e3420883f5061e39e45988b09052a34cc1e18e148297072c4888aa91da2054c2b586d51d5e3bc42f1866b0ac60f3447583f1121e2e1448386750a9a2a0430e82cf028e052c46a8b871232160c3d58cf316f241f459880db08a620c46f5491989b636d45be4915854a2e12488c6dd14bd1e8e1e6855d1c3e1e8c0fb490f8daa0d72480c57d041e40d440f48f18ace22d2477c4f1036e149a476c5511edd1e8e870800d0f4523a60598b431e0d23961e080b31ff242f2167ceef059e3d7246ac68f0d3a17345c3461d8dba0f6c2b188eb0c5e2e045848d5f1662349456c44b38dae1872253c449215d045e14e8755063e0c0c68884a705a5040614e80c702023b0204dc09b0ca102c659884b316f60a7418483fd15520c1c08b811515b21b5c2b8854f0b0e1eac3f48f7b0d1e02c435a827d17ad02c62b5840109b2153c2bf810d0daa161c7e487ab01b633cc3f48ce303223b0c7bd80b10c961a3c5c380d39dfa2a7a058c4d90ade153c36a85870f5633cc5bd83e30402066c7e480e101be03743d6865f0f061c5c3f488ed11d23b0c7bd85f70d2214446f9848d01a619445c287c70f721b9c32c80b1085a296425683db0c76355a468c3f1113923262838da70a05230e68e8f190ac60c541f283d711d62e242b486d70a9e13646ae8587077a1eac5ab8cf320ce1a045bc82d1155220bc1b548bd99e6338a1d1cd2d1661034e247848d0d26034c328842b074519661e08f45170118761f28f528b9b065c6aa42cf8f1e1c92162c2c5059e0eea234ce110cb21cb46ea869680f30234041802080ef1ecc6da40518b9a014430e8078805300a4234805100ed0036050803f0019204e10783af03f116de1ea8681210d16b62da83410b6e16b4409462f87b2293433286c70c8a171a0c7c6090d8e18bc0c7460b8c5e182c2e348b58a9a1612458c4e70ace145a44ec56b1f7a160a449c043190210f42f486c8801b003467c46c5801a1b12447c00d2121221e006905e849700341254879801a3f3a439c00d159d21a60068ecc90b700345834853801a3f8a428c00d152d212e0068ada85bb003416e483f801a40e2128c00d04a120e60068b3890630034597482f801a2b82414c00d1ae9209e0068d9e81fb003407e4823801a370a40fc00d1f01205e0068e628df7003437d4813801a3e82408c00d1f3120360068f16900b0034697416f801a05ba3fec00d1d191f260068d808cf7003433d418f801a063a2e3c00d0b8d008600680208c3300f423984388be317c430c47bd87c60f042a881eb0e2e2b147fa47a782b6079a374c4531bd516fe1dc83b306d116c600680c90f4d129e00685e70df5108621084a717ea12845f944a7894a129c65e4421999e2fe42518cc28257036c7e6403382a63392006c12b126a16c400687ab025624d47b78032801b1084019812b126a1fa41ad868f19e6003467181910a5224bc2899102884b1a04775400d801a221a211c31716790e8e3e486e881a717dc29c862d09f213dc32881430cb21f1c3dc86e70ba200ac256400d801a157c849400d81a60e8c21184210afa131c269800d19fa34b453a80330dae2ea442d856900660f9400684250b0e0f043d587ad1aba1fa438b87bd120633940a988fd0b7e173c19b875905c222f472088b48b7f235472088c88b1b0a742df401f9d523b4200dc0f71e1d00563c78784801b006c006812b21fa24d2006c0d30066003400a880c801b0f942b4800d11620c5c1df85b11ab5003600f83150ad2003400a88c30ffa1eac67987e910d20e8c2c68839113a28944778e410d1224bc2bd8886803f0f942b4800d002a007c46187fd0f561edc3f4876d21ca101c1de88050b1a204440f85790ee620c434a882290230e6c408888f0ee6224a408c3a3144a23ba402c3a310220e6c4258a25107d1ff66578588803f003400a8caf0b121eac6798b7910d22ea4443400d803600540f18e69001a20142b48caf10a100360f1801f001a39a40c38551002a15a47b787ad0e2e20bc41387fd103e3c14340836f102e08cc4094827878241341cd88d10e7223923f5c7eb0f591d5614e831f06110e8667987e919c60e8487245c3861e0c222dfc3fd1c6916e63508eda88133bec6d582e7181500ce00d890e802b00cc00a80d3825624d200ac01b01a623c4878801b10f2209c1d1801f002a108c26f9027038a24040cb8c2e81a7102448a86d708420e8c26f84cb01b639a448c85690b0a1eac67980d2881315f420445b19cd22462204d0f11052163468588530a96157c1e0891119323dba069c01b110e) (q (ReplayFast.packedGroup 6 0x148463742b781a20acc0188469061e0f741d787650bf2087462084690b8216cc2ff88a3056e1bbe3248c8a8bff03442e085b30446087422d83bf105a3474768836b0266347c32488a518f231a42508c8a8bf3101c48545978b8216ec10f82f91895116e1df83c110810ac622d84ca827b165c1d7813d07f60ac225dc46912150ac60688469056612ec158868111190ac6111821d09760dac446413d843e04f4623859708d20acc06882b10bf2230410f83f901f60c1c32584bb11220de46db44bb8442088c25d45f98442088c437886b07f212ee0098bcb1a9e2082158c2df027a0ebc15980d10b8216ec10f8657205e088410e889b00263f5c09282d2827b165c23480d10442088c09e8bf51136242c5e58d4f106a0e7446c413d88d20acc068821f027a21d445c889507f203ec46f83070c9636dc0ca8bcb104904f615980d1027a39bc009889a827b165c23482b301a2088411185f9027a2fe444d8bcb1a9e206c1ce88b2827b165c1d7846901a2088c10e83f9027a2f1435c836b111a2f2c410413d843e03ec18385c10b66002c10e801901ae19245ef8bdd027a2f645f584df09760ac421c8be521d22f8a2fcc3af0b8216cc110821d015a0b4c3248acf002622222cbc3af01a2165c5e5889a8b2f0d740c182b300160074111821d030e30942fc81c688d31b7423480d08567034436a82b3121611a671b889a85671b5406885c10b7616cc2e282b30b2e3f42159c401110d060e06885c10b6617fa068c809016339fc0c188eb0306242c60a80d1165e0f7410f80b1061e0c5446083fd0566247c441854f1f9241d426740b188d2220c0688b2f0566347405682af01620fe446040b181a2347405880d1165e0acc1ee891f0a9e23145dd8ee7032a20d2234c0d1165e060c08683fd08d23184504833088d3034459786ef08d1044e1e083e30ad6329420381131fb903464328c15021a060c06882b31216305e2a883c10de9305673f8c14903b153c333c3bf0de9060e0c18b2f07ea230440e8183165e04341fa8667110603846004c158b8216ec2d985c51fa1060e0c183cf07ea344a0c1c81d11062074460810d0cce0384432818317b202d448f4bff816a0aba5edc3c121a523162b585870f5635741de8f73118912fe2a384bf0a4523ae36a88870239232e1df88d4910f1b5c48546f587ca1bd240ac3c51e891ea6111821d1b8d1bd636b90ac80ef112403b40d1801600640688221043a0c3c73b88cb07b20b4a377cb2f07ee1b54377890b062a15a41598b2f07f623ac1ee8d5d077a2364773839b10691bbe2a7891e88d30ff446042b389b2247a157cae101c21bd2017c21f182e308c6108bdb183a00bc60d41c58782155c0f440318652226a009ce7700262f2c4658c548027004c005801d043a00641598185006231146308c25102a0abc06b8bf08063004c159803103890da638b8f1a838b39dc41040319cee007400581850b8216ec10f821d06ea1bbc35686ab0f520e445fc8657038a306462d850f1872317462f80310bee11a2159c01307aa0da2009c00b002600641598681110d0ace60a856117fe30a2158c2b317ba0ac45f04c298b8216cc1ed86490d91305600e8a8097ff007433f8a80919f15ac34448a1a0fa41d476148458406036c09d482d877a0efc450480f8ad21b420e3c1c7101e20b20e3c845038e233a5ebc56303e9232e4858bd71011208646588c511be0e744104bf991822fd6456831112152fce3f4875905c21b42570c56b1fd5215e38e8e3a903b0fdc570480f903a058c40745598aea15620e3c15910ad071610f8013003a088c0e29079038d2f5e18b88ac896b12d46ed47a9843e088c3d44bcb81223f5a5e1c6270d6521160ad815d10892efe0c89082975306cc2864b398db6399a2c8c57509ba1642465c8cb07320e5c41248cb903a0e6c465436980160074111821d06d60da434381868f43036c3d04b2f844608841ed83ba902b228440a815910812c1e0878bca95c30f3c6894adb812e4052567c2b3187e0abc62c42b385720acc61c4ac58a8218e2143c08b046a0a1a54bc68d1c0529d612c8d4280d301840348756949b29345e181d3182929360e781d1177d1bee18486fb0605003e007800501a124d63508d7a925f0fdc1e78ec69233301c6a090188a7312ac29c84f8921f0f841888d0e91ab0f8c18a8cf51fd5230e0588d1c8fef136c2c447278a9e1364871461d832e0b0a1d1c0f90fa1052e1fe80f7041102c60588aa90746052c5bd861d062a0c444d280cd1611187674e8b891702153c0a58b7b07c218744d280cd16120efc36b85691ab51b6632584ca8c3b2e0474e8b8902962dec36b8e9d171213642a7814b16f60f84461856921422c22058c0ad1d3a2e240a58b7b0ad602c430e89a5062a03847f587270e1a048426c8b808c3b052c5bd8e9d17121b5c0a58b7b1d3a2e240668b09170202c4188854f077e36aa058c56307b62cc474e8b8902962dec05680b10dae18744d28b091d3a2e245c0854f0ad61b6426984d516fa161407d814b16f60f8c3db876d167a0c3c7ec8ad88db33a745c48b810a9e030c0a58b7b077e07dc4758fc921c623f406d830f0c960c1c56c825b0b62223c0b38b57073a27ea30ec14b16f62c241df8e9d171215ac1f183170dae101c3b58763170213642a7858681633a745c48b810a9e) (ReplayFast.packedGroup 6 0x85c20b841d083624a444285530ae21d6c38a878b09ee19ac00f886712063e2c46d88af027a319a00fc4170aa6107420d875b0f16007a30cc6191bf91bbe26b86ee8e6706441d1467b8ebe13e2209c56f0cf6104c859473182ce0942383c3411ed51c1630c87970a2d1bfe0568d268ddf105c20d90070aae38ca362c57107e21b147ae46e38892377481346c58e4a1bcc33d41819252060446d4277862a09da35fc92902ea219a35dc09303b90b0622482c08cf7107420c81970a2d19e62bd8e708ce30f246bb465b868217ac0c18e0e842303f4108464386821cfc7408020860b0fe412c83050772295a013ccf30fd2009a2d1c3410b4518c62e3879b1029002e21b8561001518be21b85790ac213a4291800b88aa365424984950015186620d841d0e81182e1fc8ed68bff0df461745f988d21efc05545f582ce11a201fc03f13fe061a2ecc31b0bc10306310823319da030472582a10cf200b22ebcfe103d5175618a8d5c8b8f153c1cf45c587b6269a2e0c63b0daa3aba2ddc5570edd04b6271812d205516ce1eb81f88b630ed468a42579cde43bc75741258d2a12ca02cc05904ae35e201bc125006d16b62f183878c6200b2005c00b070d165e00589008703002c1c0400d8016003203cc00b00f11486005860a831f002c0c7450b801618ba261c00b0b5912fe00587a288d3002c2d8445b80161b12099c00b02650be6005887285d7002c43442dd8016216a15cc00b10a50ace005885084a3002c425424980160b72116c00b107d087e0058250828b002c0a2421d801620c20fac00b148d07ce0058828838f002c41340fd801603f20c2c00b103d060e005881082df002c406412980162012068c00b02dd00c600587fc805f002c33d402d8016171a010c00b004100961628248803b07cc0fa83af0a7a0832009c3bd0de9002e44d800b056600b4009400b8566002a00cc0bd1fce3e2a005c21f003a313423480d1061e060c0178d1307ba009400580f907fa3014485886505d61484194888a8017034418780311a2600940c1821d188a17042dd85b30016171400c864901ae323c3638bf10a96156c25f82b9045a22a422d90e310d900be00e8183043a311423480d1061e17042d9800b00320ebc1ec8f570c92035c6478bf111360ae4191802f11490076234801c805f242c26188651a1e22b200ec02f003a04a41c5889b043e0874805412982520c3c485845b121621941f284070ece1c5c4568f8b123d04a601880d0805f03442e085b3005d007606885c10b660074017c0310c910076068812f025204d42e085bb0b66002c00e8d1d0a16344c17c84cb0c32226c048802f0f5242040c3402f81a204bc68e8135001600741428091030a00bc6ab81c68a1703440978d1d025204d42e085bb0b66002c1ea86bf0d76226c1918095050a024421c8657001600740c28dbf0a16071c0174521913e343c45d44c387c20f8c43744bf9146213405e88f289431fa467985710942080225dc19120f5129667987e9210612867418f7a88cb0ff450e4461846e41621c3c67b070d11166028b0717e110de27485790753114c315425b84b62eb21c3c56102de33da1c1c38707060eea04ec053013a1c121d2c461041901ae03584c287271a6c1a4838e87170f6c84e41a182860df40e781a0845b12942ea822d1f76190a08bc3f9063e3c7408b438190a2374208bc3f9053a0c0c13283d9022e360c3fe411787b20fe414e8d47022d0dfe1e08d5a86e31a8475243558a8a12fa19fc5550f4d0bc61e49042824f0fe409342e98ad6357a15bc55f146d0ad601c8444855b15ec477423187aa3af2117c5d90461088e4618a5884430fbc75141ed878e07b2109c3a9071505161fc8838827b3ee421b413387a6223a093c3231d2d03062ed8c0e817f088c41740b189d2129a04fc67f1fd901d61f1842280ab40646fd8c06805b0884111813d143900a61eb88dc804f41f41738ec2804b17042dd813d05f2034409e82b3192a00c40128bc9025e2fb409a8c79004e04a4601809d043a3104016859700aa0ba415b830f01620f741d78213044601d401486b91922027c15a84bb080e1d643b3822f0cb60d5438b87310e661cd437f87d7017e19c42aa81e902a605141b887f90dd9027e01680c08053087438388ac804f17042d982ac804b0acc64a821d18820ba4068813d0062165c05883af0b8216cc0058019005212ec0568d1d01a204f42cb821d188200c40138075056e0f740124027843a3104013813d0566325417480d1006202c42e085b3180604b40938c7917da04cc04f82ad894a1bba099c0d1027a300c0938d1d05ee0adc3a68031061e11a41ee82f111720096012845b0eb1027e156809f018303046b64025827a0acc2cb82b70e9a0344018830f07ba0ebc1d583a5080e1d9c38b802518060bc417b88c0804b087462082b3192a0ba406880b10b8216cc0058019004a00a65f6813318f2192406b8c8b0ac63b443648d1f18d2128401440258566325410e8c4105d202b468e802485d317542eb837f191501d615682e911120c8c44f4025813a0874620802700aa0acc64a8213045e1cb43998735004a1f5c1c98c8900ea1fec43286e3209e1ab419d833f0ce23242117c22d045e322c1aa837f8d723242012c5f500aa1cb439a87f107263794012838106fe11742328c931866))) (q (q (ReplayFast.packedGroup 6 0xe6c2018b86803f007c04e4003803e000a2d5c01f0b551b8600f87b88d8b007c37646bf803e1b9a2d4c01f0b5119e61cd8b8680e701cc56a459787ae165a336c495207518fe18b86668c3313645d8461796da3c6c538411f82460b9c08f411b8f7a044c088811b1f9117e60ca889c8ba71fa4547400d9da2003468e453b818e1cc2205c6810dba102a254c7f301b61ca483e44718682295a20ec6df1c85106e18e8d7c882f155c8429062839b0edc712418187b2355a00fc1cd0ad2105c00f85510301105e20b871f003e07342a8841d083615a429d441788e20a94494801f120611c436a81cd0aa2105c20e841b0ad21d6c3c088db124618ec4908f8b09521364457880b0b830cac208447188e207321a4c3491e5d169e34e86b08b4b1a7434c802c8b471b7471f444782a6168a13bc6470d9108161f0827683df15e4229862b0a5208147d2417f83de05fc223800d030a019433c45a1856608222cfc4d50b0d166e86885868b333bf47c9457388d234722acc5dd0bb60e2a28ac455215d0e1e1ed8d570ac213a431784371b2a3c7c34c83868873140c78f8438801718bc0058dbb215d010e0218d88896305cc5998ebf08d206c4250c07b03b1007600e8f0d02e2059c23b445b8d9e1b44347864b0dc5111e2bd84e90ac2082c40987db02dd00760d68f0b1e1a00741da83af01e207dc7d38468803f007c4968559039a219c22380e7110a12842b4882b054a304c48b88cd02ba116a250c5630ad2105c20e841b0a9e12843ad86d50f023abc31d86ff0961111e2ac81cd10ce15cc48686d702a615a428a882b088e245c832839d119914562a785690a2915ce76888668ab3219c76881cd0ad2054c22d86be888f105c20e84468aab3c347688f1902ce071a2a2c57b09c1039e2bd80e707ee3474768800d041913862b180f90416204c78c80c302dd12ae81981c68943107420d856b1be5017e27881b702da1f7200fc867039a017c2508ed10ace105c20e815302ea007c48b84f909c21e2a250c4a11016159c20b841b09b2153c2558d1c8943017c75584a08a5706940d784688943017c25088850a2f3b4468e80c30a033c64398401f803e145c49385531239128625085010a2f15342a789168a0312842b785010f021e2c3d58417083a106c68e8ed1015a054c27c8917096217042c245018ade138620e841b0eb512862b7801f082e107420d8927123a3b442a981530cf511de078847688fb3c3c10b847781d60082239c3fd01fa0822238c6d71219116e20b841d0836153433d44478a9a13e432f84198f5a1612209c9310942096419a405f80be20da15dc21707f61584104820f036a151423485f90875085e0788f088303107420d8df280bf06040cb805f1076066442483fb0575017e0c0805f032e066420984470322085c43e841911c5085e0cb8199073a391c0c88871118e085c3f04447832221dc470841987f6166a10bc3db042e0612209c191032e104c3f188848827064410b845b172621f210bc065083231b20c0c41300be111c43382170daa060452f82a510f9060610b805f10ce1b5420b8ed103023bc447d850118cd0606768839d0301085e02f841310ce111c2388419083a159c28b86f30f5e16142a78885122e24341ed821688e3017c4948867073a391c46d4447883210742b385170f3a1cac841441380be007c4308413124d10ee0688dde8827007c21d888108260a94482443b803e391c46b839911ce0f6c1fd8596842f0fdc2cb404787b6158c4498bd7008e347c21e85e50715017e02f81cd803e24ca02fc4470a9a15b427a850f0b4e105c20e85a10b3e169420c841b0c3215cc10b878b09f213dc0ae81cd1be61b2c33687d50fa61f143e0863f08ee017c22e8617087611cc2388bd088772f3c23e8cca80bf106402f8ccd179e00f421d405f80be2f545e987cb000a10ea02fc05f215214aa23bc417083211dc6628cbb179a017c3e54477882e16842cf841908ba185c65d8bcd08ee3302223c54d0ada105c20d844709c2155425444e189b215342b686c5082e107420d86190f161eac27b866b1be63dbc36a8ef109c1111e22384d90c76153436285590c321eaa2acc54d1ede23c436a8eaf09c1111e2a6856d082e106c22384ab815a12ac2aac7830e6d111e2aa84471a3a213a2aac54d0ada145620e841b0dae37ca25fc4f902a62f5a223c54d0ada111c2c1854d0ada105c20e84190f561eb43ca865f0a2a145c27c84f70d2a06440a9815d0cd6007442485d3108d111e3628d1d1075007e2aa84bf003e111c3358559082e107427b86190f151556370854b1cbd12fe00f85591672155442e84bf0b32154c48d45999672007c71080ad0b32105c20e841b0eba1e1c255891a8aab2ce42ac85550b32007c20b841d0836396c2238ea70c7619ac469816309fa1e443c384a912351b86370801e8b33007c37084d30b31007e00f890c8c33107420d856d0eb515ce20e84190c3115662b9801f0ab223ec779884e8ab31b8473d85730ab2216225fcb390ada15c442e84bf10fd15ce7358b39003e107420d88fb11fe15b447a85570eba1e1c20b841b0db61b042cc863b09a612a200ac4ab002a13e2115c573045513863ff884f1d6a20ea10bc41d08321c1200fc9210db6166427082171226007c40586ef1de6219a00fc01f0aef15dc2ad8eac803f) (ReplayFast.packedGroup 6 0x27ba0b6c4d9172900361c3800c828f04cc68e40cf8ac61a743dc850a801b011c00689af0fba078c2bf84b30d1e033c2bc83a102da3b840be81b31bc21754293844908aa13bc27190d102661d740a3842112d905f60be8f6e82db00343ee80cf02d90e86032816c82fb088c3ed897082db252c1ce899c819f1f7400689af1ede12cc34787ab0ad2158c1eb9067057219a43ae80cf03ee16cc0b6813308b214a41d081c112720e6c4b440cf87ae175406784ab02fa07ea3eec00d13551f6e83f87aa8faf11246f047d58a7e38123e9c43d09091f16259902d131d1f06353836c8f7f0f943b7c3ef165105f60be876e819f031c067476f837a06dc3b744c1838e13c426090ae8f7b187c311802c8f731a64353873084230ff4108470f8b121c3c091479d8d321d723bdc6450b49033e067816e82ff42bc7d2817f0f651cc63ae838a8bab1a7422985288b373e94857431b8366381a040c31b0466020477244a9889243ca228c6a103663b6a1b9c3bd0ba9096e0d8879c82ff192c26988fc828f15e42b4857f21363f242c387ab0c96036c7c38547153d04ce063837280bf0d1c50e404d858212a422d400d809a0034005c4e90015003602f804d0afe158c68e80c7028e19a483381330c8e1914016869d08b214a46ee8191001a36dc3258a9e828f05247688a81028e057c2b58579215e3e1c22487ab0b35057e1eb853f09e216cc0fb80cf031502865a08f6d02be1eaa02fc38507ae339c026805f1da234740238167018e008422880a1029315342a78bae814315ac2c387ab08aa0e8202fc38507ae339c0268b411da234740238167018e008422881b10ad6161c3d587e91ef61a3c3d4404d8292028402f804d1c8e274c1ce8aa0809b15fc28787810ac6347455c80c713a613641ce909b1542192c340804d0266404c18a8a9904b62a0a0a4c0a11566017e78c81490af605fc3988d1d015a031c0b7820b01b6017c5b38b2709b21dea398cf11072e230a0a4c1491e322d8c02fc57b00be12ac1168731076e40d43e4417f8af60ff4107820d036e03f20a4c17f0af60d342b18ed11a3a3c645408011018e05245ca84f1036e0f742a7820b1ea6130483d47818a9a153c55b40a18f0202843dc8ab3157213642a78aa107ca133c32583971506289446147b995662ae426c854f15320c5437a83bd15411ebe82384848f53115429447a7955a15fc55584e3206d1e8e26a8d588f3b069c010445189a6434403c845109051e0681987808f23008403c8ed28f0305cc5998ebf018e00840d881da82ff0f5c2b085b302fe07da3b7c16f0f9219b2398c66d02dd12ae02f84aa81430e143954065870a3c340d68529055a36cc032853f004202842d9472b9e160ed478681ad01fe09443988ece8df315ac37c8ae08cb71e2c04e8e43136a02742c7872b14e22afc152865b176a2d341878ae715c21c8c38b890316da08cc205472b9e960272366c68f0d9a0c1a30cc2331a1a0b5c35c8fd48b1f1dbc04e8ed102ce3dc43c58ef10cea13cc73b8e790ac6349c1e78f83014a163c4da872b013a3e341fa878b023a2afc73b830f0ac6349c05686190f011e2e36e809c8edf027460982a51502158c693876f213d1e061578b4c8edf3a4c04e475f859a1042008c011000a062a30cc61917711cb6193885e8e57158c04e86ff87ee1f9478c81f48ddb3ba4330838a829300840a381491bae0a7450e41f58afa38340fa46e387f23b6c6ce825907620ee40c7830c8baf0f641ae409d9cfe02722acc54f084e160c65084ac8a770f042eb4473877e356a221c54d0a9e2eaa1c1c0d50dc62fc204ec09d17710dce0678020813b26d4117809d173e29c430c85510ad2161c3d68717200e2ec2184c29d07b21a047f48e8706de0db411983b5068607cc18683090fbe0b2c8159066845f1b5c5cf409d936a2e7c1f2809d08e62c8437f8b3c813b08bc04e83a505722afc5cf8b6d15ce100c1cb8b868573158c0b9868120ce425c5eb422f936a2e7c376809d1dce1caa089ced102e214ec68e400386e6000a04ecbb9173e26d404e84730c322c8440e8bb0813b2ee44da81130dda0a741ec8b9f0dae28441ce809d16da3ea433c4113936a044c5078b9d01461d7a089c22f088626d45cf86d7022508be6968bb9173e110c4da86d7169a29c41028bb0809b34740638ed10ac60aa41a6868120ce391c15c901305a2011c0268c531872313c271822f08ba11343968d6f18a10e061ec83fd053a351c08081091ba20e041c18b99019e0c340238bd7043a01142ac867d0c8e17ba3aec6470c8a00b2221cbb9136a18643b785630552314c68e84e3018e11743ae8133069a419c723804d089a0b440238c511872313c2218d71045d1dbe4da90130d021d745078b9d0ebf0e745b5475d8e562e7a39ac34715011cae36b83e50c322db42b483bd1aba153c5d846ef84660d043778fa88e0b1a047cf46ff8ed61d8c2e38bb0822729c40898abe8cb72d345388bb10cb62afa377c5bf1d02406c14f816d0041184630886a488e71bbc59043a587fa0a741eb8385074a11cc07e8249207a083a1d2c1a302ce0e92377c317173d1bb65a68315173d1b9e1e281ea8cb713645ff411382261ef21c2c3d7070916ae36285aa85f30f441a081ab07f63c3c7f982f90cb51b8e37180b7016a28d2371cb190166299a04ecabf15ce)) (q (ReplayFast.packedGroup 6 0xec48382b504ee14fc34e8db482072ccc3c8403b8076003400783d10d02110408181c386821a841fc831b1c1e046e1b6908b1ac5040e01d8d2d0af2003c340866902061914323875d0b4a087422985d50a463774268806109e207cc7f481c2820715fc006803b1a5a003c340866920ce15041208b331fd207cc54f821d0236040c22c411b807615fc00790670a820034696824116661a047f481f3153e19a410e84410d1e1aac08d813d0d09090683385410afe110414e8241153e041c7f282f71a0a070c087845884831a04334829d07a2087412082db007e0dba1efc3df07c2263201dcc87001e00ec255868f0d4e1aac2208fe908b2046e007800d0236414c224810f098e07547f7843d098a1202199c7051d9500ee643800f08820034007811b0076116425586ab0d421a3c82983d10892043c3898d63098e41443e0403b801e19a425a869d00760ad63ae8f4c8077003c08d800d086e116425a869d0cd21d7435586a70d1e414c224810f036e06f42638527066600ec15a8e4c8a4f08cc0479098898f121c262c4d304d512d60078459095636d429f89068957116400784358cd236d429f8681089504f621a85e9027911962248fca8237046c227c00f088315e41cf44378af60e7e33484e921020c043ae844f0c55046e22084370aa2046c55c855107823d1438b87ad073d1106696843707820f9422087ad0f6e1c5c3b69007080e0c545a2444191da10de21b846508810dee1bd86b288cb119400744a989b229a2232c6690f561fa4340835b0d1e36d429f89070897008c3594441801e0034536857f09c643445318a69084e354c6324437801a418421b44399ca2116a21bc00d073e29a2219c31519650dd61878d5a8697154408d430189d2157c1ec867f056e0bd67148d5684f715442a68a5c84d715a46e44207853a11920ffc815207e058c5c741e789b21be2017c55f0926125401781290a0d06066f7875c801f003c21b857903ce11245a5818083cf15e4007843703fe13a400681e70cfe0adc2af83d90d9205e421c41ff8dfa1a640c0c75d0301079e27480a98cfe157c464405992b2240c4cc400f80b2003c0f3827b060202a42ea82f5094d02a633283d9001a11246f08579169606440d381b1069615a413584d3015207fc2d290270ca6081a180c00f04f611240f381ad0b26175417ac53f0a1509ee0f382778afe12aa0f3c00f001a01642bc81e708b211245a58de107b2043c2b48191034e06c41a5826b09a602a4355869d03fe121c240875d204e13240468d8505e902a62bc8449169636d46ee80770a7e409c6b38273043a02a2135d0530b0e09543d6894d12ce09ec4b742558ad6161c5dd87ab117a267a0f3c00f035a043c007800d14de016482990d103ce1a3c3e241e7835a175400690530af23bf429487d50a4e09cc277802d0eba0a8431c864b098a1ee46b041db83ce298a054c3ff1439016600784590892378422c800f001a016425384f103be076c046818c80b311642248579169602a400781a7035a0d2c02c869d07b219943ae85a51df2081e1ff8ff283ff069c22485791696124c24a85a50f7a01e412d8433090901660078459015200340d684490362069c0c88579169641846da8ddd040e016426984d9098e07fc55c405998e232142fd853f0696064422e8059053a09547d2850b143a187c17e844a84ab087431186b480b309ac1998c4d18c229dc5dd8e0101c20162054c4590892003c6f080a909b205b45b38397170102a622c810f08b211242bc8b4b001a418400781a7069602a412a829d07b209dc353869d0eba3be436485a50a8228743ee84d103e60bdc12182d484ef0f6414e81a7089215e45a58db50a7e008c50e8273043a12d40f982f7011a1eba139c3d90cfa09da12ac00f035a116422485791696069c1a581b107fe0f6412a86a70d3a1d7436485411fe6287432b8d6709a109561ec84490af22d2c6da82070a7e0ccc0118a1d1ace0a7c03c84851126046210acc510882315a103c0970952189c0f08d1f0d6502a6224845d0a1e31ac054829d143a081c35386ab18f631d42e58440840f112403b8ddd0602409a054c1ad036211242bc80a907fe16bc1ec8a1d1fe6359c2d28076801f003c00687a6801f003c22c84490af2143c3508b4b1b6a14fc1038c8506ea11740118c6d18fa17cc6b987770efe1a5c2ce844080470f6430f86ad0045003e0078c86840f142c30f86b4801f1164007810f87b211242bc8b4b094e14a429f86a70d3a008e3ae86c8801f11642248579001a2d2c22e850f18da008c00781c309e218ac291875d0d4e1aac63f8c8318fa1744220400f801e018402e8be91802043c5e3402388b2112463685791696117469681b7037a0d2c01186a70d5609cc6418c7d1892172c12a4023836e112463683d90af22d2c22e82a90a1e32142fd8d730eea1de439787c30fc6081c0e38ff30f7a31f4011861b18cd008e01185ed042a30f23f1c4491bba003483085790afe2a7c107864b07ba302a17ac5ed087a361c16d82f50b5d1f862b485870f561fa43678e9f0edd1f7632587b987ba133a22cc57f08b11e9e0c48c1f127e25744a381591335177e2ef843c8b670f5c010813302e207ea22cc4e308b112ae27190d119a911668688c72884315ac7e343a1a1a21e9c55741478362069c0a3417d862a) (ReplayFast.packedGroup 6 0x1bc054808f0662001c5ca876f16262cec5bd80b7052a41c47578ef10c761a045b183390786385a054c6d700de001c0258fb6811f2cec1898b1280bb3e2c4be404b9ad20c5c5794045849a01140208bd6800f116422486d500de051c0258d17034e364c62180071dc602c429f8d01011d012e22c8449009615e405484590892070c0a3804b0b7e01bc34083d502de035402e862708fe11ea02ec6b3071207c402e859c83e334d469b87c082df347476890891a69051e22c8449009615e40f881470a4a3b8c106853f0d4e0ed41d7908b0981051e025845903e203fc224845d0b7e01bc287816f0d02090425e84b7042a051c355862708fe32144ba85fc842b0f54340908b077219a42bc850f0d661a746c8851f0a921af43b8824b047a17244ba821484831a0422486690af2090435587bd1b6a338429f8de3214907c622c804b0af201bc2bf8247041e0ed41d783b70d02173c845836b02de37fc24a8ec10d662a7c06a81f10d3a147c31a4247889215e4054c5251dc6166c29f86a71e82429202bc5af0a41012e36a806f08d60a2c02b85c50096345c0038ee30162023e34786ab20c2023c26987e0811f02c47718465063612042d785ca8097015c235857901fe012c0e3816f09e21492025c06f0b7e11ac14580570b8a02a425b84b5031212f406a845d0096091c047826d04a5091e24284ab1b460a444eb40a988d60a2c2bc80a9041a14947718465075e14fc3538f410d9102a603785bf08d60a2c02b80ff02de0904313897518a9015e235828b0af21b540e184d300ae14942cd80b109e2192c5409061099e05fc3b74057851601bc2df846b0152015c3898d9b1da2418406a81910386134c22e86d5048e40a427884410611091e255811904aa24e202bc28b00de11ac0e18579041e1f441db81b701522a0406a81891d8205bc02b804b8c4e11fc23c8247009502a627483870151015e037857908d60a2c2df81c3041e1f440db83b715020354760816f00ae09b4047844e80af015c2cecaa708f704644bd405788f6023c4ba8056851711ac2df806f0afe138c868828b0b8a070a145c0d518a62f9c7958a2f016602d458e423d8b3a00b411e85ef007a0a2a02bcc5117fa315c02b8c4e88d7112422c405188d601422dfc06f066111062bc8d2b0b7e42ba037c06f088225ea2e5c03d087916fe6959054888311046c5800c8b3b1a7430a45939a823e1416a444f828e113a293c4490af23ffc12f87b30c69148e12d84a689a3037c06e86c4898b134c83b90d0896b157c6ca440d8aa20a0a1d4c5bf1a190c9e2bc825f09961ecc29686a30c69097e2248756838715e426584c91bba124c3048656834f345c253406f801a1104721800d088201bc208414d8d861e7435840998a7e14f4315406f8882003419383cb0afe15e404c84e308922d2c0e1800d088213142bf809909c611242698579054a1994193830f079612d435a86b7097a063c35085a50a7e0a84253814d03220f7412f81a7075201bc03c8ec1015a048c3848cf30ad2080454143a983c2347c242425fa0421c4c3e940998af21104262800d064e0ea41e5840d076e4104268825f0c3e11242858b4b0eae1d740038d8501320b6a268c00d054a1adc22c8449098f1204263848684bf097c34e8c270c51097e358825f0bba151c31484530c024092263c03d216905362248b4b029a070e30f850b0eba14fc36186a904bd053633286b50d6e1a8434e85a50d023fcc0e1814d094d131600683f708820f2c20644b58cca1ad432e869d0b4a1d7428582a1158912ae6d68bc6889f0a442bc8449090a17b42748e71071236d2220c6dd001910de12d81de886b08cc7ea8d0c8753003436e84111d1e00321d0c56b0e422b82199ca7f02ba29e218dc4870906309c21e425f8d621ad42ee825e861331546248c6d0f4a300217bcd9700c21ea212fc5790d6a148c6da84530c51070613281c10a1907fe0108133015507e614f866c838713bc12f8ff30059057e26c8b44828f34ac35586071a3214a209ec5690b0e1eac6798ae11579043e2a88ca2817f154464d400d801a02fc081c6d7135502fe00680bf0daa175a05fc0bf0af2003436a86691e9a241c34582b50c8a14fc2d284530a4502fe05f8b4102da040c05f816d001a1b541eb85690ac63abc31d81f9015a043c5cd8b950ab22e32087c0cf1dc636d40a3815e820715a45b18a61219207fa05fc6d70019028636a906e80772cec5708ab2801f1a047a6868b0ef61ac2006c00f0cd2003448382b50a7e14f41d4400d889e00ec4d5800d001e0f4405086810386418401d816d1a5a15a42c387ab0f5a33cc38b8103021e064484180bf14322a8c5568855201a192c0a98308820700342bf800f20c200ec2b485870f560f440508681038604f42718c65074241fc08142898abe2a5a081cb7516e6109c5b840bf955e28644e78ca91559028601d89ab001e19a401d800d02da1104340906101420ccc7f4845902060a7c2b4876f099e161c32587ab0fd21b3c34786b300461ef42a086bd0c710286006857f001e1104830803b017e3db43d58cf30fd20bdc0508ec320fa151c325828885ef15a4830816d15722abc50c8cbf139d02fe007844108b20034340866907a2043c21a869d0eba046c1dc80bf047e18dc16d411b8d02046a120c481007a121a01dc00f0cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x12de45a879b125512ae00182a502911206152906088ff02dc7ed447b964e3c6c524447988921162239c4df20ed11be1da904a88db1a04358446b9a62113a229c4530d3a14b211ec6dd04790b5e1118f8b1611090e018875d05b20b5c15087c9048600b2232c00308bf1b7464344598fd233cc2bc8e7521063dec2a384ba889f257c7c5898888831eb438b843995223e2c50f405d80ba254a215c42b016a02dc514442b9e52254a1b3c4d91295073e0e787ea83ff1f240ff426b8dae09aa1b1c3d70ddd023e18b85ba804b179c012404b811e043402540579b82015a1aac36706c50d2602086ec85070fcc33841f180de196a0d0c69b069102c614e85d880c30fe453a405b87f2130a01bc3c711d100a62b78c9e800f15442c14003800e1b5c0d0800700060f94505803721a22d1402d83870a8a2ae40a490c5081212cc1618b81077a1a3c0c8802916cd016e5a283e500b62ae42158a6880b7434450580f91ec20e6c5c040378006134c224807700c20e1c02384812022189c02d80371a39018600184d300ee112400381a105060d54274867f0162157c6da88c900c21a841ea81f101310d5603b80db07ca15a422d87f30e521d8c10188b5156d0a0e0d0800701f201bc198835505063182215c55108530f04204439f8a9a11ca1aac04b12f1068600386d7000e0d5400181a10a9e13545018327156a2cfc86282c3081212cc5be8191077a1a3c0148b6486ab068400184d5000e280c86880f91ec20e6c5be41a18006001c0d083e509a601dc06d842900ee036c1f2835507ca15e454c856908b61fcc3fa87630eda22d41ce824b157a2a841cf8a908853274c1aac56b0871068626c84d300ee03e4037899513120f94125856903421d92193c3e107c62a62126c39d16d106863f4845a832b1fb43918f7b1d86420c83e868f0c96064406d859882b30fc4224857919e61fa4101820101b606447ff87b30c963ec42964007972a000c500800709a613542a78b8d16762acc2bc844907da065404c823d16c629840ac8c1f073206245bd84e9181902667a68907013236846c641958daa003647b82c0800f05b45ca857b09a613545c689ab01f211242938fff099218241aa400380061b5c59d80030dae2e5400186d5047a2804193856b0a9e0fb444e8191032a29845bd8c8d0d4200a45b14003849a0034003800303420e1c53d41a193de0e7459383e30ad6161c3d58cf304020644344826b0d1e00a45984003849a001c1f1856b001a143c05785870f561eb4679871704020644001826b15760e74038868f147600a451e40af8aa2153c520400387c615ac4f58819137a153c13585871f921eac3d68cf30e2e080467290630286014c0d0802b015e000a003c00d000e2a62126cb3b001b00342a6854f03260e1c5d741938a9e05fe2a88a6880e3073c672400d80e20f840bf8007001a15ac7e4858701b61eac3d88cf30efa1a24100839d032209ac013868f194a074447e864b044600a45b38a4f070e37ac7718b69087e15745b240299dc610a2006c5690b0e1eb43db87170eda092c1ce8a9115062a842bc800d073e0ca41198681157a3f548278029143d01c600380710aa2153c5a08aad0016296a038c17f064e15a42c387ab19e6420c0c981910d121ec43be87ad0cbe1c5c1f7842101c6039406d86f91ea21a3c267864f0c96143c5ca89ab16f609346f58b8d087e10a45b18f1b14c2002c5cd842702ba11bc23684ff00e216a42f8442987aa1a041a0850d06d635243594327800e2aca172c42b085216aa126c44909be0c9a0bfc007140205fc2a8854f0a9a270c1c38a0482ff274c2b585870f6e1db412589e307c215ac2c387ab19e608040c88fc901b6009c0bf8013194a114c4f989c70cd21a0439842478c763fda054c4df1ffd001e12386d7000e091c1268f11015226341cd893c849b15ec07c84e11ec20934172857b09c22922172c5690aa2161c3d6871719ca413c0a9839b056e2caa126c569137a27ac4f385510782161c37a87ad061e1c5c1269063072e02b44f289d50d0210d2003c2470dae3c44172806f048e001c6b48fb686ef153c2a68a048613153c53442e5848e0b9418480f91ec20e6c11142e5861203e47b082e50782154437a831107362c22172c3c10aa203e47b0856905ca161c26f87ad06021c5c827839b17090c262bd84e10612271a18dc31113c50c261e0855101f23d841f089fb0ad223f47a886f50b0e0b843d583770eb10b9647e86f50c960b9417384cb1a563022120c54f0481091e18486d5047a091c18d4389852a069a18dcb950a9e29845898f8b0e2e1eb42b48582848f0c2436a800d07b2091c07c835d16822984500831b19722d8a18dc6651e9a1a0433489070c8a1d742d2845320563cdc357430986123c4405489aa861315ec2708a61061215445898b95124a3e2a184c24714020c24530845f16c50c2600680f90fa200340db81bd00621a040068add05170ca421a42839e22001a12acf8b1c9e2bda129d0b714a1092e1f0824a849b27647c589bc84970c4459e42479cde0032120c0bd050508f62bc83870ac63b4478c8eaf1de2241c0c58d9b0bc619d427889e1092616b42d28eba842b241c84f818a838700c468640778a4e1a7403b41a7878e0ce442b416f8a9e1c2c38687830f6212bc29b8582828f1eb477b87b08153) (q (ReplayFast.packedGroup 6 0x33cc83e80db0f6e1db41f889e314022cf418787db13ae24d44fd42ff93c63e2c4e34277801a08f43d587e91ef61a3c761864b19e641f406d8003063e19bc3aa8307076a0ebc129829d0fd23dec3478ec30c9633cc83e80db2106064422c86e90fbe1d743b884610059094e2778f2e848f00341238367048e09da11ec56b0a9e000c2c384d309aa280c07d82c0842b0c5c1df872683b71edc3b687ad0e2e076c7c5893700ea27020edc93b13760d2c4ee400d83b60034129832e83b7003436a823d00de000c0ed82ff07b6158c68e8f191da20d7410a440b8dae2c4a0edc40b047a01bc22984d90ad6153c0ed858288a7114c00644bb9b9a3bd2205c00d047a040c129c00d10f6000a038c3f51cad003611e800d00e213644b84071801a08f4037854f0ad2161c3db876d12e201c4559840b152101c6001823d00de153c2b485870f5a1c5c21c83db0dba3494541400d847a153c03884d321a20fc400640718a9e15ac2c387ab0fd23b0c3258cf320fa036c11e806f000615fc25d80711a3a3c64844909f08ca0082038c07104a512ee11e82778a9e15ac2c387ab0dba09da257c259051912ae23c84e284ef11e413b446b89a605648684465814a2a7a205c3e5084509e63f48cf3210622840c88ffc84bf0fe46bb423d84f21b5411e82470006102c197856b1de219f436b825e881709e411e82470f5633cc197856b0d12230c36a8eaf1de219d433e83db06ba158c483800307f239bc8778735104509e62058279047a11061cd88c284f3102c13c823d00061a842b18e6f073a2a84340834100c24232205c2790815107e07680f3004109e62a7856b0b0a09e42b5823d0f5633cc34488c284f315ac2a7858504f2000c3d58cf319c60e740c886a11db6381c56b42798006091c35090fb15b902561918259012a2a9a11ec247047a09e4197c6d7156509e6001827905ff1b5c2b58b1314c23e2c38a8cf30d12420c5bd81910d423b6c56e42798dae1b54332856b04f2097e2a7858309aa2e342bc825f08922d2c10e42798ad61eac679868920fa2dec06d8116847b091c00182ff04f2110411e42798a9e15ac129858500e315ac3d587ad19e61c5c671819100e20cbc0ed86a11c0d094e2b5854f0b0a15ac3d587ad19e61c5c344825307f229843d582790682389217fc2ff047b15a411e42ff85fe107c2328a1f0f5a1c5c8278ce502a60e6c15b8aa488cb039c001441f85fe102e1238ab285ff091c001856b0a9e16142b5831f053a1eac3d68cf30fd21c5c344840b07c6338c101839d032201c406d811714962264334868111423dec17f868f08b21ba43ef875d1e8d102e2b587ab19e61a245bd866f0f550cbe1ce8a4e84f31eb438b87ab19e6153c12a807119c5097e07d80a8848f3acc001423d8a9e16120edc7ab0f5a33cc38b868905ad039e07d8116813313644ca400381322d1404c846500060a942a786d50ad227bc5a480e700de265457984d9017e160c05b8a490f5a3abc7788c130f06197c31d866b164e12bc0ae905a81cf27bc1e780e718262c9c70e81da81cf039c75a8a9881cf29244f782a5169215a40738af3048224ac26984d50e2a056459f40e793de0cac0738395164e076e1cc8b3083133e2c26a90c8813312ac04c40bf89b202d40ad840d067e14dc29a871b0e321e1c3c784af017e13ea073c9070a7a14fc3348681054a0f3c19582b5081e1a741da86af0236181429640bf8c7612ea053cf8b017a2d0a04cc4650daa000c2b483ef013206240378a0b13622c741e782a506260a545d781db15720fdc2bd80e714d20f1c01b821b017e18ec19b84d321a23b241dd8449014e097a0edc06f163a26c40ed83a11702434435083951a420cba10dc71d1de9062604c84650daa000c50583cf03122c7470e8b8103b63ad455c41db854a2ebc55d83990e462d9c38b8c13125629a20c4c32b072a2e041cc8b67081608cc571409987de119436a8003013201bc123821b07ee039c152885f09820c3c0c4894b141a278c4e38295192e00dc06d863b1ec2248c4fd81a713e5062600183f710be0c3c23286d5054a130403780e70ad215fc0c481db20061a04261823d1a6210345c2839916d108f64c482411365076e2c187ad0f621c5c386844f08d6048c20f81d303b506263508707037e34840c4850d09c609e4526421b848e000c232809900de1b5415284c1043608f2260c4d321a2112431384c72005086e260800307de086c60988c30bf213c210dc4c10006091c232809900de0a942b486d509c2400c340818904362aa4278c3991541138606a857f09c62f9c2c1879b08d51306001846508a70f3c36a8e1c848f0264037800308ca1b5461b423d9296274c17489e2843708f410d83a112bd08f64d982e9163d026623286d5000638dc2b484650daa000c15282471d6a08f426f8449013239642298a8302b21c5426084c3949e0e6411144c19c9e2b5a229ca0d13a6271c4f981590e2a240a123c003054a0fbc2b484650daa15e475a823d048e283450189d3138e135444e8583021e06443d689f30e2e19a44838f8b0a7e278c22982b4848f396412384d515bd091e2b485830f561eb467987170f06197c1238abb1505091e1528223170a2df4727815b084e2d5c27c82471245107e20f8072854f0fbc70440a7814e338415344bd854a2eba25dc66b218d) (ReplayFast.packedGroup 6 0x192c0148569062a2a84527857d06662da42738df303a60934387814703a204f2126c0ad093a12fa0e9c49f0936047c0e984f8848f0364001839d048e26742a784b30d2a002c1268aa104c20efc7898af484c3153c7b787b70eda0f94605864b09661a3c2b48d5b061e2bf41258ad716ae182c593424d9cde09341e08a4e849b293c2b4854f07ca356c18784b31816192c7b787b70f5a002c1c18aa115ae163412686950d1e098459287170c96289423d426187b2355c1708b570ec20fec19b838d0cee09843ae4247873a2db20facfa90c6634ec7ea41b98e7e190c0e39072827b10fc45840d9800606e406c809d1356171c3d587e91c822dec06c800303ea04f4123433387f6165a09ec3fb027907d62a780030372036404e85690b0a1eac3d687e90e2e39044d58a61201a054c0fa873916f507d6530863116c504f62b18f1903ea3b4206cc1b901b2158c37f836909b2153c001858f00160f3436e8c13054a3bc4335813d08ca3494199878d14fd119654983cb152904f6005813d15420f2e0ae878c86d3153c001858f0016158c78c8ed112e20fdc0fa41db8d2a3a5206cc1b906d215a42a785850f5a1c5c06c84d9089d03660ed836901b20f2c23283cb01aa28e405b86dd17f511fe4918681209511962a785690b0a1eac3f48e410f5a3c041c18441054a2c0a220c3cf10010f2e2a785690b0a1eac3f48e410f5a257c38b83cf0ad2329c7c5897f13020d047d48383130e1a34840836b0c6634ea1c1c65f0e2e153c273815b067e3c5424e84f886d3076c06c854f070613644af8f650f561eb43f487171c82393c4d2899d08360da21c1c0d903b60e0c2b4854f0b021eac3f48e410f5a1c5c1e58223016a0cfc48a43cb81b2076c1c183cb07ee1cb451343cb8ad2153c2c087ad0e2e02d48068631067e054c39c8387854a2da21c1c54f1a9615a42c087ab0fd239044d2895f194e0da61e583f7132a26748168fa90d1e369436e872d0d0237e435780671e49076e00181da86ab2bbc7c58a4481b315a42a7800303b6002c2c287ad0e2e036406a900f08fe2fa206cc00303b6153c2b485850f561fa472087ad0e2e002c1aa80d912d202d419f82a515490d561e5880083b726d43c581f1070506e60dc80030ad2076c1aa88c3173e390434a839903321fbc5b186f31c8e34245cd435583b6000c78982478a9e091a138c32304b21b346bd42479566002c5cf41db83723ad4001883d0a9e230c1f581db048b1a547a941db8a9e431455f41cf846610d4658836e83831a047f8908b03060acc70741b9838206e475a85670a9e16143d587e91c823c4c5bd41c180062e7c75a81b9800615a42a781b900162acc2a7800b0b0a1eac3f48e411552153c2c287ad0e2e002c50f84391c9e0cac7138aa083732e7c0dc8abf0a9e43145c341b98ad206e455f41bd854a2d1a0dcc54f0b0a1eb438b87ab0fd233cc8418f7b03221a3c5fb8616836f03dc4f6814a831703d412340d98016390450b400b87e21872001c00d141606dc001800b01b200340c583e5070e06f41df81b8837b01bc58e41b98ad201bc0a48d5b073606f20c5c18b0007003406c800b000611040dc86a121f60e7456941b98d420fe41e9805b068219a470381c11b9600b40dc81450bd60914010836b05460d520dec9a1062e2c020c5c06f00060364350856307b63c647688d1d1f06427c151862f04be062a06cc00b0dae002c06c800d037a256c0378a310006073c6968a1a839f15ac1cd807514a61d943b586a119e61d8c67188b5032234fc53241bd80161b5c00680d90016000c0e78d2d0aa201bc4b68a8b07ca239206cc0d9036f1b5c005c00b001a2e5206cc00d0006119407b8f6106d203641cd8a5281b30da4232800307fa03dc06c81bd036e3d840068569073a09c40ed84bd116a2eba138c31f04e1073e2a8856b07c616140e782c288cb00345348369000600342638ab90aa215a400684651edd131e55c83c10aa23dbc6d584ab861e12aa1b4c003001a002c52d84c7155a0ff407b8f6101b206dc0de836903b612da263ca5b0aa203ec2bc84c7022e43145b944c794b6154458584b7078e13a415b8f8702a63f121b4c31f06d1130e7278b5a897b1eb438b904f07362dfa25bca5b0ad22c2c25b8b8e84e30a7401882711a1a0e6c5a9436996e60fac2b4829d0eaa00c4138864b1a1a1b445ad83690fd912ae49887aa88cb1eac67986891701002e006800b1415118636e89068017000c696800307ea003400584bd06422b8a005c465001a15a42bf8ab907e211840058baf029222d47a98c0b1e4e0b0c3d5868f0c96036c0c884ab0b3111860378b1d136215a42408a690982118478044c193623bd458e4465801a2ae4001800d07ea0c9423284bd8daa103c5b3839507322e02232c56900060c9400684650f5622d425e446587ea33cc44c8689077238945c0446189a61c5c0ca440d8dae2802120c569136609044af4307877e0ef44bf41bf837e16e213bca391a62103458f400d800634b400641db8af613a42af867f0a92232428190670bca2ac2006c1db001a274a123c07f027d076e0ed86d5001a000c36b8a01079e08f669289d683b715ac006854f048e08f403783670b0e076c037857f07e2133c1ed85631a3a171432584651f0508f6006823d048e000c13b830688a724c44ed43078f56))) (q (q (ReplayFast.packedGroup 6 0x1ce2618a5a804b009436b80250daa000c06c80730242158c1ed8ef1045e241c1ae866b0a9e2d8c5cd815d09ce13ec3c6879309b21c7c4d58f1307320612090c12100e600942a7800314c22e7c58985671f161c5438c87170f1e1eb42c184d5171a159c36a854f19922e6c33f900315b904861ec8073004a000c5308b9f0ace1b542a7835d1736139c0ad83830f5a160c0e9833f0946126433d40bf8e2a1e547c7407381b2009436a8a5f0006009406c8255054a0fdc2a78eb5017e159c120895f14da28e426c8d310b061eac3d8874d0f2a1c34513885f06420c3c524812100e60a541f780db0412064468488b10d961a5469482ee8483159c2a7824109b2160c64e82768483159c2a789891366113c0e98240817f1b542a78a71136a02fc5da4255804a036436a8f5b03e2159c1fb854f054a1cb412a86811246103c165836f02a625ec26c85830f5a1c5c8068a2684ab159c12a8a2709b2153c05f8ca7070d09562b3854f12be26744d98f1b194e074e38a81d30e31073e1e68e44830b088c7278b5681b3000c01280d9039e061436a8ef10cd60f6c2b1854f04c20cbc3ec835d04a909860128003039e1b54778866b07b615a42a7826118260a9415187d90e46197c15984e71d0a1d02159c7230e2e2da41cc8e1d05ad098636a83db04c2304c151caa11c3a0e6455441cf8daa08bc2c781979c6e2b9a0c2c0d90ac6000c012854f030a065c26c86d51de219ac2b181cf065e1f642eb8255920e1c8c5cd8b630cbe2b2a0e7c6d51de219ac2b18e2f12e2304c2eb83f1133a26cc0ae82ce832f1b54778866b04c20cbc60985d715420f2c55e41859c5e163a06cc003004a15a40c280d90546153c0cb832f143e10e415287150e32074c55e41978daa153c0cb87d90e461c9438b86f3039e0a946b2825514c1073e32f854f039e29b42738f8f0e821a54299822302a6057439c8a4e839f1c5c7c58383163d03662b486d50a9e08bc55f8b21079e0d745da8a711f1602fc38a89b519e61a245c380d915cd061600180250ad21b542a783d9039e06141978a1f06ba2d8455e8aa909ce0e0c0cc86950f2e14620c2c0030a9e00940c281cf07b21b541598a6106ba1f645cd83830e450ace001854f004a073c2698569032e0f6436a83f106ba2d841598a6d04460aee34a8d5485671f6439487f30e4a1bcc39183f1032e153c1c190c1170a2da434a8353120e146c325843f1b19073e36a822f03e22afc5388b6106562e1c46783990e462db438b8681039e2b9a0c2c5690a9e0614151c2a3065e0a942a78a1f157a0e0c39b42a38a9e09860cb88d0830b15a436a822f16c2160c3d58cf3170e233c55f40d1842e0aec0758185087603441d880c908d20acc73e425f8d2a17320e9c78f19910746237892283831a547c741b99de219ac836878c828f192c30541458ace161209ec04b1e550106020881681b30cb480440678606019c39e8a1c80c30a8c12f405d8ac60f4c1b140338f5a1c5c130402986820fec50e829f07a23fcc0e0402581b210042a7800300ba043426c809d04d61a5401988c30006036409e805d00660094200810d013a0f4c2a784d90c7e00a42b18363152100962a784d90802043404e826b0d2a230c1e98401021a02742a784d900520d042b187050d02419c80d81d306d60fec012403381b201742e387ad0e2e401c0018401021a02742a784d904d61a54347863f005204f40198a2d142a28841a083fb00c23a041c68df91452093c0da85c70f6e1db43d5874d07ca10cc18a83a70f420bb2019c0d90802017408685c70f5a1c5c8038003013a153c26c826b0d2a088c06c80330279017609e80d90a9e051c0e884b30d2a051402e88c30a9e3dbc3db876d09661a3c0dc824b132a01844bd41b98a9e3dbc3d5879507ca302c32584b30d1e002c4b18f7d1bf2261c0c881b5116210fc1a089730afa06e202ec54f1ede1eb438b84b30d2a01744c08f8b12ad01762a78f6f0f6e1db43d6871709661a3c170824b1f160174030894e85c3153c7b787b70eda12cc34783e5080225441e0840712e60184795414581b207440a3813d05c205142a784b30d2a230a0a2c13d01b2051c0e882e107a6153c7b787b70eda12cc347800b06820d54125856306d20fe40308dcb028a42321b4ca9906c71a040fa906686ab051c0e8854f00163c4c54842e18a9e3dbc3d6871709661a5417082d686670ee41d9836c85c3153c7b787b70eda1eb438b84b30d1e0b841258f8b1492018451342e18a9e3dbc3d6871704c228e20e8c14701b2000c33c813d01b2000c17081d1027a0364001834106662d342a784b30d1e158c030860c85c30b843b3871714e23e2c59042e185c20cce1258b2085c3153c2598f6f0d1e1eb438b835500c2288c7c58ac884c33394123c1530e71051e09e80d90006051c2a7867909661a5412389a4849b0ca40e742478a9e12cc34a8f6f0f5a1c5c56c822306521a040e741d18ed61d8c0e84147827a03642a78003028e002c01981d31cde0d8c4bd41d38e0a2a0a019c54f1ede1eb438b87050e7200cc51341d18a9e3dba0a3c70515cd04f606c854f048e136431f839d15fa0364123839d0a9e13640018401021a0274135869516ae0e742a784d911fa192c09e8a2515ad04f61ce8b270b8e0e743d68717200e1ec4386865f0f561e542a784d911fa) (ReplayFast.packedGroup 6 0x1d741318e88841b168c10641459f720512150c4df00ed08361508ba08037006474d801a80db2ccc036807b006101b60628b3304b609b4036803082d30f6435c8fe906d60db4168816903da008403d80f5026d0506049814084170cac74c41519e1a2ccc23b40f1849214fc29e820d04160ed4078847705ba054214bc0870491075e0cf82ba81d70d0478781ab042e03ac11f81d701223e6a113c365058d04261a3816b1cf9029e14a83c3014e042483e863d044e039407185aa803300642d18ba083a30f3c339868103a10a1e15387ec84ef02440ef4185830a00b2039c3f306820f3c039847e83eb0aac3ac401980322eca0b0c54909de08720aec14302c2007a00cc40100360a5c591827714e6100400d801907ca3e2c38a87e903960fec1438b6f07aa1a041a08fa90e7207d4383908b02ba3d345dc8d630daa15b47188e0e80332c8c5398f8b0e2a33cc2008ac107c63d745dc80191576420c5c481910d423b6c57442778802006c14b82771e262b0213bc401003609dc14bc39b171109de200801b0ac609dc36a8907052d0a865b7828788020e7400d427787b6158c59182970d02419c1a082870c760dac5a7822504ee0a54125876905790a5e1ce8b6e850f0d043408471211901161ed85631d6e011213bc311164509860588087052d08de0758091047e075a00dc01b17650736191874681db0c7c14e80ec838b0244143414b81ea008200dcba100362ba2060c6811fd202c67ab83a3076e068c0d4824900623a2a038c1b303bd006e02780c1003602c400b90168037071403886d5158232dc00d853d1712241c0e64071838a2b04537814b003603dc5dc81a303522e2413b8e410ae602b43f6807114e5071604881c5164629cc7c5871519e6097c84141c59a3a3b44773834904c217d2060c04f01220f9406081c50daa2b0411b828786520a5a11bcb4f16460efc14a8311050e29cc11b80a6838b02440e2832915820a5e1d180f9034606a4018813683a7155c29d41c595822c8c0e9851714e503060278091052e39bc19480f314e62d3c0e280c117110a5e00c82879a3a3b9c80b82798122096629581de838719a41ec85d504861d7428a853f20cd05361ec814c8103174c13c40178d0202040e1801708c5088659981c2802f005c11f40c1872e2dbc34080c11f2a39cc3228621068a00b20e6c39716dd07161e08091065203cc1ec828f0e0a2dbc0e287150e32048c3a986d50bae142c5db853f0a82058c0d0802d0eba0a84361863905aa19ac325822506c210141d58220838b0f640e2890302a62edc2af867f1aae141c275875c836f0ee40e6401987ca06dc36a8b2314e62d3c14a8311003208de047863b052d06de59181d314e503ce3128237052103061948091018103b60a5801b07fa03dc0d181a9036e00c413b40b1863e096417d80ed016103060608f9481db03cc0768287004105362d3814c853f24640498cfe83870c7c14e81c28533054c2e7406d81ea01b20c5c4df03150a5e7a68b6e84ef0244191813684c301ec776425f8322077a12ac4df1e7d08fe0b481770041070e04081c284670ca411983a883db0a7c74541db876e0ed41948d4e83a72d3c4878ba0837f08fc0104069874603e403486e50f961d5a0ccc31b140106161fc82590306225a0bfc7e919e6226449888a105fa3b12091c3e50e2a1c5c0138ff4821302f47df8f8a81d3184c06d86d8811f155c05e81ec80e31c5c0c2404f9426013c038841d011e282c4e389ef1cb618ec36f8e5d129603a43918b79125e274a074c0b50ab61c5c3c1881513e635946d78a0d09a6137425684271405023e36f8e5b00e21d7c71040719cb618ec36f8a0b13c601c44f782951cf6271c1e380a7062639744a540718dbe01c2027c17f13c6280450583e51d4e27cc0cc89c705fe433c2ab87150e361c3402789ef052a0c440f6404f8fd233cc2ab8ea713e61b6c1f2855b03a6252c18b81ed072e0a4c14b829913f6275c12c81db13a606fc508856d13a60fe418b82df07ca20cc2c8810914060c3426b864b011e048c369804f0d1e1a4434980e9112e1c0c10e85c90dc1076e12c83f9210641f40c880db1db6367418683b1031d074e75389f307ca38e44e9908320fa064406d81d3061e275c0ed82418e8e27ea0edcea7072e27ca0e9c55703da0e5c14989fb13ae0c8c2f041999d4e27cc36d89e31416156c77990c31d5e283433586750c7643bc2d681991cda252a0ccc553016e0c5c2ba85910a92280c27284d7084e12b43c287890f1e1d2c27e8359057d06162ab906282ff275c1ec855b14023a9c36d827313e61b1c28586450c420e5c4fd815b83061ad20a2c5ed05b5036635c8faf0eb9017e14e83f900bd01ce196885e804b057c4c8400b804a056c090800b004a000c5d88b810ad20fac34a80d90a623d4a005c02502b60484039856307b60614005814500520d8a0a2c15b004a06640128b94801700945ca81451efa2ae40a4800a828b00940cc41218dae2e52039c18502b6009409083fb00e60f541a08fa90052057425b906102361f3c2594073804a05fc0a287ad0e2e01cc0ccc39d16cd061601280031761056e012815b08821b745c0839905e22d9a0aed0810d1a18cc1b582c51a75056e012800308822ec41528ab917022ebc1f8825e82432ae4534855100150366720819903b5)) (q (ReplayFast.packedGroup 6 0x136c2c1402581320092019c03301431cec0e84033953200cc050892308c21a04877853d0a8236844ca86d50afe054406d84cd09c611d435b41518aa22bcc25d907c814326542b5815f1e022bca019cc131491008e10b80290142008c019413f8aa20f8c2b587ab0f5a33cc38b815080470f44340816f153204fc0bd8f771aca157c48c834500461aec6dd86b2827f3da40578a990ad62cec09f8a4902ba1ce40a98f0319c90576598901d169904fe2b58f69015e1a047f4806b16922d1459887db0b0e1e8c269813f167d0546671820302ba339209fc093089240442ef84868067028410b80290066301c80c8dfb01223c840c88f5f02f60a246b282311ef215a436a83430392401454c90b107c6338c3918cf30e2e1d943d58a490aa20f048318587080e02b426981508067085c014813f00662a620aec15d20c500ce0b78032825b13542ac4033967600cc5a68a4900d62bcc5a28b31017a105a035c68107aa0d046f086a11752422c1b5806b0d6500ce0968a4916920f8c47880330586067c598413f9dce085a050c02901422a6409f816f8dae2cea050c0a10572085a050c217014202ce80c8c071bf6412448c40498d0e36641a28b1b20ca3df480c8c070092420468390ef1bfe42ea050c0a1027a0cc406a8be1085629a457580b3132102860148a99042e02845a48af30a9a04f40b9856b0d0210945eb838b044a02b431d82bf0e921d8c2c24151861e04ea09fcb3b14920d2c4ca412d8aa21534521407f80fe04ea01bceb5167500a601b80291e962cea078c79b1e0d035e26c8b66806f00dc0148f4b16c503261898afc81831eb4478406985fe282a01bc029046e00dc75a81510ad2070403486d507aa1a0407c857d1eae0e8c06083b5076e428c0d181a901e205bc2e7908b0bda094426981d5092a3a2c09f84cd09920b2424487ca80d305442b481c10192076407c857d1eae03041da83af00d205bc269813917de035c24a84c9099a015c7a64069874606a47ab83b5018203e40a881c10afe3d243408f4d0b6e43bc8018d39177a3684034812d05c505be5a08b9f1586047e7208b7a806f3d2c11b8029049e15442b4803700de0be404e824d0daa35947a689ab16f62e6c31d812102da1a5405a858302de1eac3d687e90f2a1c5c1a98f8f201a047c0c88153203d093601b806f013a0be412789ab07de15445bd869502da3d4201bc24f027a093436a840b1e9a00dc4d5424d827a093c4d583ef0ad22c4c14a8f071e02093438a84d309b62dec3f48b8d1c82116c04e424f9e963b9c530424d87de0d047878c111e9e036c347824f0d9e1d3c176423b8016280211bc02900161904500420d9c8227d20e2c313047505f626c8f00806f0a5431d8036805300a4593817d041a00a436b81c50a2e293a0e2cb67121e2bf40e28ad682733d5c1db83a302723a2c14b420d805201f600589f2805300a40be820d042e03240e0829f00fa291451e8a430d2a1b5c72087ef0de61ccc7c7407d969a1b5c11b871719ca054c03e85ce846f1eb47b24217801627ba106c1510005076607883d10419074e7c589de83830fec1a08f0f035609bc10b823680bb0c4451c402982fa100402e8029018203ae005840c805301740608e6f0052002c4e340298aa200a4340800b000627ec5088e410fda275c38b824c80bb017436b81d307aa03ac773815103b21fb43f787450de603c40a8868107aa03ac7738f5707460ed41db90a3032206a42e78225047e3a2c0568299146628b40e08a3485330efc188906883b3088c7208a7083a70f540758f571e760ed414c83e117b633941888715161240c4590405d8dae074c340800b0006271c02e838b1a3a18ec05689e31dba284411190310e85074e0f183e10802002c867819903a6282a078cc07203233fc0488dfa8193340c75f80c9018603c20a8c15102ee05440d6808703b10ace82980cd1ab60efc4a842ab89b2282a109cb1f04c629b2102c6951c821e647c7417d82fa084c0f882050556262c15c802920a626441ef898d0dae026415142ab82fa084c102899d057200a482986d707c207c412289a4840b084c0f8817d040a2c9c15c802902be02bc1f28b310d2a1b5c7a84205855608140898a4e840b1b5c1028b6685570f840f882b900520aac53484a904461b5c2a782a285570f0436b8205086633ac5c0421384262654109817d133a3b9c4af868107aa0f84200813d13120a541e086d7167a2f6c3b281531f2e1d62151c6951ea1084e0be821305462c9a131c55104c50a8e7738a490aa22bcc131c3e50dae2392109c17d04261b5c20082630546027457e8a4f04963b443b581750ec623c45b442a384c6155452742638aa21bdc57e42138dae084a11dc295006d084e1098ee7061228e4254863e8427154410286f7163908363438f771cca1adc35883450475079672089a282fb100400589f3129627bc0be840d07c21004505800306ce153c04e85671aba0efc13589e30d2a00a44fd40cd8aa20dfa053c57107da0a541e18f8b0e2a33cc3f48759210641f419b833d067606441c7868f0da6193c32682e7014d02260d281e48013036c1094005801200140e4407f811201fc010407d876a3d5a00dc0cb1f650066574820d0036072c00c83290d02118c73984350686033406581871aca420434683290c3239cc018834500fa) (ReplayFast.packedGroup 6 0x2e20e2c42312e102e61a6805b1dce02e20e0c3bf0ad616146d584ab0ad616143ed8222817334b405c8a910ad602e41a6805b038228cc2a688b50f5633cc0be8a2d07e23d4c84181910bfd07061a6805b02fa15ac2a885850f5602e483f8b08817334b405c8a1f017207140e041c98e2a2a0c3f4862706f5071669681c395723e2c38b87ad11d9070605c8d2d212a2aca0abc7ad043204fa05cc0b914da0d3402d817d0ad6088c3ed88b48173055c05c417d87aa049439c41578d0215441df856b0b0a36ac3d587ad061e1c5c85381530b9e0ccc1da8898817302e453680b907aa15343408a611d62248c23083f50dba0fc44af853d0a823494254904b099e10841dc83410c96415a05cc56b01722e6c75889b302fa2eba05cc3c70aa215ac78285850f5a1c5c85e90a70172055c2b585850f5633cc3d682df07e208640c2d083003e41f20a8c07901aa3e420a6c4d1053504ae18b8a20824b0d047508061047d01ae2a688f109ce37a202dc03f00b6002c035841b081901ae02d834d007e1dcc005806b030e06c44e940ef81de002c02d834d007e097420640ef80b60d3401f8773001605bc035834d007e016c20d81f10ace03bc72383770b0e1eac679812b029a04944e640ef82de159c0d189d30b0e05443d5405b869a00fc58880eb069a00fc03580030016061402d80ef118640744e9405b8d020e2c1ea83f906820dac6e585e700b50616005834d007e01ac58881870ace274c50580691402278c4e3871507c633cc6878ce30406180c4eb830f0322036c120405b80b60d0434083d5030a22aa0d8d01d13f505ee80e8a5481e3000c0bd81d31389001e0788006834715442a789c2832b08e43d641878016000c508416f86ce0aac4a2411b8ac6053c1c540a187923492039c31f053a0f44217406b869a34b401f40518dba070a01fc01b005201ac005803f0daa274c152892318261a041e4867308220ed41f990a32116046c14084670bda09fc0508c3104ea2f046158051185900fe0148033003601ac005803f18261b74240816f16c201ca0b7c16f13a500fe28783c90d0219cc60986dd12460a941da83f32146104408d85cf211609fc61a803f030e2524621844482df0fb405082c282d3189c148406b80161034035412b939e180c4fa406b8052006c035800b13a640744fd870513ad01ae00d8567006600a4035806d07da002c0cc812b138d0546679814d8c0627ea095c40d019a2802036c00b13a501ae00d803300d601b47be800b141a06642b183ed1e9223c43db876d14022cf44f1406d806601ac1f685631e92006c005806d1c8e04aa036c54d00d904ae80e89f880d7158c7a4801b1c8e00a4019815d0016159c03540a1833e27ea036c2c3033e230a035c9cf139227441f0839e803701ac0a88033005201ac0068abf00362c8417480a11369006e5d8800d80d6068c019816f00361b5400685c100dd00360a6800d05123b9c36a856b00da11b47a684610d021a7431d85411b4204ac4c48b1f016a04b458b9003159904ae1f6856b0afe3e2c38a812b153d01b64af82e91471006e019816f00d6068c00683c9032a01bc105832b19de10441da83b703b605a400d806d05b106560068ee7029a153c0f3857f089e1c5438b8459211e06520b7c1a300d600cc014816f001a3b9c36a814d1e9a003c4b8863b143e0714548416f80d6068c01481b1029a01bc50f8971152213640b741b183463b9c00641a38006068c035803303821b540d881c388220cac05041b180de26c4773848114d215ac7f581b10e450706035814d0006068c0198ee703820a2483041c180de26c42b58feb0df21c8c25481b18e2e13020d1c0291571053636e8681029a02820bdc00b140d03d61f6856b0b0a0acc01387aa80ef0fb4204406b806600a403b822f00060cbc1f686690daa0f5434089071e9a003c0358ef10d6e152c87783ff0816176c01682950c660eec19b86d7172a298405e83c70e3a07aa03bc033005201dc04e8b9f157e2ec42a780ef0d023b9c53883c1121e2c8409181eb15ce02b414540ef8016284203bc0330052068c0bd800316660f84340806b051203d407781f11fd201dc0e081c9061e070c0d8825b006207b20e4c3c10d023fa40358bdb080e054c3b284630b9e33cc0368ce303da0644250887883830524534822314c613540e0826a81df05ec07a8003051205241f080ef08520172077c00302f61a0407a8289029215ac59983e1039203bc0ea83c117b63294203815309a61d943b385cf19e61c5c1dc820319c607ac06d8191015a3b0443181dd08aa021c01041d594d228e453184d50ccd07261988c5482f72ae400181d5143e243c54881c905122af403b8ab51aa605ea0eac54f096201bc4b88d691522136433341c98aa201bc4b886f71521068e5598003172a068c2a783ed0d0201ac1448b7b01de2e3426a8f5103830df45dd41a380de26ac1748b1281eb000c2bf868107aa12c415c84250ac605cc1c585e703f643bc3248d931b42124c54f40778af22ccc334844909be01dc04980ef090e03d48088d1f0f7a00c42f68ded1f3905ee2138c6681df112426f80770126120c07a80ef0bda08fc1b7416f8ad23c020afc4e90af2112426f8093090610c4291849501de13220aecab306222a420a8ce9b03e100ce59380238052008c82080328133)))) (q (q (ReplayFast.packedGroup 6 0x4ae347814680bb024406d804900ba06f42b583e3040633cc39487650fe6064c4a88a2b077a0e5c2038a2d061e28bc0bb812a83270f8c03a894f04962cf44aa8953061e0e5c0bb895680bb06f42b5809101b60f8c1018cf30eca012452783bd080e03ec02e41779d86192c1824091801202440bb8193035f2c4c559856b135605b4780419394c205de0bb81930012098c1a58a908327064c0bb8091009226741cb81af061e04f44bd81d3134906be1e085511b55064e004809112e105de0048177143e28e41df83170e4e29a20bbc09112bd02e67e490e305ce23f2048c091017215ac5308b13172a15447818f8a80af36fc02b87b282bb2c4c7c58b9481eb06bc0ee40b980122acc048c17702ba064c1f1856b01ea161416187ad03221c5c672809101710576004815d037a2a441938d0f157105de0c981c307c615ac2c282c30f5a064438b80f501720e5c0bb8b09039a2b3205cc0490171070e00481bd03862a420acc5510a9e286a048c15303ba05dc0488acc82472d640ac8b5e80030f041f1856b1206058c38a871702462f6c679907f0f5a338c10188f10632014c000875082ef0f042a883e30ad603342c287ab0f5a1c5c0f481eb06a207d207ac0f502ed074e52b83b90bc100063808711000106f60048a1e835b0f945ed8163157905760ae8a98817302e457e418d84962a6207ac3e3077a36ac1618191072e03d20bdc60b150505de0248a4e81eb017451381cd044500de6f3818c805f37dc1fc8089004100267a5800901ea00dc04e84e90af606b429286fd0c1e1454274802f096905ce0ba85611b6214143418dd881eb002475581730afa34b467e802902ee18c458e8b4501ea2e020bbcd2d005215f467e8223072e3d2c53041738afa00dc6968cfd005226244ca80f51349046e04b8627051a34ac24240b38a86083a01bcf31006e2c2401b80b300123cc408d8161854a2dea08dcf311a5a2cc44878b80816734b40b08222806f002401b80b302360a9479d8b0e816700dc2b480b307d600241cb8d2d02e60a9c3f686cf0d1e0bcc1528b9e82e713d479d81bd166d046e1cb80b2806f00dc16f802902360e5c75a8b12823700dc1f382df00520ce47208a6b0fd900de05983971a5a00da05ccf8b16cd002600480b90b8a3c3468e83db0ac63e0c05290891da2059c78c8d2d009215f4116814f023638648778da10cc63e946df8d450d6502e628b800982f6074c0048f891a5a02e42b48213161a2cd47838f0107de1c5426984db0fd2116c5c540b983a634b401483c500123e240bd80b91326261c4d483ef04960a541cb87670de2268c19b83fb1e5900260e9817b001234b40b98f4b00520f142a88b35161a15a41f782951e0e086c38a833706721fa45ba86cf03560fec71141739a5a00a40bd80b9132626d40bb89868013074c2a8817b017210041e0809d0ace0754014800907ca098c1cb8aed160610cc18a81ab07f61d945ed90ab04121fa40a984db01fe0d6c0ee8b150d1e022403c400983aa00a40e983c102f602e44c983e5130e092c188829502e61d943ac81ab07f63c3c3a6800883ab074c0bd804903aa098c57d83971fbe2c0a0eac17b017201244cd83971fbe268a0e9ca6d02f705ec2b480b312061c5c3d688b482f741740bd81d31f1229820e9c17b1a5a02e47a5854d14a202743df824482f715f467e85691a5a00a41f280b90a9a0ef42008d5b145e0e5c4ab416187f6058205ccf1303a634b40bd8eb51e7600a405c8b83072e2e5a05cc0b9072e2c0c595890f16fd074e696802902f63c4c52a839703a905ee2a68d2d005205ec48187150e2e1fa43b387ad03a623c4014854d03b6076467e85650b09076e0d68f0d0ad23a7c34782ad03be021c23b41d9872e2cb41258b0482f73ad4789817a817334b47898b3516ea02e481141d59d6a29720e9ceb50092074c0ea8d2d1eae3cec78983dd17222c3c59b838916ed07560148a6f16bd074e2b384e70166058c78983a3032208145b98aff1c761c5438c87170eb61e3c3d685330b0105ee0598223072e29820bbd05d02e7268c14381e482c306ac13b81df04de021c1a3847c81eb0a9c81140b9961a0a9c5ba405d80ba2922046c177011a0782059cd2d005101562bc816106150126059854d0aa2152c02a834d017200a4011805b08c203d450f817317ae109402480ad044a076455740f5942a012454640b3869a082c05980550172006c2b38029004616143db876d04962aca059c34d017201540148a9080ab0d3402d8ee7069a02e400d805b041602cc07a85510a9a05ec02a823120c105ee5198231203a28b207ac0f504160d3405c801b03aa008a02ac34d0172008c1f6801b0ace016c0bd805503a606441008cf30e521d943f9824b023d07562b385850f561eb43db87e90e2e1db41258a61214e054c39c811e81eb28e41a680b90036159c2c287ad0e2e008c1f682c3033e082c584873902a6339458940b384160d3405c801b0ace008c02d80b301ea15442a681d5146503d6105834d0172006c2b380231f6a16140ed87ad0e721c5c07a81531306429c4ac420b869a02e400d850f03f71b7449186810d621adc61390ef0c9216f431982830d49076e1f685671f6a161416187b7033e1db4656824b130107661258769053107562a6827b119625720e9c0911e4102e61a6805b0166) (q (ReplayFast.packedGroup 6 0xf0405c88bf003d03b607981691a4608d421e40cb87c615ac026800907b2355c15b83010c8e19140a9816b012616946728bdb1ff61c54187803119e62112058c0b11566064c187804d0782002418f80b107ca101c3b5876317b6054c07684d3031606540d680cb1eca006a0cac3d91aae19fc2af85090a0e10c4276807300ad03b60268193061e305a058c00903260c3c02680ed1e260e8c0588f3b0322134c0ca81a3173e2dec1028b9a8347064c00483a3016204d40d480c505d506561e285510de9036607d80c5053a0f640bb867f0bae157c6ab85930252052c06c84570caa3e920c9c1930012098455941938ad200241308193032a3d8c0264195809a1eb438b800919ca054c2a89063015a2af44818a830466032a0c9c04d0012098433f855f0326072426f80930aa2418c67280ad02a604ec2848507086213b40394193801209841f2804d0aa22464065856902f6161c0c5cab909aa2ad20bdc00907821eac3d6871719ca054c1a8817705261d620bbc3d90cfe164c28441399736057c5cf40cb81da2a82058c0b1019604e20aec5690aa2229a013c5690aa2009a0a5c55f05ea141a0a4c3ef17e501ce062814a809b002474d80091cde29840ae8a1f00e60c2400483e30ad60ef40868149149202e42698a6909aa298c0bb804d14e105de1de80b909aa298c1ec856b072e014c1118a6d0abe355c33f82730c8a289c0c18bc28293039c0a4415d80e63c4c0a4c397044502060a4824280e705dc5278009018a29a4039801b0a9e1a047f4901d04460d0411887391fe229b40a9823f087a139c478809f0f5a298c32f90d680e7002418f80730ee6088c80e8a7104422ccc20f8223203a29c42a7856b01021eac0ae858714c6134c1604177801203b450f41418282062c01840998a9a02620a2cd8f028905be1fc8ed4809f05bc0274073819601ca0a6c00b03450036287800c82931a6412941318552002201fc34d007d016e1a6805a80370d3400d4023869a008a062c0c503d9002e0e5800a82571a740f7411b8dae1f6a076c0ed0051034e67983f120fa05343ac404b878a012a04dc3c3052a0d3a045c495153d017636e83cf008a347475c8eaf100204c41fa8c810235012e2a681630ad606542c2402791323d9a004c45f0011005627182b080130024013804b002a2acc2b4854f135613642c387ab20fe33cc013800913562dec045803a802b012c02e8ed11a3a17d40a98eab008e02b40138b9b013e00545c6404b972a009e0bb80d3029204ac2b5809b00960e5c013404b8a9e161c26c8988804f1edc3b687ab0fd2034c1de81490256026c025802682ef026c58e40d3829204ac1f1856b013601242bf8af912fe153c26c8fc90b0e036c3d58cf30fd2338c407835b0322192c347817701a602720bbc12b0ad6012404d8af90a9e05244bf84d90b0e1eac6798ce303ce00cc0cf808b15e9052602e8d1d1da217d47558047013e017404d81491a3a02b476881531d562c7c00a8b168293017468e804901362be41cb8b0104f22b1a095c56901360024545814912c613640248a87077a153c2c387b70eda0e5c2198a89150a0f940098f5111fa0c3c095414980ba026c0048049150e3b4468e85f500f60e5c12c8a88813f01ec12a409b813e05dc0a4809b00ba012410a899d042a153c1f1856b02f61d943b58cf30ec6338c10185870322036c262417b84960e5c4ca897b08a2230a0bbc149013e00241f281c50ed61d8c2e3897082bb13542c4414980ba3b4468e85f500f6026c0618148802b153c26a842702ba1eb42c085370a6a00520aec7830cbe14e20a4cf19086d027e04d805d013e017404d815d02ee15ac0a489b100ea18fc235876482ef3b4478c8d1d018617d412d807b03bd05760048ab88137026c004805d0ad2043404e815d00ea1d946798603077e0c5c39388d51186022c5a2415d87ca108c3b587630b8e2ae204dc09b02ba02742b483bf02f626bc02e817700a626ca0bbc9af03c605da0bdc9af001201244b383e5072e25a46ad8c0b09660c3c4b2812b825626120aec15d01373aac02e405387c623c427387ab0eb6102477d8c0b09660b0c246848f00a617dc04d415d82ba01742b480471da234742fa807b02f6110c5d88bb50326161c3d184d31e7e2e9a0c9c7db118609e4573417b80f6407412c88c282ef05dc4788bae82ef1edc3b6824b03822d120aec009157e00243c085690b0a0f941df87ab0f6e1fa43b6880f06b6390412584070c961a3c5548a99061e05ea048c62d0ca212443e6408b87e2104a013c3e300920c1c3d587b70fb61db44c08407061e009c498897c80970f8c203830f00962b340bb8b08810b189c042405d8116017404880db001206bc07d8ab30ad62cec1f682030e461c5c0ae418d8ad61544210858707da1eb438b803312062cd20a3c54f03cd022e530805d831a051c02e856b0122036c1f1820319e61d94391871719ca054c0f083c1080e0d2c024813d12f626740458903072e07cc4d98109134906360048a91028e01742a8800907ca23944b8414780ba024406d814701f615ac1f182030e4633cc3b281930e2e15447e4818d12062c7c2af871719ca054c2a890630cfe141c2728b1d09323c520c9c7171f16092c5a2418d80922bf20a3c00915220024048805d01f606343b387171f162ae2084c1a50211) (ReplayFast.packedGroup 6 0x1b54016855f0cfe1b04274815f1c5500b60218b95002e00c4205801d14de15a419780fb1f161c54679834d21060644239802b805a00aa021c40b002e2e5400e834d0daa2984021832f07e23e2c38a8cf30ad2080c06d82a1005a00ac2af867f1c5a1b02021cf3b0039005e00e86d50ac63bc47578f191a3a3b4412b867d0cea16b40b385f500f6096400b841f00a90076008822e802f00741ed8ef11d5e347476883ff044d004636a80171caa03ac00b86d5002200fc0be8d6500860cbc36b805197362dec1f881d6807f1b5c5b140118dae1b5400b803f0bae0d741d98d2d065e102c0088031172a3e2c38a8cf30c062dec0938adc807f004401886d7007d010e696801680631b5c53040178daa005c72c86d5002e38dc008803100523e34028838707ba2a840eb8b5680633d2c51382a515062b947aa8ad8802f1b5c11d86d70022159c36a8a61167600c45bd8f311566010c5b18b951e921ce41a0853f0342005c06282b5047e1a7c1348df4802f1a0458985b7002e400c5c6404392121b5401f85d706ba2c4c1d780a7172900fe2a885671736139c48181630e2a1c6438b875b0f1e1eb427c8583092e0482018cb3b0daa0f9c0188ab30c06067c39187250de61a547c78b9b1aca175c5b18e09162500c60088a610daa00a434a8f5707460ebc0c8835d173602fc48140178aa20622008c6d50022002c00b8e3713ad005e36a8eaf002239bc2b18d27015a0f6c31d80171dce387471b84111d720c3c1ee8ad715a22b3404d8ad8802303ac36a8ef10cd60f6c7558d1d1da2010c0a985f5013e1b5c008401f82e63b7a00bc6d70daa3abc778866b07b6158c00581cf081a339c68e8ed121d6054c2fa809f002300b43c68b9a800b00140058001030e06c4220800100162804000800b14160044000805b001627cc0008003001628441de854f000a0fc42b5800b0002407400b81e31cde00c41ba801e8063153c002856b001600043d58587118613544eb80951405007e80e81c108a5005e07d803f000a4074005800101ce27ea008c00100162804505800100b600142a7801100fa0ef403b40118002085a002c0010016274c75a80010016274c69680010016001400b801f0021005e000800b13a6000402d800b006227cc000800b14020004001800b1422005c07b803f8ace00040058069072e1c544fd87e904e2275a00bc31f07fa03dc0008003002e3742018c00b000200145008001001600c401f819913dd00c6000800b140200c4187803f8002002c4e3856907ca0332018c00b0002061c50080010016271c0a683d90ace031407c800b00020e5c01f8a0b09a6031407c84d513f600c4501403f87ca0ef400585870dea1eac3d687b70e2e07ac0f480ad06a2275c3b08149052600fc16983fb046a1682018c3fb041206ec0da803100fd01361cb89be807f27a41cb89e68023000401f80031da2004407c87b50745007e000823b01a2002c1cb89fa802f0a7408b8066800b00fc01489ca8003002474d8009003e0c7c07d829d000202c42b5804d0aa2039c002845d0126137c09d80ad07e2161460587ab00ae192c00b817e80af15ac2a887ab0f5a1c5c3738b51203a048a002c001005a00143408009003e005c058856b009a15442c387ab0fd233cc073831f01f6031414e83f1099e0574450864b076a428c3ef85cf205608fc833807b05a204da002c0b10ad601342a880010012007c18f802d0b0e1eac67980e707b2001414e82df021a0fc47a884cf02ba1a3c32583b500ae043c5a8901d16be04ac770845908aa020202bc7ad0e2e1eac679855111f22e3c5ae86e7207e055405d818480572e6c0878b62800b002400f80e7000a13d400080b102c2407409c401f803e0004058856b009a154402b85850f561fa423c802a80af015c00f84df01260004058800900c63b2c03987ab173623c45cf407399e61fa4252907d01d23b0a031c32901d9015e00f800909be031404983d91aae19140ca817902d604a4039844d09963cd4243401f81620fc400280010ad601342a8800907b200b42c3818d1ea2133c00f87ab01b61a3c325857908b23e1c6798ee102561154277851d1b7e090c09a81de805b2e5426a8b8c803f001400080b10ad601342a885870f561fa400f802b823e2e7a00fc0b1009a15ac2a885870f5633cc84183f11ea200241ec8001094a06dc3cf814517362e545c68b9f084e144c6314005800202c4026800907b219fc180814b0a86151c5cf8f65203a1eac5bd8e750f3e1292000c0b100020014004831f01f601342a8801f0126137c09d80ad01da418c38a87e90cde2bc4762401f8012039c0268551003e0b7c026856b0aa204342c283e30782055a00fc56b170a2ebc5d2811b0b3d001600080b100120c7c07d80c5009a1544002809309be04ec05690630e2a33cc3f48ce303221aec094844d15e2132a002c009063e0362000c0b1009a04c40e5810d000a0f042a88077006600045a440058012007c26983d907c601341e0856b1aae19fc2af8005061e2f6c20381530eca141c6798f5900ad0016004801f09a6032c002819502d60502002c00907b2355c32286470cfe134c0fe814b09da13ac02b8073005a036c04381791ca607740bb868f000a1acc6d2828f00c5007e026810d0ad615442c387ad0e2e3394831802b0f5633cc67181431f92))) (q (q (ReplayFast.packedGroup 6 0x51c5708cf30f5623c480e800700920f445c08ebd175d012e0198007003640744d2834100b6201c01183ed00920f444d8854f1eee26cc47884e70f5a40b420a8f270586197c34886930c9a0394071819b05ca13dc27c866b088d00d61f8856b000e15342738f531e4e302c6f9869301ba0242019c04b00a62d140198003000e18c401a858f148900d600385c70f5633cc841802507e2153c21084cf1ea217dc347800b0d2214444f780070a9e15ac2e387ab1be6123467990830336037406f8033026200d40318066806b037406f80070b8e1eb42a783f10ad60ef46ad8219022204546b587c70d7e1b84375842d04521bc41a8803480c70a9400380090262153c2b585c70f5637cc2468cf32106066c3d6865f006618c47498a431086018a033c0070262171c3d58cf3210606443d68717006600c4033867f02ea1acc28487e703b9019e003854f0ad6171c3d58df3091a33cc841819b0f5a197c01988b7166a018e17284f900d605941ab835f01a5014e0018ae119e61eac0708007028e002c7298bb114161a3c34a88f10fee00245c08baf17460f641ae867f0abe37bc225404b932a000c4da800700a626ac36e82a5203a001c4ce89a513660fcc0258eb9001d014e4d8800700c200241ec8003136a15ac2a7901d133a0ef402980b9136643446ab867f0c8a26943238183178625ea030c00b1295017611189a50cb22dea02cc00704462aa44d2834b16f501561e88061024a0d046f88ea1037d0146003804582260022021c717018100fe5249007168900c651f83c5021500b6528881516e500ae4a5831713c5000e003800300de002200fc0070012277478289c0802f01644d4400f800e29a44af8a49028e287a006c005000f1b54003800d001e41bc01f400f8dae001c00f800d065e00a41fe86d516c63d243408f4d01d614f42a0800f0cca081c14e8d051fd20d1410880fd0df6092416680aa801f003401880070056005c075801f065e00a4007840b008629bc04e402b801a003c4d5401f8dae0034007801f000e2d8c07780171e92152c36a8d65173600ac0be8b951e9a18ec2b5906f006202d4096868100a22e3404e81f1011a400c599815101aa0cd40f9811880570e84019401f801a00aa00bc16d001b005c36a800d083602840e8400d802e001c006904103f5005e00b8f4b000e2a8200bc0070daa005c00f802d01ae01142a683a1075a00ca022c0070daa12041d08e43006500b60038386803f1b5400f8007079e349456b401f803e001c03e401f803e005c003803301920a94007805d1a3a02b486882ae803f005c003803315c21c8c38b8007149e3c1c57e4017800e003c4ce40078dae1b5400b800f000e102c037822f0ace00b42eb806302da043c0dc8030800f005c0758017008a0cbc15486d500aa001c01885631de23b4400f8f191a3a015e0b3857d045a140439580a5029d001e01680170dae15a40b68006808f181c1c840458ad60aa400b834d0daa00b402b83db1de23abc022835d0cea18ec03180550dae2e5402380b7025a0ba45c68b3b012e189c56d84850d6a12bc224861080c7005c36b8b9a80af00b42b5801700623c1c38a871719e61eb402b809900aa1b5c8418b8d012e097a02bc02d002e00c4783871519e62b8436a80550dae41f48418b3b1736036c0c8835d20020ebc1d981df050a09f41814055802e1b5c56e402d802e00ae0078102802f002c0158055079e005c36a802d00ae297c69289ef0a9a003c02783a100d9015e00b89d680ab002c00b800f138e154401689030e2e1eb42b4804f0b0500b61528017141900ae00b800b001e252a00bc34d001e1b542bf83cf002e3dc42b18eaf1a3a104473c805d09c6373c7c18fc121de42240528dd2802f42540168017054a3d2c536854d095229241d08a1e802f00b41e7800f0aa20a947a5805700aa058c48187150e321c5c3c787ad0ad2005c548802b1571005e481871519e61544570802515e6005c0f840558ad22d245d788150e2a33cc02a40579e0e1c5c3d6805700c60044021856901322a6455a8ab9157e0a541f781a70fae2aa2031cf070e2e1eb438a8cf3001e1b542b58ae101320094021907d21062cfc5a680db0322112477184a70b3614fc0c740579e0e1c546798569169201567f58abc805b003c15280550ad20d3436a802d08223abc68e8e790c7602b402e89b1025a26b2016c00f079e1b540168d2512f500b6007895f054a015448187170f5a1c643c7871502c6414c2b4802d1362015c015c02b03e1015e0078988805b110400782a500aa240c38a83c5132a00b44d24055801e26ca00fcce702ea3b7c1d781e10b1636f4059801e8087159c003402d852a14ba015c4e7198e160a00ec5611b71005e2b38ca28023136455c400f801e1b5471b8017001e004436a8411064a006c56b4017802e000c00780170daa104400e8e55079e38741368a271e9615a454184811f1a0f74152802b207e1c54679820118920de456c402b82c62b9200ecf191a3a030c0978436802f003c00886d5032d003e36b801d00221b5400b8b9516c6006c8378d650d023d340078031173618ec20586b7017a03ec2b48de3025a02a45c6401781d600741a686d5002e00c401685d717363cec197856912061c5467980430baa142c29f84a70055010e0c881b304020fa45bd402d803a) (ReplayFast.packedGroup 6 0x6c1fa831d004e001c004800f063a00940068d2d0f561fa472083951535006e00680130aa2001c2b485850f561fa40128e4116ae003c7ef800d000e007400d899b06962d7200ec00d1541006e006800f05be001c00d834b100604fa00dc00d16c5004e0068003149d00360038005001a0a940098569001a000c003801b003a15442c287ab0f5a1fa438b8f1b00563c14318802d003e0e5c4ed402d800e07c472089f68057250c1cb8940803b0034009801b0056007411183990ad2000c4df8397003d00ae0018937073a256200ec1f1003a000c005804d00610076001800b126d006e0038025003600747b286310f561fa47208b80803b006c0128007000612a42c487ab0f5a1fa438b8e4100b9006e003800907b200942b4855f0006414c2c287ab0f5a1edc3f487170eda39044ab899f078a40fc1f284b3080e054c347867f1aae0c3c28386b30c8a05ec27587bc80270034152801b000e002c00980610c62282a009c0030016053400989c08037003400d800f000e00242a880251eca1eb438b903f02a61eac14e83d907f2157c00e86310cfe1b2413986450a0e060c27586b30eba181c310805316aa29f200ec0070012003c2a880251eca1eb438b903f02a61eac14e83d907f2157c33f8d5704e61914283818309d61acc3ae86070c42014c5aa89608037001c00483d9001a157c001867f1aae09cc32281831bde1acc3ae8621144d005e34782670cfe06046ab401387ca0ef42b48003001e001c2598c0b1ab61a3c1ce89b90c960c3c305400d8006418400385690b0a1eac3d687b70fd21c5c3b6800d07ca12cc605868f0c96001c20080131c82017400383e5077a101c187800b001e182c4eb816f04ce0fe4003800901120f6414e8d470eba0b6402082d4801b000c83080070ad216143d68717001a004e0058003004a07c4078400d8006418400385690b0a1eb438b87ab0fd2002c720800d0026005c4df89410c6227da00bc3cf001e0fd40038009063a3ce2009c02d002d0036220800320c2001c2b485850f5a1c5c02180168007002c006810d0006163c019801b00b6013c009801d0a9e27c41cb89f6803b0f940038f510d2a27ea009c01b001a0434027803300b6007401589f30096004a00ec02f00360034086804f00660f9402d800f000e00ec01589f3077a0074203403b9a3a0fe402f81331502099433f901319e2274a019c01b07b6003c50086dd047900c6003820d006627f2017c381001d006e006801b005e00ec01883e5001e001c00483a5002200f42a787811ebe2a7201ec00f000e00241d280251ea21a5415c8a9a807700c4200800f000e00241d2810d072e00bc02c4035800e2ab485c80339a9a171a018c00f000e00241d28033002200bc01840338a9e1e047b88aac806300942b3800f000e00241d285870f561fa46a590b8803700340178025000e407400d854f170100760038f7f0ed5006e0128007203a230c00d800700120434007801d00621dcc06b4031801e0fe40128567000e002414e806f0afe23f41358fc90b0e192c34780db0f560c34679826504ce420c0c885110eb602242458101002a00cc0ff401d821a006c00783f9000e0fc40128009053a0b7c00e803109b200d45d74031801e001c47e8fc90026192c06d85c2805f00c4007401b804a001c80e88c3004a0fc40038567001e002414e810d00de15fc1fc801b02da161c2108f51099e1eac06d868f0c9633cc5aa908304ca099c0c88101002a0224017803380f205c40ee40318ac6001c004802984e600c200dc31d09710036006894b001e001c004801b074a00942b182730572259c80e8031132d0076003800907ae00740638b9902ea15840078109005e16cc34780f51ea2020c868401b869a003c003800907ae158c749827300520e5c00d867f02ea00745cc8d570a12031c6d886610f7613b403c85b3010a03d44bb401b800e002400783a5072e006c01889688037001c004800f135e006c38b839700ba00c60808563053a0f5c1fc805f1a8e28742d9821d04ca041c2d84029800e002474989aa804b001c004800103e1003e00580251e96003a012c03b007a00cc057810d0ad200cc0078029000e00942c387ad0e2e00fc018403d8066001c0028994807700cc007805113dd00ce005800f1e9600f401d803d008a00ca029c1ab072100ce086800707de15a4007802900a600cc1cb87650ed61fa43b186cf0b8e1fdc3478007001207c44788b81175e2e8c1ec855f0cfe0fec0d5839308960d72029c00f0052010e0038a610c622e5201ec045007a001c0028060807b001c000800903e2003c01489ab072e257c4d28f0f020a03fc02189b30cfe042409481e1038e00f42844043800e010a022c00f1222003c0228051007704342b4800f00522804027803b0097153c5054045801a003c003804500c1010e02189028077001c1f08372801f00340074023800e286c50b84d90545006e2b580070831003e025801b00062afc003802300222a641f78ab90a9e3d4434a8aa90b8e1edc3b687ab19e601b4118803b154218c4007404b8036000c55e806d15320fbc55f8ab90a9e001c01180111ea21a5455485c70f6e1db43d687170f5633cc2b4803b001e043c8068247154100ee003800915320ae47498aa1007600ce1de8432804725c400dc0330046006c025805b000e)) (q (ReplayFast.packedGroup 5 0x6cc2bc86a106e201c43ea8f3d1dfa00e401b4027802a003400380290005007e013905d003d009e7898027002100a61ce801e804b10040124027802e0034000839d004900660078018802b003c00b801180221b6c008855b002a43b44b84015802a39ac008401580221b6c0138015134a0e5c4d540158052257c0138807002a26cc1ae85d707620ebc4c489b1089e029c38a897b132a33cc5df8d9c802b00442ad802912be009c481871519e6420c83e819101b600ac4c4897b002a00b43718994805b00a44af89ab07c6009c14a808f136100ae28582730b6a1a7c023815a805300a4002894a8053009c014839d135500a601380110dbe0f3c1cc8e1d1349009e0068ea70021009636d86dd0005006636a800100210036006855b00310006000811c804700045dc402180022b0200fc001142500760008ae8803700045c440199cbe000436d8b6e802f0004051400f80020062002c00f000200142c78563033a26da007c00f000a163c2b1819d0005003e002858f0456003c00080050b1e171478683e507b6158c08e80170daa1d947c187e90116192c7618ac0802f000408e86d508462c8a00ac30f0e8e04f2007c0050b1e033c002858f001e0e140808ee104b61ea4010400f800a163c06780050b1e019400782f71a39003e002858f070a0f5c0fc825b0a523bf43ea81f708aa05c40b381fe800b3b9c0028e7b0db600160008b6f001e4254002400f8002000c79180010006001410f800f00222b04009c001023a1b541f284130eca01d45914011800226da007c0050ac600a2002ce9d000a3b9c006c00116dd002e2b788d4800b00142bb80050a1e002c68e83db0ac63e0c0528fc121123b440b38f191d5615f402b85490716198c27990ef0d66370423a80148017044c002c0051d3a00260008b4e800b3a740008005158200042b683bd136e000408e86d511a900160028e61000a001e00085a2800b3a74001cba10003003c69680030012001c002804900b6003c20d800100161544012800d0026004402c869504d5004e003800500b600044b8400d800a016c012800700020124007841b006a25aa004c007000a016c0008049001e106c012901d00160162001c00500b6009400380010092003c20d8003001a28644a6800907ca0564011400d800a001c02d8025203a088c005c00500b6001c024800f0013017c02a4005800e0014006807d0026005c0128567000e1544005800d01ae161c3d587e9001239045ab4017801a2672004c0070012003c00b8fdf0039005e1ec800f07f21fa414e80071ef6005c5aa400b8016006c00689f28037004c2a880070ad216140078009053a) (ReplayFast.packedGroup 2 0x3800100060012000c5750001001e36d8000800b165400040038ab600060078011000200940088017001a001400d8397000500160078011000e000c00f80210032005400683bd000a008c00580090026100c00e4005800e003c00a8027000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27016 : (runProg 6 (evenMask 217) (s27016,get4 s27016 0) p27016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h63 h80 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s27016 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3984,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z5008 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1606,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1606,Z1606⟩,(R u113 Z2602 113)⟩,⟨⟨Z175,Z4235,Z175,Z175⟩,⟨Z1028,(R Z5203 u20 20),Z1028,Z1028⟩,⟨(R Z1865 u108 108),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u103 Z342 103),Z4532,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1194,(R Z5445 u102 102),Z1194,Z1194⟩,Z2182,Z3382⟩,⟨⟨Z504,Z4801,Z504,Z504⟩,⟨Z1375,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1375,Z1375⟩,(R Z2456 u44 44),Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5073 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7196 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2663 124)⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R (R Z7549 u44 44) u108 108),Z1936,Z1936⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1232,(R (R Z5495 u56 56) u120 120),Z1232,Z1232⟩,Z2235,Z3460⟩,⟨⟨Z536,(R Z4840 u102 102),Z536,Z536⟩,⟨(R (R u28 (R Z1439 u20 20) 28) u60 60),(R (R Z5743 u56 56) u120 120),(R (R u28 (R Z1439 u20 20) 28) u60 60),(R (R u28 (R Z1439 u20 20) 28) u60 60)⟩,(R u49 Z2497 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z5106 u102 102),Z927,Z927⟩,⟨(R Z1786 u39 39),(R (R Z7407 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z270,(R (R Z4406 u56 56) u120 120),Z270,Z270⟩,⟨Z1119,(R (R Z5303 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u103 Z2016 103),(R (R Z7748 u44 44) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R Z405 u80 80),Z4739,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),(R Z5552 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2315 109),Z3524⟩,⟨⟨Z558,Z4910,Z558,Z558⟩,⟨(R u29 Z1503 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2517 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4171,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z971,(R (R Z5144 u56 56) u120 120),Z971,Z971⟩,⟨Z1821,(R (R Z7433 u16 16) u80 80),Z1821,Z1821⟩,(R u113 Z2928 113)⟩,⟨⟨Z308,Z4471,Z308,Z308⟩,⟨Z1152,(R (R Z5385 u20 20) u102 102),Z1152,Z1152⟩,(R u103 Z2065 103),(R u124 Z3309 124)⟩,⟨⟨Z477,(R Z4768 u20 20),Z477,Z477⟩,⟨Z1332,Z5603,Z1332,Z1332⟩,(R u109 Z2362 109),Z3596⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4961,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1555 29),(R (R Z6934 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2552 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z5024 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z7099,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2612 113)⟩,⟨⟨Z180,(R Z4254 u20 20),Z180,Z180⟩,⟨(R Z1037 u92 92),Z5210,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1870 u108 108),(R (R Z7475 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u103 Z346 103),(R (R Z4537 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1198,(R (R Z5450 u56 56) u120 120),Z1198,Z1198⟩,(R Z2186 u108 108),Z3392⟩,⟨⟨Z508,(R (R Z4809 u56 56) u120 120),Z508,Z508⟩,⟨Z1406,(R (R Z5698 u56 56) u120 120),Z1406,Z1406⟩,(R (R Z2460 u16 16) u44 44),Z3679⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z903,Z5088,Z903,Z903⟩,⟨Z1729,(R (R Z7275 u44 44) u108 108),Z1729,Z1729⟩,(R Z2677 u120 120)⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z5254 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1945,(R (R Z7590 u44 44) u108 108),Z1945,Z1945⟩,(R u124 Z3080 124)⟩,⟨⟨Z385,(R (R Z4659 u56 56) u120 120),Z385,Z385⟩,⟨Z1239,Z5521,Z1239,Z1239⟩,(R Z2239 u108 108),Z3465⟩,⟨⟨Z543,Z4852,Z543,Z543⟩,⟨(R u29 Z1473 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2503 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4143,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R (R Z5111 u56 56) u120 120),Z932,Z932⟩,⟨(R u103 Z1796 103),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z284,Z4424,Z284,Z284⟩,⟨Z1133,(R Z5321 u20 20),Z1133,Z1133⟩,⟨(R u103 Z2025 103),(R (R Z7753 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u65 Z440 65),Z4745,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3533⟩,⟨⟨Z564,Z4922,Z564,Z564⟩,⟨(R u93 Z1527 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2522,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4176 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z982,(R (R (R Z5161 u56 56) u102 102) u120 120),Z982,Z982⟩,⟨Z1831,(R (R Z7449 u16 16) u80 80),Z1831,Z1831⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z326 u39 39),(R (R Z4497 u56 56) u120 120),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1160,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1160,Z1160⟩,(R u109 Z2110 109),Z3321⟩,⟨⟨Z488,Z4772,Z488,Z488⟩,⟨(R Z1354 u92 92),(R (R Z5634 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u63 (R u45 Z2385 45) 63),Z3617⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4968,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2556 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z776 u77 77),(R (R Z5043 u56 56) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z7156 u44 44) u108 108),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2616 113)⟩,⟨⟨Z184,(R Z4266 u20 20),Z184,Z184⟩,⟨(R Z1041 u92 92),(R (R Z5218 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1894 u39 39),(R (R Z7483 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u63 Z3011 63)⟩,⟨⟨Z356,Z4564,Z356,Z356⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,Z2205,Z3422⟩,⟨⟨Z512,(R Z4817 u102 102),Z512,Z512⟩,⟨(R Z1410 u92 92),(R Z5719 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2482 u108 108),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R Z5093 u102 102),Z908,Z908⟩,⟨Z1753,(R (R Z7301 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2713 113)⟩,⟨⟨Z260,(R (R Z4356 u56 56) u120 120),Z260,Z260⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨Z1949,(R (R Z7616 u44 44) u108 108),Z1949,Z1949⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z392,(R (R Z4694 u56 56) u120 120),Z392,Z392⟩,⟨(R Z1251 u120 120),(R (R Z5528 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u45 Z2298 45),Z3491⟩,⟨⟨Z547,(R (R (R Z4872 u56 56) u102 102) u120 120),Z547,Z547⟩,⟨(R u93 Z1485 93),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2509 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z958 u20 20),Z5127,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,(R (R Z7425 u16 16) u80 80),Z1800,Z1800⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R Z295 u102 102),Z4444,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1140,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1140,Z1140⟩,⟨(R u103 Z2029 103),(R (R Z7799 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R Z455 u77 77),Z4753,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u28 Z1310 28),Z5587,(R u28 Z1310 28),(R u28 Z1310 28)⟩,(R u45 Z2333 45),Z3545⟩,⟨⟨(R u28 Z573 28),Z4930,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1531 93),(R (R Z6863 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2527 49),Z3830⟩⟩,⟨⟨⟨Z156,Z4203,Z156,Z156⟩,⟨Z986,(R (R Z5179 u56 56) u120 120),Z986,Z986⟩,⟨Z1847,(R (R Z7460 u16 16) u80 80),Z1847,Z1847⟩,(R Z2971 u62 62)⟩,⟨⟨Z331,Z4516,Z331,Z331⟩,⟨Z1172,Z5426,Z1172,Z1172⟩,(R u109 Z2122 109),Z3330⟩,⟨⟨Z496,(R (R Z4780 u56 56) u120 120),Z496,Z496⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,(R u63 (R u45 Z2398 45) 63),Z3633⟩,⟨⟨Z715,(R Z4982 u102 102),Z715,Z715⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6945 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2577 49),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4065,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5062,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7190 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z188,(R Z4295 u20 20),Z188,Z188⟩,⟨(R u29 Z1051 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1928,(R (R Z7505 u44 44) u108 108),Z1928,Z1928⟩,(R u124 Z3028 124)⟩,⟨⟨Z365,(R Z4596 u102 102),Z365,Z365⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5475 u102 102),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R Z2212 u44 44),Z3454⟩,⟨⟨Z522,Z4827,Z522,Z522⟩,⟨(R u28 Z1416 28),Z5733,(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R (R Z2486 u80 80) u108 108),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4108 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,(R (R Z5098 u56 56) u120 120),Z923,Z923⟩,⟨(R Z1761 u102 102),(R (R Z7399 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2731 u125 125)⟩,⟨⟨Z264,Z4378,Z264,Z264⟩,⟨Z1114,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2008 103),(R (R Z7671 u44 44) u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z401 u80 80),Z4734,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1255 29),Z5537,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2306 45),Z3500⟩,⟨⟨Z554,(R Z4905 u20 20),Z554,Z554⟩,⟨(R u93 Z1493 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2513 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,(R (R Z5134 u56 56) u120 120),Z967,Z967⟩,⟨Z1811,(R (R Z7429 u16 16) u80 80),Z1811,Z1811⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z299 u102 102),(R (R Z4454 u56 56) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1145,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1145,Z1145⟩,⟨Z2045,(R (R Z7824 u44 44) u108 108),Z2045,Z2045⟩,(R (R (R Z3290 u56 56) u60 60) u62 62)⟩,⟨⟨Z471,Z4757,Z471,Z471⟩,⟨(R u28 Z1321 28),Z5598,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u109 Z2356 109),Z3589⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4952,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6886 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2532 49),Z3850⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4212,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1021,(R Z5195 u20 20),Z1021,Z1021⟩,⟨Z1856,(R (R Z7464 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z2976 124)⟩,⟨⟨(R u103 Z335 103),Z4525,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1183,(R Z5434 u102 102),Z1183,Z1183⟩,(R Z2158 u44 44),Z3339⟩,⟨⟨Z500,(R Z4788 u20 20),Z500,Z500⟩,⟨(R u28 Z1368 28),Z5658,(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u109 (R u103 Z2419 103) 109),Z3649⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4995,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7017 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2588 49),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3997,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5017 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u28 Z1613 28),(R (R Z7078 u16 16) u80 80),(R u28 Z1613 28),(R u28 Z1613 28)⟩,(R u113 Z2603 113)⟩,⟨⟨Z176,(R (R Z4238 u56 56) u120 120),Z176,Z176⟩,⟨Z1031,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1866 u108 108),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z2986 124)⟩,⟨⟨Z343,Z4534,Z343,Z343⟩,⟨Z1195,Z5447,Z1195,Z1195⟩,(R Z2183 u108 108),Z3384⟩,⟨⟨Z505,Z4802,Z505,Z505⟩,⟨Z1400,Z5687,Z1400,Z1400⟩,(R (R Z2457 u16 16) u44 44),Z3672⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5082 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7198 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z2668 124)⟩,⟨⟨(R u65 Z226 65),Z4326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z5247,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R (R Z7550 u44 44) u108 108),Z1937,Z1937⟩,Z3045⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1233,(R (R Z5499 u56 56) u120 120),Z1233,Z1233⟩,(R Z2236 u108 108),Z3462⟩,⟨⟨Z539,Z4842,Z539,Z539⟩,⟨(R u29 Z1468 29),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2499 49),Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z5108,Z928,Z928⟩,⟨(R Z1787 u39 39),(R (R Z7408 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2757 u56 56)⟩,⟨⟨Z275,(R (R Z4408 u56 56) u120 120),Z275,Z275⟩,⟨Z1121,(R Z5313 u20 20),Z1121,Z1121⟩,⟨(R u103 Z2021 103),(R (R Z7749 u44 44) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u1 Z408 1),Z4740,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R Z5554 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2318 109),Z3527⟩,⟨⟨Z559,(R Z4912 u102 102),Z559,Z559⟩,⟨(R u29 Z1505 29),Z6771,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2518 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z972,(R (R Z5153 u56 56) u120 120),Z972,Z972⟩,⟨Z1822,(R (R Z7444 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2933 113)⟩,⟨⟨Z314,Z4487,Z314,Z314⟩,⟨Z1154,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),Z1154,Z1154⟩,(R (R Z2082 u102 102) u120 120),Z3317⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨Z1341,(R (R Z5604 u56 56) u120 120),Z1341,Z1341⟩,(R u126 (R u109 Z2365 109) 126),Z3613⟩,⟨⟨Z671,(R (R Z4962 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1556 29),(R (R Z6936 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2553 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4035 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R (R Z5025 u56 56) u102 102) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1654 u92 92),(R (R Z7100 u44 44) u108 108),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2613 113)⟩,⟨⟨Z181,(R Z4258 u20 20),Z181,Z181⟩,⟨Z1038,(R Z5213 u102 102),Z1038,Z1038⟩,⟨Z1871,(R (R Z7479 u16 16) u80 80),Z1871,Z1871⟩,(R u126 Z2990 126)⟩,⟨⟨Z347,(R (R Z4538 u56 56) u120 120),Z347,Z347⟩,⟨Z1199,(R Z5455 u102 102),Z1199,Z1199⟩,Z2187,Z3393⟩,⟨⟨Z509,Z4813,Z509,Z509⟩,⟨(R Z1407 u92 92),Z5710,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R (R Z2461 u16 16) u44 44),Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4087 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z5089,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1730,(R (R Z7294 u16 16) u80 80),Z1730,Z1730⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z244 u77 77),Z4352,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1098,Z5258,Z1098,Z1098⟩,⟨Z1946,(R (R Z7613 u44 44) u108 108),Z1946,Z1946⟩,(R u124 Z3083 124)⟩,⟨⟨Z386,(R (R Z4660 u56 56) u120 120),Z386,Z386⟩,⟨Z1241,Z5525,Z1241,Z1241⟩,(R Z2240 u108 108),Z3467⟩,⟨⟨Z544,(R (R Z4855 u56 56) u120 120),Z544,Z544⟩,⟨(R u29 Z1477 29),(R Z5796 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z3758⟩⟩,⟨⟨⟨Z87,Z4144,Z87,Z87⟩,⟨Z933,Z5115,Z933,Z933⟩,⟨(R u103 Z1797 103),(R (R Z7419 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2787⟩,⟨⟨Z285,Z4426,Z285,Z285⟩,⟨Z1134,(R Z5322 u20 20),Z1134,Z1134⟩,⟨(R u103 Z2026 103),(R (R Z7776 u44 44) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u63 Z3216 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4747 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5572,Z1304,Z1304⟩,Z2329,Z3534⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨(R u93 Z1528 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2524 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4190 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z983,Z5173,Z983,Z983⟩,⟨Z1834,(R (R Z7453 u16 16) u80 80),Z1834,Z1834⟩,Z2946⟩,⟨⟨Z328,(R (R Z4498 u56 56) u120 120),Z328,Z328⟩,⟨Z1167,(R Z5422 u102 102),Z1167,Z1167⟩,(R u109 Z2115 109),Z3323⟩,⟨⟨Z489,Z4773,Z489,Z489⟩,⟨(R Z1355 u92 92),Z5638,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 Z2386 45),Z3618⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4970 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2557 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4060 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,(R (R Z5047 u56 56) u120 120),Z830,Z830⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z7157 u44 44) u108 108),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2617 113)⟩,⟨⟨Z185,(R Z4268 u20 20),Z185,Z185⟩,⟨Z1042,Z5222,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7484 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u63 Z3016 63)⟩,⟨⟨Z357,(R (R Z4575 u56 56) u120 120),Z357,Z357⟩,⟨Z1204,(R (R Z5460 u56 56) u120 120),Z1204,Z1204⟩,Z2209,Z3427⟩,⟨⟨Z513,Z4819,Z513,Z513⟩,⟨(R Z1411 u92 92),(R Z5720 u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R (R Z2483 u80 80) u108 108),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4105 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z5095,Z920,Z920⟩,⟨Z1754,(R (R Z7303 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2714 113)⟩,⟨⟨Z261,Z4370,Z261,Z261⟩,⟨Z1111,(R (R Z5264 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1950,(R (R Z7617 u44 44) u108 108),Z1950,Z1950⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z395,(R (R Z4695 u56 56) u120 120),Z395,Z395⟩,⟨(R Z1252 u120 120),(R Z5533 u102 102),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u45 Z2299 45),Z3493⟩,⟨⟨Z548,(R (R Z4885 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1486 93),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2510 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4152,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),(R Z5129 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z7426 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z296 u102 102),Z4447,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1142,(R (R Z5343 u20 20) u102 102),Z1142,Z1142⟩,⟨Z2030,(R (R Z7801 u44 44) u108 108),Z2030,Z2030⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z459,Z4754,Z459,Z459⟩,⟨Z1315,(R Z5589 u102 102),Z1315,Z1315⟩,(R u45 Z2334 45),Z3566⟩,⟨⟨(R u28 Z579 28),(R (R Z4933 u56 56) u120 120),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u93 Z1532 93),(R (R Z6864 u44 44) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2528 49),Z3843⟩⟩,⟨⟨⟨Z159,Z4204,Z159,Z159⟩,⟨Z988,(R (R Z5183 u56 56) u120 120),Z988,Z988⟩,⟨Z1848,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1848,Z1848⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z332,(R Z4518 u102 102),Z332,Z332⟩,⟨Z1177,(R (R Z5427 u56 56) u120 120),Z1177,Z1177⟩,Z2133,Z3333⟩,⟨⟨Z497,(R Z4784 u20 20),Z497,Z497⟩,⟨(R Z1359 u92 92),(R Z5654 u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2409 109),Z3642⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4987 u56 56) u120 120),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6994 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2578 49),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4066,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5064 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7192 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z189,(R (R (R Z4298 u20 20) u56 56) u120 120),Z189,Z189⟩,⟨Z1065,Z5235,Z1065,Z1065⟩,⟨Z1930,(R (R Z7524 u44 44) u108 108),Z1930,Z1930⟩,(R u124 Z3029 124)⟩,⟨⟨Z369,(R Z4599 u102 102),Z369,Z369⟩,⟨Z1228,(R Z5476 u102 102),Z1228,Z1228⟩,(R Z2214 u44 44),Z3455⟩,⟨⟨Z525,Z4831,Z525,Z525⟩,⟨(R u28 Z1419 28),(R (R Z5734 u56 56) u120 120),(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R (R Z2487 u80 80) u108 108),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z5102,Z924,Z924⟩,⟨Z1762,(R (R Z7403 u16 16) u80 80),Z1762,Z1762⟩,Z2734⟩,⟨⟨Z265,(R Z4386 u102 102),Z265,Z265⟩,⟨Z1116,Z5293,Z1116,Z1116⟩,⟨(R u103 Z2009 103),(R (R Z7734 u44 44) u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u126 Z3197 126)⟩,⟨⟨Z402,Z4736,Z402,Z402⟩,⟨(R u29 Z1260 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3503⟩,⟨⟨Z555,Z4906,Z555,Z555⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z6716 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2514 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4164,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z968,(R Z5139 u102 102),Z968,Z968⟩,⟨Z1815,(R (R Z7430 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2902 49)⟩,⟨⟨Z300,(R (R Z4455 u56 56) u120 120),Z300,Z300⟩,⟨Z1146,(R Z5368 u20 20),Z1146,Z1146⟩,⟨Z2048,(R (R Z7826 u44 44) u108 108),Z2048,Z2048⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z472,(R Z4759 u102 102),Z472,Z472⟩,⟨(R u28 Z1322 28),(R Z5599 u102 102),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u126 (R u109 Z2358 109) 126),Z3591⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4954,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6902 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2549 113),Z3854⟩⟩,⟨⟨⟨Z172,(R Z4220 u102 102),Z172,Z172⟩,⟨Z1022,(R Z5197 u20 20),Z1022,Z1022⟩,⟨Z1857,(R (R Z7465 u16 16) u80 80),Z1857,Z1857⟩,(R u126 Z2978 126)⟩,⟨⟨(R u103 Z336 103),Z4527,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1190,Z5436,Z1190,Z1190⟩,(R Z2159 u44 44),Z3352⟩,⟨⟨Z501,(R (R (R Z4795 u20 20) u56 56) u120 120),Z501,Z501⟩,⟨(R u28 Z1369 28),(R (R Z5659 u56 56) u120 120),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u109 Z2421 109),Z3651⟩,⟨⟨(R Z722 u77 77),(R (R Z4998 u56 56) u120 120),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1591 93),(R (R Z7021 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2589 49),(R (R Z3959 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z750 u13 13),(R Z5022 u102 102),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u28 Z1624 28),(R (R Z7081 u16 16) u80 80),(R u28 Z1624 28),(R u28 Z1624 28)⟩,(R u113 Z2604 113)⟩,⟨⟨Z177,(R (R Z4239 u56 56) u120 120),Z177,Z177⟩,⟨Z1034,Z5208,Z1034,Z1034⟩,⟨(R Z1868 u108 108),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u103 Z344 103),Z4535,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1196,Z5448,Z1196,Z1196⟩,(R Z2184 u108 108),Z3385⟩,⟨⟨Z506,(R Z4804 u102 102),Z506,Z506⟩,⟨Z1402,(R (R Z5689 u56 56) u120 120),Z1402,Z1402⟩,(R (R Z2458 u16 16) u44 44),Z3674⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4078,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R Z5083 u20 20),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7201 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z2669 124)⟩,⟨⟨(R u65 Z227 65),(R Z4334 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5251,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z7551 u44 44) u108 108),Z1940,Z1940⟩,(R Z3051 u127 127)⟩,⟨⟨Z380,Z4652,Z380,Z380⟩,⟨Z1235,Z5509,Z1235,Z1235⟩,(R Z2237 u108 108),Z3463⟩,⟨⟨Z541,(R (R Z4845 u56 56) u120 120),Z541,Z541⟩,⟨(R u29 Z1469 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2500 49),Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z929,Z5109,Z929,Z929⟩,⟨(R Z1788 u39 39),(R (R Z7410 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u126 Z2769 126)⟩,⟨⟨Z276,Z4422,Z276,Z276⟩,⟨Z1128,(R Z5316 u20 20),Z1128,Z1128⟩,⟨(R u103 Z2022 103),(R (R Z7750 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u1 Z414 1),(R Z4742 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2319 109),Z3528⟩,⟨⟨Z560,Z4915,Z560,Z560⟩,⟨(R u29 Z1506 29),(R (R Z6781 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2519 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4174 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R Z5158 u102 102),Z979,Z979⟩,⟨Z1828,(R (R Z7445 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2934 113)⟩,⟨⟨Z317,Z4488,Z317,Z317⟩,⟨Z1155,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1155,Z1155⟩,Z2083,Z3319⟩,⟨⟨Z479,Z4770,Z479,Z479⟩,⟨Z1343,(R (R Z5613 u56 56) u120 120),Z1343,Z1343⟩,Z2382,Z3614⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4966,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6937 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2554 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4036 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z5038 u56 56) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7111 u44 44) u108 108),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2614 113)⟩,⟨⟨Z182,(R Z4262 u20 20),Z182,Z182⟩,⟨(R Z1039 u92 92),Z5215,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z1879 45),(R (R Z7481 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u126 Z2991 126)⟩,⟨⟨Z353,(R (R Z4539 u56 56) u120 120),Z353,Z353⟩,⟨Z1200,Z5457,Z1200,Z1200⟩,(R Z2188 u108 108),Z3395⟩,⟨⟨Z510,Z4814,Z510,Z510⟩,⟨(R Z1408 u92 92),(R (R Z5713 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2469,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z5090,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1731,(R (R Z7297 u16 16) u80 80),Z1731,Z1731⟩,(R u49 Z2693 49)⟩,⟨⟨Z247,(R (R Z4354 u56 56) u120 120),Z247,Z247⟩,⟨Z1101,(R Z5259 u102 102),Z1101,Z1101⟩,⟨Z1947,(R (R Z7614 u44 44) u108 108),Z1947,Z1947⟩,(R u124 Z3089 124)⟩,⟨⟨Z389,(R (R Z4679 u56 56) u120 120),Z389,Z389⟩,⟨Z1244,Z5526,Z1244,Z1244⟩,Z2241,Z3488⟩,⟨⟨Z545,(R (R Z4864 u56 56) u120 120),Z545,Z545⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5797 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2506 113),Z3759⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,⟨Z934,Z5122,Z934,Z934⟩,⟨(R u103 Z1798 103),(R (R Z7422 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u63 Z2802 63)⟩,⟨⟨Z287,(R Z4435 u102 102),Z287,Z287⟩,⟨Z1137,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1137,Z1137⟩,⟨(R u103 Z2027 103),(R (R Z7777 u44 44) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u63 (R Z3232 u61 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4751,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R Z5573 u56 56) u120 120),Z1307,Z1307⟩,(R u45 Z2330 45),Z3536⟩,⟨⟨Z567,Z4925,Z567,Z567⟩,⟨(R u93 Z1529 93),(R (R Z6841 u44 44) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2525 49),Z3824⟩⟩,⟨⟨⟨Z139,Z4194,Z139,Z139⟩,⟨Z984,(R (R Z5174 u56 56) u120 120),Z984,Z984⟩,⟨(R Z1839 u44 44),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z329,(R (R Z4499 u56 56) u120 120),Z329,Z329⟩,⟨Z1169,Z5424,Z1169,Z1169⟩,(R u109 Z2116 109),Z3325⟩,⟨⟨Z491,(R Z4775 u102 102),Z491,Z491⟩,⟨(R Z1356 u92 92),(R (R Z5639 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u63 (R u45 Z2394 45) 63),Z3619⟩,⟨⟨(R Z696 u13 13),Z4974,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1567 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2558 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5058,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z7180,Z1659,Z1659⟩,Z2626⟩,⟨⟨Z186,(R Z4270 u20 20),Z186,Z186⟩,⟨(R u29 Z1044 29),Z5228,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7485 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u63 Z3018 63)⟩,⟨⟨Z359,(R (R Z4576 u56 56) u120 120),Z359,Z359⟩,⟨Z1209,Z5466,Z1209,Z1209⟩,(R Z2210 u44 44),Z3451⟩,⟨⟨Z518,(R (R Z4822 u56 56) u120 120),Z518,Z518⟩,⟨Z1412,(R (R (R Z5721 u56 56) u102 102) u120 120),Z1412,Z1412⟩,(R (R Z2484 u80 80) u108 108),Z3716⟩⟩,⟨⟨⟨Z61,(R (R Z4106 u56 56) u120 120),Z61,Z61⟩,⟨Z921,Z5096,Z921,Z921⟩,⟨(R Z1759 u102 102),(R (R Z7306 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2719 113)⟩,⟨⟨Z262,Z4376,Z262,Z262⟩,⟨Z1112,(R (R Z5273 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u103 Z2004 103),(R (R Z7645 u44 44) u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z398,(R (R Z4696 u56 56) u120 120),Z398,Z398⟩,⟨(R Z1253 u120 120),Z5535,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u45 Z2302 45),Z3495⟩,⟨⟨Z550,(R (R Z4890 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1489 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2511 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4156 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z5131,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1809 103),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z297 u102 102),Z4448,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1143,(R Z5347 u20 20),Z1143,Z1143⟩,⟨Z2041,(R (R Z7802 u44 44) u108 108),Z2041,Z2041⟩,Z3264⟩,⟨⟨Z465,Z4755,Z465,Z465⟩,⟨Z1316,Z5593,Z1316,Z1316⟩,(R u45 Z2336 45),Z3582⟩,⟨⟨Z593,(R Z4938 u20 20),Z593,Z593⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6865 u44 44) u108 108),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2529 49),Z3845⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4210,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1016,(R Z5193 u20 20),Z1016,Z1016⟩,⟨Z1850,(R (R Z7462 u16 16) u80 80),Z1850,Z1850⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u103 Z333 103),(R Z4519 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1178,Z5431,Z1178,Z1178⟩,Z2136,Z3335⟩,⟨⟨Z498,(R Z4785 u20 20),Z498,Z498⟩,⟨Z1360,Z5656,Z1360,Z1360⟩,(R u109 (R u103 Z2410 103) 109),Z3644⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4991,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z7009 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2579 49),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5068,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7194 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z5238 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,(R (R Z7547 u44 44) u108 108),Z1931,Z1931⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z374 u16 16),(R Z4603 u102 102),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1229,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1229,Z1229⟩,Z2230,Z3456⟩,⟨⟨Z530,(R (R Z4834 u56 56) u120 120),Z530,Z530⟩,⟨(R u28 Z1425 28),Z5738,(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R u49 Z2492 49),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,Z5103,Z925,Z925⟩,⟨(R Z1763 u102 102),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2753⟩,⟨⟨Z267,Z4400,Z267,Z267⟩,⟨Z1117,(R (R Z5294 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u103 Z2013 103),(R (R Z7741 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z403 u80 80),Z4737,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1261 29),Z5546,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2313 109),Z3506⟩,⟨⟨Z556,Z4907,Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2515 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,Z5141,Z969,Z969⟩,⟨Z1818,(R (R Z7431 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2921 113)⟩,⟨⟨Z302,(R (R Z4456 u56 56) u120 120),Z302,Z302⟩,⟨Z1147,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1147,Z1147⟩,⟨(R u103 Z2061 103),(R (R Z7828 u44 44) u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z475,Z4761,Z475,Z475⟩,⟨(R u28 Z1323 28),Z5601,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u109 Z2359 109),Z3594⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4955,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1553,(R (R Z6932 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2550 113),Z3855⟩⟩,⟨⟨⟨Z173,Z4227,Z173,Z173⟩,⟨Z1025,(R (R Z5199 u20 20) u102 102),Z1025,Z1025⟩,⟨Z1860,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1860,Z1860⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z340,Z4528,Z340,Z340⟩,⟨Z1191,(R (R Z5439 u56 56) u120 120),Z1191,Z1191⟩,Z2161,Z3357⟩,⟨⟨Z502,Z4799,Z502,Z502⟩,⟨(R u28 Z1370 28),(R (R Z5668 u56 56) u120 120),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u109 (R u103 Z2423 103) 109),Z3656⟩,⟨⟨Z724,(R Z5003 u102 102),Z724,Z724⟩,⟨(R u93 Z1593 93),(R (R Z7070 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2590 49),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4033 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z767,(R Z5023 u102 102),Z767,Z767⟩,⟨(R Z1630 u16 16),(R (R Z7088 u44 44) u108 108),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2605 113)⟩,⟨⟨Z178,(R (R Z4240 u56 56) u120 120),Z178,Z178⟩,⟨(R Z1036 u92 92),Z5209,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1869 u108 108),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u103 Z345 103),Z4536,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1197,Z5449,Z1197,Z1197⟩,(R Z2185 u108 108),Z3390⟩,⟨⟨Z507,Z4806,Z507,Z507⟩,⟨Z1403,(R (R Z5694 u56 56) u120 120),Z1403,Z1403⟩,(R Z2459 u16 16),Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z900,(R (R (R Z5084 u20 20) u56 56) u120 120),Z900,Z900⟩,⟨Z1723,(R (R Z7250 u44 44) u108 108),Z1723,Z1723⟩,(R u124 Z2674 124)⟩,⟨⟨(R u65 Z232 65),(R Z4336 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,Z5253,Z1091,Z1091⟩,⟨Z1943,(R (R Z7571 u44 44) u108 108),Z1943,Z1943⟩,(R u124 Z3079 124)⟩,⟨⟨Z382,Z4655,Z382,Z382⟩,⟨Z1238,(R (R Z5517 u56 56) u120 120),Z1238,Z1238⟩,(R Z2238 u108 108),Z3464⟩,⟨⟨Z542,(R Z4850 u102 102),Z542,Z542⟩,⟨(R u29 Z1470 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2502 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,Z5110,Z931,Z931⟩,⟨Z1789,(R (R Z7411 u16 16) u80 80),Z1789,Z1789⟩,(R u126 Z2778 126)⟩,⟨⟨Z281,Z4423,Z281,Z281⟩,⟨Z1131,(R (R Z5318 u20 20) u102 102),Z1131,Z1131⟩,⟨(R u103 Z2024 103),(R (R Z7751 u44 44) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u65 Z434 65),Z4744,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z5566,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2322 109),Z3531⟩,⟨⟨Z562,(R (R Z4917 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1508 29),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2521 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4175 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,(R Z5159 u102 102),Z980,Z980⟩,⟨Z1830,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1830,Z1830⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z323 u39 39),Z4495,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1158,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1158,Z1158⟩,(R u45 Z2084 45),Z3320⟩,⟨⟨Z486,Z4771,Z486,Z486⟩,⟨Z1350,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1350,Z1350⟩,(R u45 Z2383 45),Z3615⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4967,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2555 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z5042,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z7154 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2615 113)⟩,⟨⟨Z183,(R Z4264 u20 20),Z183,Z183⟩,⟨(R Z1040 u92 92),Z5217,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u45 Z1880 45),(R (R Z7482 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2999⟩,⟨⟨Z354,(R (R Z4540 u56 56) u120 120),Z354,Z354⟩,⟨Z1201,Z5458,Z1201,Z1201⟩,Z2189,Z3399⟩,⟨⟨Z511,Z4815,Z511,Z511⟩,⟨(R Z1409 u92 92),(R Z5718 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2475,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),Z5091,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1735,Z1735⟩,(R u113 Z2708 113)⟩,⟨⟨Z256,(R (R Z4355 u56 56) u120 120),Z256,Z256⟩,⟨Z1107,Z5261,Z1107,Z1107⟩,⟨Z1948,(R (R Z7615 u44 44) u108 108),Z1948,Z1948⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z391,(R (R Z4680 u56 56) u120 120),Z391,Z391⟩,⟨(R Z1250 u120 120),Z5527,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u45 Z2297 45),Z3489⟩,⟨⟨Z546,(R Z4869 u102 102),Z546,Z546⟩,⟨(R u93 Z1484 93),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4147,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z5123 u56 56) u120 120),Z936,Z936⟩,⟨Z1799,(R (R Z7424 u16 16) u80 80),Z1799,Z1799⟩,(R u63 Z2805 63)⟩,⟨⟨Z290,Z4442,Z290,Z290⟩,⟨Z1139,(R Z5329 u20 20),Z1139,Z1139⟩,⟨(R u103 Z2028 103),(R (R Z7798 u44 44) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨(R u65 Z447 65),(R Z4752 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1309 28),(R (R Z5577 u56 56) u120 120),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u45 Z2331 45),Z3540⟩,⟨⟨(R u28 Z568 28),Z4926,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6849 u44 44) u108 108),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2526 49),Z3825⟩⟩,⟨⟨⟨Z141,Z4198,Z141,Z141⟩,⟨Z985,Z5178,Z985,Z985⟩,⟨(R Z1840 u44 44),(R (R Z7457 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u103 Z330 103),(R (R Z4500 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1170,Z5425,Z1170,Z1170⟩,(R u109 Z2121 109),Z3327⟩,⟨⟨Z492,Z4777,Z492,Z492⟩,⟨(R Z1357 u92 92),(R (R Z5643 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u45 Z2395 45),Z3620⟩,⟨⟨Z714,(R (R Z4975 u56 56) u120 120),Z714,Z714⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6943 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2574,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5061,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7189 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z187,(R Z4293 u20 20),Z187,Z187⟩,⟨(R u29 Z1050 29),Z5230,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1925,(R (R Z7494 u44 44) u108 108),Z1925,Z1925⟩,(R Z3023 u60 60)⟩,⟨⟨Z363,(R Z4595 u102 102),Z363,Z363⟩,⟨Z1215,(R (R Z5469 u56 56) u120 120),Z1215,Z1215⟩,(R Z2211 u44 44),Z3452⟩,⟨⟨Z519,Z4826,Z519,Z519⟩,⟨(R u28 Z1414 28),Z5732,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2485 u80 80),Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4107 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5097,Z922,Z922⟩,⟨(R Z1760 u102 102),(R (R Z7380 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2720 113)⟩,⟨⟨Z263,Z4377,Z263,Z263⟩,⟨Z1113,(R Z5278 u102 102),Z1113,Z1113⟩,⟨(R u103 Z2007 103),(R (R Z7670 u44 44) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R Z400 u80 80),Z4733,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,Z5536,Z1254,Z1254⟩,(R u45 Z2303 45),Z3498⟩,⟨⟨Z551,(R (R Z4894 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1490 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2512 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z962,Z5133,Z962,Z962⟩,⟨(R u103 Z1810 103),(R (R Z7428 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R Z298 u102 102),Z4451,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1144,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1144,Z1144⟩,⟨Z2043,Z7811,Z2043,Z2043⟩,(R u63 Z3274 63)⟩,⟨⟨Z466,Z4756,Z466,Z466⟩,⟨Z1317,(R (R Z5594 u56 56) u120 120),Z1317,Z1317⟩,(R u45 Z2338 45),Z3585⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4948 u20 20) u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1534 93),(R (R Z6868 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2531 49),Z3847⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4211,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1019,(R Z5194 u20 20),Z1019,Z1019⟩,⟨Z1854,(R (R Z7463 u16 16) u80 80),Z1854,Z1854⟩,(R u124 Z2975 124)⟩,⟨⟨Z334,(R Z4520 u102 102),Z334,Z334⟩,⟨Z1182,Z5432,Z1182,Z1182⟩,(R Z2157 u44 44),Z3337⟩,⟨⟨Z499,(R Z4787 u20 20),Z499,Z499⟩,⟨(R u28 Z1364 28),Z5657,(R u28 Z1364 28),(R u28 Z1364 28)⟩,(R u109 Z2412 109),Z3647⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4993 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z7015,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2586 49),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5069 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2662 124)⟩,⟨⟨(R u1 Z200 1),Z4314,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z5242,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,(R (R Z7548 u44 44) u108 108),Z1934,Z1934⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4606 u56 56) u102 102) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1230,(R (R Z5490 u56 56) u120 120),Z1230,Z1230⟩,Z2231,Z3458⟩,⟨⟨Z531,Z4838,Z531,Z531⟩,⟨(R (R u28 (R Z1438 u20 20) 28) u60 60),(R (R Z5739 u56 56) u120 120),(R (R u28 (R Z1438 u20 20) 28) u60 60),(R (R u28 (R Z1438 u20 20) 28) u60 60)⟩,(R u49 Z2493 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4128 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z5104,Z926,Z926⟩,⟨Z1765,(R (R Z7406 u16 16) u80 80),Z1765,Z1765⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z269,(R (R Z4405 u56 56) u120 120),Z269,Z269⟩,⟨Z1118,(R (R Z5299 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u103 Z2015 103),Z7747,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z404 u80 80),Z4738,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1273 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1273 29),(R u29 Z1273 29)⟩,(R u109 Z2314 109),Z3519⟩,⟨⟨Z557,Z4909,Z557,Z557⟩,⟨(R u29 Z1502 29),Z6756,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2516 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4168,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,Z5143,Z970,Z970⟩,⟨Z1819,(R (R Z7432 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2927 113)⟩,⟨⟨Z305,Z4470,Z305,Z305⟩,⟨Z1148,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1148,Z1148⟩,⟨(R u103 Z2063 103),(R (R Z7829 u44 44) u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u126 Z3306 126)⟩,⟨⟨Z476,(R (R Z4764 u56 56) u120 120),Z476,Z476⟩,⟨Z1326,Z5602,Z1326,Z1326⟩,(R u126 (R u109 Z2361 109) 126),Z3595⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4960,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),(R (R Z6933 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2551 113),Z3857⟩⟩,⟨⟨⟨Z174,Z4231,Z174,Z174⟩,⟨Z1027,(R Z5201 u20 20),Z1027,Z1027⟩,⟨Z1863,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1863,Z1863⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u103 Z341 103),Z4531,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1192,Z5443,Z1192,Z1192⟩,(R Z2162 u44 44),Z3375⟩,⟨⟨Z503,Z4800,Z503,Z503⟩,⟨Z1374,(R Z5673 u102 102),Z1374,Z1374⟩,Z2435,Z3668⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5007,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z7074 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2591 49),Z3979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27016 ok27016)
