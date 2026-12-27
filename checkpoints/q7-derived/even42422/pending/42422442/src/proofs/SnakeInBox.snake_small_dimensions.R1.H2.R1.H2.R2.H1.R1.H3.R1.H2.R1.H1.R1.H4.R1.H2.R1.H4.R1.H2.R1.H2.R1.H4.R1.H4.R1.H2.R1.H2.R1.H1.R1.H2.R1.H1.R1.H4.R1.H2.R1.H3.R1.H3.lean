import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s25303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667980976156) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 1130504672680280102) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595131529) (lf 9076545771971115532324) (lf 128106595131529) (lf 128106595131529)) (lf 7449960495)) (node (node (lf 13490004103) (lf 138551351017536) (lf 13490004103) (lf 13490004103)) (node (lf 16174817455) (lf 140754334679156) (lf 16174817455) (lf 16174817455)) (node (lf 14295916741) (lf 9076843020541638803512) (lf 14295916741) (lf 14295916741)) (lf 1112522164304265398)) (node (node (lf 117108525670547) (lf 8264916051025648255006) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639449) (lf 1153055654153191432) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 9076897092324469669996) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 12416393367) (lf 9298167931624653324364) (lf 12416393367) (lf 12416393367)) (node (lf 4228243487) (lf 8707754996888236507156) (lf 4228243487) (lf 4228243487)) (lf 15906676933) (lf 3424599))) (node (node (node (lf 1409392645) (lf 109961766567966) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1130538758749208632) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 8781541981979301953572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194349)) (node (node (lf 9887797112474035109892) (lf 131955623329876) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 7674521149379438624776) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 9076734940747651481668) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1711436585126035516)) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 1153049057351761932) (lf 499755) (lf 499755)) (lf 14832803997) (lf 3309863)) (node (node (lf 33537050976269) (lf 1130533257969762312) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512800755716) (lf 1153055654958497812) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577798375) (lf 3342697))) (node (node (node (lf 7231862348606289805445) (lf 138550008840236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218155) (lf 1130534361642156102) (lf 15906218155) (lf 15906218155)) (node (lf 8707800064226900869260) (lf 1153056755543883812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13651122103080490516530)) (node (node (lf 9961448981879698046982) (lf 7084360455804573614104) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 9076626821371245559816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255833) (lf 9002947965552190685254) (lf 15101255833) (lf 15101255833)) (lf 141304224555201)) (node (node (lf 118208171548823) (lf 9298059828740921819182) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 7674674275065304383502) (lf 1466523) (lf 1466523)) (lf 15101321425) (lf 3391803)) (node (node (lf 2080612377) (lf 1130504671069667342) (lf 2080612377) (lf 2080612377)) (node (lf 126458200129735) (lf 9076626829067826954262) (lf 126458200129735) (lf 126458200129735)) (lf 1080992019110461640) (lf 3187075))) (node (node (node (lf 10134610055) (lf 123157382692916) (lf 10134610055) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 140754334580840) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 131955422757064) (lf 1153056755678101542) (lf 131955422757064) (lf 131955422757064)) (lf 1135041812513980628)) (node (node (lf 14161191059) (lf 116558433779736) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1153030365385375752) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955020955674) (lf 1153049061915164752) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 7379562420672666271798) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 7305649324896429572116) (lf 12953559221) (lf 12953559221)) (lf 133056612319460) (lf 3342663)) (node (node (lf 12148121765) (lf 1130504671606538262) (lf 12148121765) (lf 12148121765)) (node (lf 12101532526851584983048) (lf 8707908120375079010326) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 68726792233005) (lf 85772107743256)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 1908903) (lf 1062940781927301158) (lf 1908903) (lf 1908903)) (node (lf 8560226109437932765320) (lf 7674674287159932289060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080995317913796782)) (node (node (lf 1138699) (lf 138551887888456) (lf 1138699) (lf 1138699)) (node (lf 1974465) (lf 8707493781512778776584) (lf 1974465) (lf 1974465)) (node (lf 134704470319253) (lf 1153055657374416952) (lf 134704470319253) (lf 134704470319253)) (lf 7852597305)) (node (node (lf 99516071190661) (lf 9297942726354516951070) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639157) (lf 6789140486433576091660) (lf 12416639157) (lf 12416639157)) (lf 6510321693) (lf 3244321)) (node (node (lf 828746454143238280) (lf 9298240000213807661152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 8781587009179482718228) (lf 12953575599) (lf 12953575599)) (lf 15369543845) (lf 3318163))) (node (node (node (lf 4630683653) (lf 123155906297886) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438154) (lf 1044942876092203076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724082829) (lf 8560226089090658467876) (lf 114912724082829) (lf 114912724082829)) (lf 17248952559)) (node (node (lf 112711552835723) (lf 138554572243056) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661720085) (lf 7674584199774221926408) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038151) (lf 9076843027138708570180) (lf 14967038151) (lf 14967038151)) (lf 9445872513900345131228)) (node (node (lf 30238650327059) (lf 9298239963929923944478) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 6051198666989325418510) (lf 417835) (lf 417835)) (lf 1826911) (lf 3457325)) (node (node (lf 990878240020267148) (lf 140747891343368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 7231862349700968775702) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 3285391))) (node (node (node (lf 2617319431) (lf 109962840309806) (lf 2617319431) (lf 2617319431)) (node (lf 11611185293) (lf 1130531063778312272) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 1153029267886997542) (lf 1712209) (lf 1712209)) (lf 16577880275)) (node (node (lf 96217938911367) (lf 7379517368183718068248) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796967) (lf 8560172030501967134728) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295834777) (lf 9003056051943247773766) (lf 14295834777) (lf 14295834777)) (lf 141304157438144)) (node (node (lf 100615985488019) (lf 9298113871936450363438) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 8781587005880947834894) (lf 2056347) (lf 2056347)) (lf 17248821469) (lf 3408193)) (node (node (lf 6509813785) (lf 698140415546802196) (lf 6509813785) (lf 6509813785)) (node (lf 126458200121478) (lf 8560172038198548529174) (lf 126458200121478) (lf 126458200121478)) (lf 16040960235) (lf 3416479))) (node (node (node (lf 13355901063) (lf 109963377180726) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 1108015258624950299) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 9076680890955053170744) (lf 1728595) (lf 1728595)) (lf 1135041811574325428)) (node (node (lf 1220629) (lf 86871887822876) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9002947931467330224136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 9076870055333542608976) (lf 2056413) (lf 2056413)) (lf 3227913)) (node (node (lf 31337759301653) (lf 131953610063926) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 7674674278363839266836) (lf 12685058221) (lf 12685058221)) (lf 7047258181) (lf 3391821)) (node (node (lf 1368103) (lf 1062934734277804054) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1153051257046138902) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091565) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 1130511270958104632) (lf 1515657) (lf 1515657)) (node (lf 128656552321162) (lf 1153022670682914852) (lf 128656552321162) (lf 128656552321162)) (lf 1974385)) (node (node (lf 13624254603) (lf 131955086458956) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 7305577260705321746440) (lf 12282405043) (lf 12282405043)) (node (lf 16443416773) (lf 8707755023276515573828) (lf 16443416773) (lf 16443416773)) (lf 206715971502136)) (node (node (lf 117108525670533) (lf 105563719991326) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639129) (lf 8781388846397831544844) (lf 12416639129) (lf 12416639129)) (lf 8389369933) (lf 3227941)) (node (node (lf 1286299) (lf 1130485978969063432) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 8707908119275567382548) (lf 12819226783) (lf 12819226783)) (lf 7047274567) (lf 3490145))) (node (node (node (lf 11074084997) (lf 98967589650476) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1130537660042870852) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 9076734923155465437220) (lf 121510062301381) (lf 121510062301381)) (lf 17248952557)) (node (node (lf 774704907278172292) (lf 6715326495137909162008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573477) (lf 7674593206973476683784) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650839) (lf 1153051260133146692) (lf 16577650839) (lf 16577650839)) (lf 9335178535360133824700)) (node (node (lf 84023517438318590189256710) (lf 123156845821996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548459) (lf 6125057700878335901710) (lf 1548459) (lf 1548459)) (lf 778327) (lf 3457327)) (node (node (lf 1302559) (lf 1130504670935449612) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 8781388851895389683734) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15503777959) (lf 3482023))) (node (node (node (lf 4764852231) (lf 123156980039726) (lf 4764852231) (lf 4764852231)) (node (lf 15906218125) (lf 140751448268880) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192777) (lf 9002947947960004640806) (lf 62128917192777) (lf 62128917192777)) (lf 8389566549)) (node (node (lf 95668115988618) (lf 105563317338136) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424767508503) (lf 9076680864566774104072) (lf 65424767508503) (lf 65424767508503)) (node (lf 117661972889752) (lf 1153051260267364422) (lf 117661972889752) (lf 117661972889752)) (lf 3187075)) (node (node (lf 118208171532423) (lf 8855256909476329340980) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 9076861011850404134926) (lf 4362575901) (lf 4362575901)) (lf 876645) (lf 3195205)) (node (node (lf 6510092317) (lf 1044920335634071572) (lf 6510092317) (lf 6510092317)) (node (lf 40136939708425) (lf 8560181045397803286550) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 3539325))) (node (node (node (lf 1188963496369373188) (lf 123157516910646) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040452239) (lf 1130537662861443182) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 9076689898154307928120) (lf 14430134419) (lf 14430134419)) (lf 974903)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 9003056017858387312648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1153056758496673872) (lf 2056415) (lf 2056415)) (lf 3178765)) (node (node (lf 1677893641) (lf 123158187999296) (lf 1677893641) (lf 1677893641)) (node (lf 16980091053) (lf 1153022669609173012) (lf 16980091053) (lf 16980091053)) (lf 7852564549) (lf 3178833)) (node (node (lf 10847144912193109417990) (lf 140754333909014) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15638012103) (lf 1153056754604359702) (lf 15638012103) (lf 15638012103)) (lf 9298240007368016167116) (lf 112160387203096)))) (node (node (node (node (lf 872488965) (lf 95668115193886) (lf 872488965) (lf 872488965)) (node (lf 1044936279761125512) (lf 1062950677531951160) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928820162629) (lf 1153029267752779812) (lf 59928820162629) (lf 59928820162629)) (lf 62129722695761)) (node (node (lf 7453250302387237781643) (lf 1835104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1153002877594271752) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 8560226106682844512324) (lf 134704470204565) (lf 134704470204565)) (lf 2072701)) (node (node (lf 7822230220957885309074) (lf 9298023791147809767454) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 8707800028486463782924) (lf 12953526425) (lf 12953526425)) (lf 16980386013) (lf 3162407)) (node (node (lf 1286173) (lf 1130512367248523272) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 9076861015148939018260) (lf 17248559289) (lf 17248559289)) (lf 7986798663) (lf 3342691))) (node (node (node (lf 13221601413) (lf 1409068) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 1130517868967493702) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 1153049058962374692) (lf 121509793800333) (lf 121509793800333)) (lf 16175145169)) (node (node (lf 7527046286980775231620) (lf 7379481339386699038744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 7674674271766769500168) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 1153056757691367492) (lf 15101255893) (lf 15101255893)) (lf 210014103650366)) (node (node (lf 100615582834835) (lf 8264961095818015064110) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 7674584203072756809742) (lf 1564843) (lf 1564843)) (lf 15101321375) (lf 3424567)) (node (node (lf 999886538786652302) (lf 1062934733606715404) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1468220762355195910) (lf 7305658333195195957270) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 13282160193960349040712) (lf 3408249))) (node (node (node (lf 9597689991) (lf 105565196386356) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 1130534363923857512) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078755400) (lf 1153049059096592422) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 139104664576181)) (node (node (lf 1543675923) (lf 8265042148516679974936) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 8707754990291166740488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761883) (lf 1153056757825585222) (lf 761883) (lf 761883)) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 9298023803242437673012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 8707538824106122330132) (lf 8389107765) (lf 8389107765)) (lf 1990885) (lf 3162439)) (node (node (lf 1351717) (lf 1130537656821645332) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 8707800033984021921814) (lf 57729796874309) (lf 57729796874309)) (lf 62129722712141) (lf 3441023))) (node (node (node (lf 1188989885655097350) (lf 1572928) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12953444525) (lf 1108019659154571380) (lf 12953444525) (lf 12953444525)) (node (lf 64327135043605) (lf 8781587028970692018232) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259766)) (node (node (lf 86321931657363) (lf 131951865233436) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655861) (lf 9076861008551869251592) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 9076897090125446414440) (lf 1728667) (lf 1728667)) (lf 3211535)) (node (node (lf 84122774184073) (lf 9298113881832055013440) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 8707745989688981749780) (lf 532543) (lf 532543)) (lf 16443580645) (lf 3391829)) (node (node (lf 12282290311) (lf 1062939682415673380) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 7674593222366639472676) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007367613317292) (lf 131951596797976))))) (node (node (node (node (node (lf 90117) (lf 98966515908636) (lf 90117) (lf 90117)) (node (lf 1368229) (lf 1130511269750145062) (lf 1368229) (lf 1368229)) (node (lf 15638077641) (lf 1153012775078117412) (lf 15638077641) (lf 15638077641)) (lf 13503521126143666995246)) (node (node (lf 13490004101) (lf 112163608428616) (lf 13490004101) (lf 13490004101)) (node (lf 1581229) (lf 140753998102555) (lf 1581229) (lf 1581229)) (node (lf 16443416787) (lf 1153049060304551992) (lf 16443416787) (lf 16443416787)) (lf 7986913385)) (node (node (lf 86321931657349) (lf 8855211861385427648542) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 1153056753664835592) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 1153056760375722092) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 10268876937) (lf 131956428636256) (lf 10268876937) (lf 10268876937)) (node (lf 516143) (lf 1153030366190682132) (lf 516143) (lf 516143)) (lf 15906676901) (lf 3490135))) (node (node (node (lf 2483134469) (lf 112160789856286) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 140754334187576) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 9002902910864219226148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303419363561)) (node (node (lf 9887797121270128132100) (lf 138552693194836) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 8707538817509052563464) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 1153035866970128452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14020088509751603462204)) (node (node (lf 30238650343447) (lf 8265096195010743402526) (lf 30238650343447) (lf 30238650343447)) (node (lf 499739) (lf 9076861010750892507148) (lf 499739) (lf 499739)) (lf 16980353229) (lf 3326247)) (node (node (lf 85837127663780156267462668) (lf 1130534357481406472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910847266820) (lf 1153056754470141972) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638257863) (lf 3359083))) (node (node (node (lf 1105927) (lf 98967723868206) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1130537660177088582) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 7674674288259443916838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577896691)) (node (node (lf 1215988393071165446) (lf 7379508360984463310872) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002857884217955877012) (lf 1153022668803866632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430052505) (lf 9076734941847163109446) (lf 14430052505) (lf 14430052505)) (lf 141303419248833)) (node (node (lf 100615582834823) (lf 123156980039726) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 1153029266276384782) (lf 2056371) (lf 2056371)) (lf 17248821471) (lf 3473723)) (node (node (lf 4362330141) (lf 1130531059349127182) (lf 4362330141) (lf 4362330141)) (node (lf 117661167575174) (lf 1153022669743390742) (lf 117661167575174) (lf 117661167575174)) (lf 1925227) (lf 3219847))) (node (node (node (lf 11208351879) (lf 131953475846196) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1071986464089030764) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131956429430988) (lf 7305793459875714990136) (lf 131956429430988) (lf 131956429430988)) (lf 1135041812513980596)) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8560226073697495678984) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 9003074071839315427408) (lf 1827037) (lf 1827037)) (lf 3383707)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 7674584206371291693076) (lf 12953559213) (lf 12953559213)) (lf 1876069) (lf 3375433)) (node (node (lf 12148056197) (lf 1130511268676403222) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 9076843001849941131286) (lf 114912455614661) (lf 114912455614661)) (lf 110016382146554406048989228) (lf 86871619387416)))) (node (node (node (node (lf 1138821) (lf 112160655638556) (lf 1138821) (lf 1138821)) (node (lf 1515685) (lf 1130537658029604902) (lf 1515685) (lf 1515685)) (node (lf 1486246156249423882) (lf 8560118002699601379364) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 131957436268718)) (node (node (lf 1006739467) (lf 1671244) (lf 1006739467) (lf 1006739467)) (node (lf 131954281660588) (lf 1152998479547695112) (lf 131954281660588) (lf 131954281660588)) (node (lf 14832804037) (lf 1153056756886061112) (lf 14832804037) (lf 14832804037)) (lf 206716105818216)) (node (node (lf 117108257235077) (lf 6715425577628246376478) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 7231862344203410636812) (lf 101717107974297) (lf 101717107974297)) (lf 6241820749) (lf 3277089)) (node (node (lf 1269787) (lf 698139315229851656) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 9002947938064399990804) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 3375457))) (node (node (node (lf 4630814725) (lf 131951999451166) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1130531062973005892) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 8707800041680603316260) (lf 130305886871749) (lf 130305886871749)) (lf 16175194321)) (node (node (lf 95118293049477) (lf 7379400274593406222360) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 8707601867903835865096) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038103) (lf 1153049061109858372) (lf 14967038103) (lf 14967038103)) (lf 9445872513900345131196)) (node (node (lf 47832446984211) (lf 105564659515436) (lf 47832446984211) (lf 47832446984211)) (node (lf 11584834534455200006170) (lf 6051207674188580175886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6510338135) (lf 3506477)) (node (node (lf 990895282651873428) (lf 140754333794312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276964864197) (lf 7305649325995941199894) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040911015) (lf 3342703))) (node (node (node (lf 4764803079) (lf 112161863598126) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 1062963871671484496) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395977) (lf 7674737338654227218470) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 783713206178758790) (lf 100065759117336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638441930791) (lf 8707745983091911983112) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101141145) (lf 9076843028238220197958) (lf 15101141145) (lf 15101141145)) (lf 1157563658807279808)) (node (node (lf 118208171532435) (lf 8855446057362144362542) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 9002947934765865107470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17248821457) (lf 3522881)) (node (node (lf 6510092319) (lf 1130494775867523092) (lf 6510092319) (lf 6510092319)) (node (lf 1646665) (lf 8707745990788493377558) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 3441021))) (node (node (node (lf 13356032135) (lf 112162400469046) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 1108015261108060268) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 1153029269094957112) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 29139004465171) (lf 8855148809891132719132) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 9076734907762302648328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1153052360450097232) (lf 1810587) (lf 1810587)) (lf 3260681)) (node (node (lf 1677910025) (lf 7822338327135587500096) (lf 1677910025) (lf 1677910025)) (node (lf 12685058205) (lf 8560117993903508357140) (lf 12685058205) (lf 12685058205)) (lf 7047258149) (lf 3440973)) (node (node (lf 1324087980348203014) (lf 1130537656955863062) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027399367) (lf 9076870023447705403414) (lf 14027399367) (lf 14027399367)) (lf 139104127590605) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (node (lf 1908921) (lf 1130512370469748792) (lf 1908921) (lf 1908921)) (node (lf 1679437) (lf 7305793448880598712356) (lf 1679437) (lf 1679437)) (lf 62129856946281)) (node (node (lf 11476787339) (lf 138552156323916) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 7674512142180183867400) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 9002902928456405270596) (lf 14295802005) (lf 14295802005)) (lf 2072827)) (node (node (lf 117110136348821) (lf 7822284265248361283614) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 9076536751577721241612) (lf 12953526453) (lf 12953526453)) (lf 8389369885) (lf 3260709)) (node (node (lf 1302683) (lf 1130494775062216712) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 9003056024455457079316) (lf 1581121) (lf 1581121)) (lf 7047274535) (lf 3514795))) (node (node (node (lf 13221568645) (lf 100067101294636) (lf 13221568645) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 1107993270875504708) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323589) (lf 1153035864822644772) (lf 130306155323589) (lf 130306155323589)) (lf 16175177937)) (node (node (lf 918820095354028164) (lf 86871619387416) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447573) (lf 8707610875103090622472) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 1153052359644790852) (lf 135804116164759) (lf 135804116164759)) (lf 210014640652382)) (node (node (lf 84023517546404981246148614) (lf 8855446056262632734764) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548443) (lf 6789140487533087719438) (lf 1548443) (lf 1548443)) (lf 6376054815) (lf 3391797)) (node (node (lf 2080563215) (lf 882790748511567884) (lf 2080563215) (lf 2080563215)) (node (lf 1026937276964839556) (lf 9002749780780306956310) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266164902) (lf 3359091))) (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 140754334384208) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791060552) (lf 9076734924254977064998) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 8389566517)) (node (node (lf 95668115988614) (lf 7822284261949826400280) (lf 95668115988614) (lf 95668115988614)) (node (lf 30239992635415) (lf 1153029265873731592) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159665246360) (lf 1153052359779008582) (lf 123159665246360) (lf 123159665246360)) (lf 3195139)) (node (node (lf 118209782210711) (lf 9297978767246163886132) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 1153051256509267982) (lf 8389140541) (lf 8389140541)) (lf 1594336947366314084) (lf 3227973)) (node (node (lf 6510092313) (lf 1130531059751780372) (lf 6510092313) (lf 6510092313)) (node (lf 57729796874311) (lf 8707754997987748134934) (lf 57729796874311) (lf 57729796874311)) (lf 15772246187) (lf 3359103))) (node (node (node (lf 9740205143286557491204) (lf 131953610063926) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 1130538762373087342) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771796639890) (lf 1153030368606601272) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986667575)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 9076842994153359736840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 9076861061328427384936) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 3825410069) (lf 138551351017536) (lf 3825410069) (lf 3825410069)) (node (lf 16980091037) (lf 7305793440084505690132) (lf 16980091037) (lf 16980091037)) (lf 7852564517) (lf 3211601)) (node (node (lf 12282355879) (lf 1130504672546062372) (lf 12282355879) (lf 12282355879)) (node (lf 13490512009) (lf 6789149506826970382372) (lf 13490512009) (lf 13490512009)) (lf 9298240007368016167084) (lf 1245208)))) (node (node (node (node (lf 1409359877) (lf 98966650126366) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 1130533261190987832) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 7674737337554715590692) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792662171752)) (node (node (lf 1155085) (lf 1966192) (lf 1155085) (lf 1155085)) (node (lf 1089971177462849682) (lf 6124994647185017716744) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9003002017000365523092) (lf 8707800059272789360708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436585663037532)) (node (node (lf 7822230218758660702340) (lf 8855355976573503766558) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 8781587004781436207116) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101304989) (lf 3211559)) (node (node (lf 1946329101) (lf 1130517864806744072) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 1153051256911921172) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798631) (lf 3178857))) (node (node (node (lf 11074183301) (lf 116559775957036) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 1130531063107223622) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 9076861023945032040484) (lf 130305886822541) (lf 130305886822541)) (lf 17248952529)) (node (node (lf 918828892453707908) (lf 95667712540696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 8560117987306438590472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150857) (lf 8560226107782356140102) (lf 14430150857) (lf 14430150857)) (lf 1720439936224313406)) (node (node (lf 118207768879251) (lf 105564793733166) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 8560027918612425900046) (lf 1564827) (lf 1564827)) (lf 14967038111) (lf 3522871)) (node (node (lf 999903581552459926) (lf 1130537656284774412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1468229558448218118) (lf 1153012774138593302) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16175145189) (lf 3424633))) (node (node (node (lf 10134560903) (lf 112162266251316) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 1130537662458789992) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 9076861025044543668262) (lf 123709085556937) (lf 123709085556937)) (lf 139104664461525)) (node (node (lf 3422740499) (lf 8855337958876459368472) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 8781541966586139164680) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 8707908152260916215888) (lf 778323) (lf 778323)) (lf 3449251)) (node (node (lf 7896026205551489900690) (lf 123157382692916) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 1153003977911222292) (lf 4094009373) (lf 4094009373)) (lf 1925351) (lf 3211591)) (node (node (lf 1315079681447600132) (lf 1130538756333289492) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 44535120437257) (lf 8781587010278994346006) (lf 44535120437257) (lf 44535120437257)) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 1188989885655097348) (lf 116561118134336) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16174669997) (lf 1130538762775740532) (lf 16174669997) (lf 16174669997)) (node (lf 12544308438262509879364) (lf 9002947957855609290808) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 135805928128694)) (node (node (lf 99516071190675) (lf 7084324430306089467934) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543159) (lf 1153051256106614792) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1153055660595642472) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 101715094462613) (lf 9298167925027583557696) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 1153029266679037972) (lf 4228309039) (lf 4228309039)) (lf 15638241477) (lf 3424597)) (node (node (lf 15503646887) (lf 1130537657895387172) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 8560036937906308562980) (lf 114912455598217) (lf 114912455598217)) (lf 1957999) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 1130512369261789222) (lf 1515687) (lf 1515687)) (node (lf 14027399305) (lf 7231952429390097743908) (lf 14027399305) (lf 14027399305)) (lf 131957436268774)) (node (node (lf 13490135177) (lf 1638472) (lf 13490135177) (lf 13490135177)) (node (lf 1974445) (lf 140753998405750) (lf 1974445) (lf 1974445)) (node (lf 14295916693) (lf 9076861034940148318264) (lf 14295916693) (lf 14295916693)) (lf 7986913337)) (node (node (lf 99516339658901) (lf 9297933719155262193694) (lf 99516339658901) (lf 99516339658901)) (node (lf 11511056563710617616408) (lf 1153003977374351372) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321741) (lf 1153056760509939822) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 12416393365) (lf 138553498501216) (lf 12416393365) (lf 12416393365)) (node (lf 516127) (lf 8560226080294565445652) (lf 516127) (lf 516127)) (lf 16443547845) (lf 3359067))) (node (node (node (lf 4630618117) (lf 1294366) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1130512371275055172) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 9076689887159191650340) (lf 114912724082885) (lf 114912724082885)) (lf 132507192074449)) (node (node (lf 95118293049483) (lf 131956428636256) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 8781325793804024987656) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134471) (lf 8707908145663846449220) (lf 14430134471) (lf 14430134471)) (lf 141304224719085)) (node (node (lf 47830836387863) (lf 9298113863140357341214) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 1153051256375050252) (lf 516147) (lf 516147)) (lf 14832738461) (lf 3375405)) (node (node (lf 103914386137229) (lf 1130537656016338952) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 6125057705276382412822) (lf 117111747322053) (lf 117111747322053)) (lf 15638257831) (lf 3244397))) (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 1130538759688732742) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1153022670817132582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662547)) (node (node (lf 1215997189164187654) (lf 98966247473176) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 7305793433487435923464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101239497) (lf 1153035867104346182) (lf 15101239497) (lf 15101239497)) (lf 141304157569248)) (node (node (lf 118207768879239) (lf 138550143057966) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 1153030365788028942) (lf 1400987) (lf 1400987)) (lf 141302345490641) (lf 3522875)) (node (node (lf 6509813789) (lf 1062934733740933134) (lf 6509813789) (lf 6509813789)) (node (lf 126457260597382) (lf 7305793441184017317910) (lf 126457260597382) (lf 126457260597382)) (lf 7449976939) (lf 3375485))) (node (node (node (lf 13355835527) (lf 138550545711156) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1099008061853302892) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131956429430984) (lf 7674728341350577111096) (lf 131956429430984) (lf 131956429430984)) (lf 1135041812513849524)) (node (node (lf 14161207443) (lf 131951596797976) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 8707800026287440527368) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 9076861048134287851600) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 1677910037) (lf 7822284278442500816950) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 8560027921910960783380) (lf 12953559197) (lf 12953559197)) (lf 7315726437) (lf 3408201)) (node (node (lf 15369412773) (lf 1130512368188047382) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 1153049058022850582) (lf 13490512069) (lf 13490512069)) (lf 139104127639757) (lf 94568200896536)))) (node (node (node (node (lf 1204357) (lf 1277980) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 1130538757541249062) (lf 1351817) (lf 1351817)) (node (lf 15772262603) (lf 8707691955289546227748) (lf 15772262603) (lf 15772262603)) (lf 131957436235950)) (node (node (lf 9597722763) (lf 116561923440716) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1152999579059339272) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 7674737355146901635140) (lf 16443482325) (lf 16443482325)) (lf 206716105818168)) (node (node (lf 117110136316053) (lf 98966650126366) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526455) (lf 7305649320498383061004) (lf 12953526455) (lf 12953526455)) (lf 8389369941) (lf 3178789)) (node (node (lf 237595) (lf 1130484879457419272) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 9076734914359372414996) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3408225))) (node (node (node (lf 9463472261) (lf 138549069316126) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1062957274601717828) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8781587017975575740452) (lf 112713566560397) (lf 112713566560397)) (lf 141303419347177)) (node (node (lf 112710479093893) (lf 7526974227183351070744) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 1153011673687425032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650887) (lf 9003074065242245660740) (lf 16577650887) (lf 16577650887)) (lf 9445872513900345000124)) (node (node (lf 47832447049751) (lf 8265006130714777223212) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 7674521152677973508110) (lf 1564861) (lf 1564861)) (lf 794719) (lf 3522861)) (node (node (lf 990895282651873420) (lf 1130484879725854732) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954875284611965060) (lf 7674584207470803320854) (lf 954875284611965060) (lf 954875284611965060)) (lf 16577781959) (lf 3375473))) (node (node (node (lf 1543626759) (lf 1425454) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 1130537660848177232) (lf 12684992653) (lf 12684992653)) (node (lf 62127843418185) (lf 1153030367398641702) (lf 62127843418185) (lf 62127843418185)) (lf 9224480056519836713138)) (node (node (lf 86871016292486) (lf 7379562404179991855128) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772698647) (lf 8781532959386884407304) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159665344712) (lf 1153049061244076102) (lf 123159665344712) (lf 123159665344712)) (lf 141303352131776)) (node (node (lf 118209782145171) (lf 9298239972726016966702) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 8707908115977032499214) (lf 4362575925) (lf 4362575925)) (lf 1153045214564942032) (lf 3547567)) (node (node (lf 4362313753) (lf 1130504671472320532) (lf 4362313753) (lf 4362313753)) (node (lf 44535120453701) (lf 1153029266813255702) (lf 44535120453701) (lf 44535120453701)) (lf 15906726059) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 1490998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 1130538762238869612) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 7674737348549831868472) (lf 14430150867) (lf 14430150867)) (lf 7986896951)) (node (node (lf 46732801122323) (lf 94568469331996) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 1153035862943596552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 9076897076931306881104) (lf 1827027) (lf 1827027)) (lf 3293449)) (node (node (lf 3825410071) (lf 116561118134336) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 8707691946493453205524) (lf 16980091061) (lf 16980091061)) (lf 7852630117) (lf 3457357)) (node (node (lf 1324114368627269638) (lf 1130538756467507222) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107132035271) (lf 1153052356557783062) (lf 128107132035271) (lf 128107132035271)) (lf 139104127590573) (lf 105563317338136)))) (node (node (node (node (lf 80273610948740) (lf 138548935098396) (lf 80273610948740) (lf 80273610948740)) (node (lf 1908873) (lf 1130517868027969592) (lf 1908873) (lf 1908873)) (node (lf 44535388921925) (lf 7674728330355460833316) (lf 44535388921925) (lf 44535388921925)) (lf 62129856946257)) (node (node (lf 13624270987) (lf 1736788) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 8559955857719852957704) (lf 16308936883) (lf 16308936883)) (node (lf 16443416725) (lf 9076689904751377694788) (lf 16443416725) (lf 16443416725)) (lf 2056435)) (node (node (lf 6641530511650192507012) (lf 8265006123018195828766) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 9076680866765797359628) (lf 106115288703129) (lf 106115288703129)) (lf 15101305045) (lf 3309861)) (node (node (lf 1269907) (lf 1130504670667014152) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 9076843000750429503508) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 3162467))) (node (node (node (lf 10000375941) (lf 105564659515436) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 1130538759554515012) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 8707908128071660404772) (lf 114912724033677) (lf 114912724033677)) (lf 141303419314385)) (node (node (lf 918828891447050372) (lf 9297870665461944008728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 1153012773199069192) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 9076897070334237114436) (lf 135804116066455) (lf 135804116066455)) (lf 210014640652350)) (node (node (lf 84023517546408279848181766) (lf 9298167914032467279916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2056381) (lf 7231862345302922264590) (lf 2056381) (lf 2056381)) (lf 778271) (lf 3522869)) (node (node (lf 105014031999119) (lf 1044920335097200652) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 9076536757075279380502) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3252619))) (node (node (node (lf 4764917767) (lf 138550143057966) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 1062977065811017832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884082760) (lf 1153035864956862502) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 7852433461)) (node (node (lf 783713206178758790) (lf 7896071238244798824472) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 7674737322161552801800) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 9076897071433748742214) (lf 778333) (lf 778333)) (lf 3219847)) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 6051207677487115059220) (lf 4094074925) (lf 4094074925)) (lf 1892581) (lf 3293509)) (node (node (lf 1297071879068287000) (lf 1062934734143586324) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 44535120453641) (lf 1153030366324899862) (lf 44535120453641) (lf 44535120453641)) (lf 9224444023324234301610) (lf 3383707))) (node (node (node (lf 1188989884648439812) (lf 138550679928886) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 140753461534830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 8560226100085774745656) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1153049057083326472) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1153051262549065832) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 31337759285257) (lf 8265096213702441074752) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 7674728321559367811092) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3244369)) (node (node (lf 11745419399) (lf 936838892849070116) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147913) (lf 7231871364596804927524) (lf 128106595147913) (lf 128106595147913)) (lf 8855504637150434525356) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 100066161770526) (lf 2483101701) (lf 2483101701)) (node (lf 3154468875) (lf 1130534360702631992) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162573) (lf 8560181053094384680996) (lf 59928820162573) (lf 59928820162573)) (lf 1657386792662171728)) (node (node (lf 42334217805837) (lf 2064508) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 7231799291609604079624) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8781587035567761784900) (lf 1761367) (lf 1761367)) (lf 1711436585663037500)) (node (node (lf 7822230220957683957892) (lf 9298077834343338311710) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 1153035863212032012) (lf 516157) (lf 516157)) (lf 14832804045) (lf 3227943)) (node (node (lf 4093878285) (lf 1130531058946473992) (lf 4093878285) (lf 4093878285)) (node (lf 1613893) (lf 9003083046053221351444) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 3211625))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 1062958374113345606) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 9076870031144286797860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1990771)) (node (node (lf 1171471) (lf 7895990173451506008088) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 8707691939896383438856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 8707800060372300988486) (lf 14430150809) (lf 14430150809)) (lf 141304224686305)) (node (node (lf 87421443301511) (lf 8265006131814288850990) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056383) (lf 9002749776382260445198) (lf 2056383) (lf 2056383)) (lf 1843297) (lf 3277113)) (node (node (lf 999903581552459918) (lf 1130538755796418572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504451858438) (lf 7674674279463350894614) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15638241481) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1474612) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1130538761970434152) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353741) (lf 1153052357631524902) (lf 132506252353741) (lf 132506252353741)) (lf 139104664461493)) (node (node (lf 10134659219) (lf 112160387203096) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 9002902895471056437256) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 9003056057440805912656) (lf 778315) (lf 778315)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 131953475846196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 6789140490831622602772) (lf 8389107757) (lf 8389107757)) (lf 1990887) (lf 3227975)) (node (node (lf 1315106069726666756) (lf 140754333892628) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729259970569) (lf 9076734915458884042774) (lf 57729259970569) (lf 57729259970569)) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 10268778631) (lf 123158187999296) (lf 10268778631) (lf 10268778631)) (node (lf 1581231) (lf 140753863868443) (lf 1581231) (lf 1581231)) (node (lf 12544200348022960848916) (lf 9076734934150581715000) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1112522164304265398)) (node (node (lf 117108257235091) (lf 7527046288075924013086) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 9076870015751124008968) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 1153056760107286632) (lf 1663131) (lf 1663131)) (lf 3260687)) (node (node (lf 10268893333) (lf 9298239982621621616704) (lf 10268893333) (lf 10268893333)) (node (lf 4228309023) (lf 7674737328758622568468) (lf 4228309023) (lf 4228309023)) (lf 15638241445) (lf 3539285)) (node (node (lf 15503515783) (lf 1130538757407031332) (lf 15503515783) (lf 15503515783)) (node (lf 15638012101) (lf 8781397866791225835556) (lf 15638012101) (lf 15638012101)) (lf 62129856929839) (lf 86871887822876))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105563585773596) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1368201) (lf 1130531060959739942) (lf 1368201) (lf 1368201)) (node (lf 15638012041) (lf 7305739405685070168100) (lf 15638012041) (lf 15638012041)) (lf 1080995317913796782)) (node (node (lf 900803497552822404) (lf 131954818023496) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16174817453) (lf 140754334695542) (lf 16174817453) (lf 16174817453)) (node (lf 117112149942421) (lf 9076870042139403075640) (lf 117112149942421) (lf 117112149942421)) (lf 7986815033)) (node (node (lf 117108525703317) (lf 8264925058224903012382) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719541) (lf 6125057699778824273932) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1153056760912593012) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 12416393353) (lf 9298239993616737894484) (lf 12416393353) (lf 12416393353)) (node (lf 12953575607) (lf 8707800032884510294036) (lf 12953575607) (lf 12953575607)) (lf 16443547813) (lf 3391835))) (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 1130517868833275972) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323595) (lf 1153030367264423972) (lf 130306155323595) (lf 130306155323595)) (lf 16175194345)) (node (node (lf 112710479093899) (lf 138553498501216) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 1153003977105915912) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134423) (lf 9003056050843736145988) (lf 14430134423) (lf 14430134423)) (lf 141304224719069)) (node (node (lf 47832447000599) (lf 8855446048566051340318) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 1153056753933271052) (lf 516139) (lf 516139)) (lf 16980353181) (lf 3391789)) (node (node (lf 846763051944411276) (lf 1130538755527983112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840344261) (lf 6789140491931134230550) (lf 125907840344261) (lf 125907840344261)) (lf 16577847527) (lf 3244399))) (node (node (node (lf 1543577607) (lf 105564793733166) (lf 1543577607) (lf 1543577607)) (node (lf 12684992677) (lf 140754334302278) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898083468) (lf 7674728331454972461094) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515)) (node (node (lf 96217938911371) (lf 7084369463003828371480) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 7674728314962298044424) (lf 1499191) (lf 1499191)) (node (lf 15101239449) (lf 8707908146763358076998) (lf 15101239449) (lf 15101239449)) (lf 141304157569216)) (node (node (lf 118209782161559) (lf 8265096203806836424750) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 8707800029585975410702) (lf 2056363) (lf 2056363)) (lf 15101305041) (lf 3350935)) (node (node (lf 4362330137) (lf 140754333843470) (lf 4362330137) (lf 4362330137)) (node (lf 1035945575462789254) (lf 7674728322658879438870) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13355938164705535279146) (lf 3391869))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 1130537662727225452) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653896) (lf 8560172056890246201400) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1103514964915290292)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 8781587002582412951560) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1153051260938453072) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 13745439023113) (lf 7896107283534492270646) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123837) (lf 8560036929110215540756) (lf 16980123837) (lf 16980123837)) (lf 7852597349) (lf 3244363)) (node (node (lf 1026919682631049348) (lf 1130531059885998102) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 9076861016248450646038) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091597) (lf 95667712540696)))) (node (node (node (node (lf 1138823) (lf 116558702215196) (lf 1138823) (lf 1138823)) (node (lf 1908901) (lf 140754334040102) (lf 1908901) (lf 1908901)) (node (lf 13758980235) (lf 9076626836764408348708) (lf 13758980235) (lf 13758980235)) (lf 131407344877742)) (node (node (lf 11476770955) (lf 123158993305676) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 7231790284410349322248) (lf 3691421747) (lf 3691421747)) (node (lf 14832803989) (lf 8560181070686570725444) (lf 14832803989) (lf 14832803989)) (lf 206716105719864)) (node (node (lf 99516339626117) (lf 7084369466302363254814) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 8560027917512914272268) (lf 106115288719513) (lf 106115288719513)) (lf 6241820701) (lf 3195173)) (node (node (lf 253979) (lf 698140414741495816) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 1153035863748902932) (lf 12819292319) (lf 12819292319)) (lf 7986815079) (lf 3440993))) (node (node (node (lf 10000343173) (lf 95669054717996) (lf 10000343173) (lf 10000343173)) (node (lf 33538124849165) (lf 1130533261996294212) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871693) (lf 9002947946860493013028) (lf 130305886871693) (lf 130305886871693)) (lf 16175177961)) (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740181) (lf 7305658325498614562824) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430036119) (lf 9076861041537218084932) (lf 14430036119) (lf 14430036119)) (lf 9445872513899808129212)) (node (node (lf 84022336846697872777953286) (lf 8265060173910305767468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548467) (lf 1153003977508569102) (lf 1548467) (lf 1548467)) (lf 6510338079) (lf 3408175)) (node (node (lf 8117414155484147122316) (lf 738675560435449868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649892996) (lf 8560027923010472411158) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577781927) (lf 3457393))) (node (node (node (lf 2617368583) (lf 116559910174766) (lf 2617368583) (lf 2617368583)) (node (lf 15906349229) (lf 1130538760359821392) (lf 15906349229) (lf 15906349229)) (node (lf 62128917192781) (lf 8707800042780114944038) (lf 62128917192781) (lf 62128917192781)) (lf 2007157)) (node (node (lf 95667109314694) (lf 7527136356769936703512) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508519) (lf 9002893888271801679880) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159665344664) (lf 9076861042636729712710) (lf 123159665344664) (lf 123159665344664)) (lf 3162371)) (node (node (lf 100615985488007) (lf 7084369478396991160372) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 1153049057485979662) (lf 4362575917) (lf 4362575917)) (lf 843877) (lf 3178821)) (node (node (lf 6509797401) (lf 1130512368053829652) (lf 6509797401) (lf 6509797401)) (node (lf 57729259987013) (lf 7674737329858134196246) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819) (lf 3506557))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 140754334613612) (lf 12819226767) (lf 12819226767)) (node (lf 14295916691) (lf 8560181064089500958776) (lf 14295916691) (lf 14295916691)) (lf 974935)) (node (node (lf 29139004497941) (lf 6715425576528734748700) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 8707908112678497615880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1153055658985029712) (lf 1827019) (lf 1827019)) (lf 3326217)) (node (node (lf 31337759301641) (lf 117660629778496) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 9002839851673342902292) (lf 12684992669) (lf 12684992669)) (lf 7315693605) (lf 3490125)) (node (node (lf 1324114369164140550) (lf 140747891458070) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114912455614601) (lf 1153055655092715542) (lf 114912455614601) (lf 114912455614601)) (lf 139104127393965) (lf 109961363914776)))) (node (node (node (node (lf 1089541) (lf 94568603549726) (lf 1089541) (lf 1089541)) (node (lf 15637880969) (lf 1130531062167699512) (lf 15637880969) (lf 15637880969)) (node (lf 59928551710789) (lf 9076680879959936892964) (lf 59928551710789) (lf 59928551710789)) (lf 62129856913489)) (node (node (lf 13624500363) (lf 1753174) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 8707529810309797806088) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1153030369411907652) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 7822122132367603810436) (lf 8855301933377975222302) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 8707754992490189996044) (lf 12416622745) (lf 12416622745)) (lf 15101305037) (lf 3326245)) (node (node (lf 1269899) (lf 1130511267736879112) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 1153049057888632852) (lf 17248559295) (lf 17248559295)) (lf 7449927719) (lf 3195235))) (node (node (node (lf 11074117765) (lf 112161729380396) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 140754334285892) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306960629957) (lf 9003056033251550101540) (lf 130306960629957) (lf 130306960629957)) (lf 17248952553)) (node (node (lf 918828892453707914) (lf 7084324427007554584600) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025301) (lf 7231952413996934955016) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1153055658179723332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210014640521278)) (node (node (lf 87421443301523) (lf 7084369475098456277038) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 7305649321597894688782) (lf 1564851) (lf 1564851)) (lf 15101321431) (lf 3359031)) (node (node (lf 855771350710796430) (lf 1130531059214909452) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 47833655336967) (lf 1153011674626949142) (lf 47833655336967) (lf 47833655336967)) (lf 7584161865) (lf 3375481))) (node (node (node (lf 4765048839) (lf 100067638165556) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1130533264412213352) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 8707908129171172032550) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 68727329169461)) (node (node (lf 1204243) (lf 9298023787849274884120) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8560181037701221892104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 1153055658313941062) (lf 761939) (lf 761939)) (lf 3260675)) (node (node (lf 6715326495144419672198) (lf 7822284277342989189172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 8559964871516177481748) (lf 4094074909) (lf 4094074909)) (lf 1925349) (lf 3342661)) (node (node (lf 1297089471254331416) (lf 1071941933398343700) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 57729259986953) (lf 8560226081394077073430) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 3408255))) (node (node (node (lf 9740205143286557491204) (lf 112163071557696) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433773) (lf 140754334629998) (lf 1433773) (lf 1433773)) (node (lf 46734814781461) (lf 8707800052675719594040) (lf 46734814781461) (lf 46734814781461)) (lf 135805928259798)) (node (node (lf 83418980840614172431630340) (lf 9298077833243826683932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 9003074032256896827400) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 1153052362060709992) (lf 2056403) (lf 2056403)) (lf 3162383)) (node (node (lf 3825410057) (lf 8855392024062220468288) (lf 3825410057) (lf 3825410057)) (node (lf 4362592303) (lf 8560172037099036901396) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3375445)) (node (node (lf 15503581351) (lf 1130531060825522212) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 7305658340891777351716) (lf 14027399365) (lf 14027399365)) (lf 9298240007368015970476) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 105563719991326) (lf 4630585349) (lf 4630585349)) (node (lf 7181033515) (lf 1130537659237564472) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 8707755005684329529380) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363565)) (node (node (lf 9887652997285959254020) (lf 123159530176596) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 7305586267904576503816) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 9002947964452679057476) (lf 65426780905495) (lf 65426780905495)) (lf 1711436585662906428)) (node (node (lf 7822230220957885309060) (lf 116558836432926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499763) (lf 8707908114877520871436) (lf 499763) (lf 499763)) (lf 16980353237) (lf 3260711)) (node (node (lf 6241361933) (lf 1062934733338279944) (lf 6241361933) (lf 6241361933)) (node (lf 46734412161093) (lf 1153052356423565332) (lf 46734412161093) (lf 46734412161093)) (lf 16040927463) (lf 3309929))) (node (node (node (lf 13221798021) (lf 131952938975276) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 1130533262130511942) (lf 11611234445) (lf 11611234445)) (node (lf 8117504253868195217548) (lf 9076897052742051069988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395)) (node (node (lf 25840603750411) (lf 6715425574329711493144) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 8781478916191355863048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255881) (lf 8781587036667273412678) (lf 15101255881) (lf 15101255881)) (lf 141304224686273)) (node (node (lf 100615985504407) (lf 8265042160611307880494) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 9076536752677232869390) (lf 1466539) (lf 1466539)) (lf 1585320401457348688) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 140754333827084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1468229559387742214) (lf 8781478923887937257494) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16175145161) (lf 3539321))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 140753058881640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 132506252353737) (lf 1153055656166457382) (lf 132506252353737) (lf 132506252353737)) (lf 139104664330421)) (node (node (lf 12013707411) (lf 7822338305145354944536) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 9076689871766028861448) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 9076843033735778336848) (lf 680011) (lf 680011)) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 138550545711156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107741) (lf 7231862348601457147924) (lf 8389107741) (lf 8389107741)) (lf 1990891) (lf 3293511)) (node (node (lf 1315106070263537668) (lf 1130494776001740822) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729796874249) (lf 1153035863883120662) (lf 57729796874249) (lf 57729796874249)) (lf 62129722466349) (lf 3539327))) (node (node (node (lf 110511187370119) (lf 131954281152576) (lf 110511187370119) (lf 110511187370119)) (node (lf 1974447) (lf 140753864188020) (lf 1974447) (lf 1974447)) (node (lf 12544308438262509879316) (lf 1153035866164822072) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 135805122822326)) (node (node (lf 99516339626131) (lf 7822194193255813709854) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 1153052355618258952) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 9076870070726705397868) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195157)) (node (node (lf 10268893321) (lf 8855446073854818779212) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 8560181044298291658772) (lf 516151) (lf 516151)) (lf 16443613413) (lf 3359063)) (node (node (lf 100617059360903) (lf 140754334023716) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495625) (lf 9002758795676143108132) (lf 13490495625) (lf 13490495625)) (lf 7584210991) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p25303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166637287c11cd630c42cc8db31cdb08245fc4e6388ea124c1d18c149a8f16946198e631cba165461686231a8d397672e83bc9cd712c433d4e69802e007c00d8b63182a124c2bd8e6787fa0ec26e9c16f059a374c03c4e658c4607cc3054e638cfa1ebc24e8c2d0b2a0ef2303c59d0f5e19ec2af849d0c0e0ef412b8e618ebe39440f64e5f9c8230bc3448e529cbb127433d4e5b801239662c28e5789220ec272ac493022d08fe126823f0695394e1088c089c9339243914e2182da0b340978e2103dd39463c487209c9f13bc21e4dfd9bfa1d3a726c3cf0b7218443098c2d1c9a1c6c39187c30e8e1e5c3a8876107420ef471d85d9093a30c42a985a70c7a19da726c1ef1c7a07b41638c3104ae392e2d387af0abe181a724c7470ec20eea255c4ab094e13fa723c9c90f35069612681a51c1939162f9855f0cc1390e14e86669ae301ac6b84e418b0a12446dc4005808e04cc00280769c7f05ac03b4e3d85aa389a71dc599093e0ef271cc7890dd938de2d682f180be0f1a177c2ef066e0bc271ac02d1be538ce02681b3026138c638e86fb8f6a1bea717c4af078d38b6006800902ad38ae00481589c5307b46e880769c4f164c02981ee9c4b03640b482cd03de388e0998e218e3e387e3d48704858b01941e242c1858a0cbc1604e1d895a0f020afc3f90af617020adc15f0022056a334c0dd0229199633485590cc917e600980a71a5517de2fc85570bed386e3e687298f621ca270cc6530caa25e270bc1a901ba34aa396c7d11a621d343964e158436098a709c58903cd384624384fe9c1f17243034e0d811a02c2705c6430cc538262c28662837b0ccc19685390379381e2c481e701fe044c00a80a7076538161c682e89c0715542ab86069c0316e46ffc79b1bfb1f043ac83ba9bdb1d1c3d047279bda1c9a6fdc023046207726fcc0dd023537de04680ce9beb02340654df3811a02d233fc6930d9119ee33d855d0cfd37b63e487d6820304046f64df18fbe1d16195874d0e8937be16b87bd8fb21ce63de87389bdb148468541ad832206b26f5c08d016537a60cb81910165379e04680cc8447088c00a4de58096370a6f1c2cf03dd37862ce83ba9bbf0ebc00584109bbb16a43024ddb80ae0ef26ecc2910695375e01e81169bab05ac16a80711ba707bc6e8c60d0dc9373e07284a708e537061ea8dc09b9b05c43f04dcb9b962194328885e9b97194c32a88a29b9301d4387c70f1b8f1f0c3734dc19b66370403a4dc593921dc26e1c3bb00ea1d646e0c7c10dc91f4e3e987d50eed36fe0088013019936f61ef83d3133136ee23d87cb0ef71ef43bd4db987fe36de01983b09b6b158434a864909fd36ce38c875903de19cc1de4db187fa17026d7c2fd060625821cac37707291eee3e5868d0db71b6c3dd4dad8a0e1a6a4e4c7c10eb1263e02d8086931727244c78165131527260b8816b139136a62cf85c08c8b1a54322461f8c3e15fc3528da90be536ae2b483d9074136a636382790c15191632284fe9b4f0a8c2b5802703bd369632f86ac8177037408b40b7816e002c05d4d25871e34926d1c66f0d651abe1ae85e10d4106ee0c981ba823f148c35741198232003408f4da1807a0eb236ac0070daa1b4a2e7c5cf0821367e04884290169366e0348d9a9b3b344c3c54d9b896a35aa6ccc57b0755365e2b581dc81a7359c2d880d302a60f226cac495099d364e25683c69b230a641a54d8f85220baa6c6c03d0235362e115828a9b1303740ae473d8f521cf26c3c03f00291bfe3e186fe9b0b162401f83ae8eab1e243aa4d838f861c3a6c0c6430cf935fe25783eb078535f61f68d7b8b460f126bcc4af07d60f1a6bbc0df069535d601d82b902351c5e256867c8db31b6438b4099832e02626b9c5c90c0935c62d883c48e0f146c3834d6f86de06aa088c111020200526b6c0fd021600520d5c521035535ae2d683c89ad316c41e44d59832235626b3c5b104011bd63da86f49aaf06446ab47018f521c023d2c7b50f491cd632186608dc31b8439a4d658a320db46b1c6930d5d35863e187508eff1f543bf4d5f8f921c9a6aec7c70f19356e3bf87d50f891e0e3c987828f031b6c3c04d55832235526acc5251aaf0d940d64d0d8a4a34326aac5271a9d354e3a887c30f3935460c981970199353e1b981ac9a9b194c1ac869e8f5b1eb430e4d4b8b4217026a4c5550cf1351e2ae8d458abe18126a1c5550aae18123d7c5a70cf11eb63e987d50f591b7636e87ae9a83344c3e24d398fae1f1c1ab8d3885e70bcc19f82749a7f02b40d64d3d881e13fa69dc69306e217bc358473780c20332371c6e30e6e0b5a69cc5130ca61a7a3a4c749072934de06481bc8e671f243994d3588d611fa699c46b094534c62ee82369a5f0bfc32983950d3a1d263e387489a5b0dac0828d0a9a5706b40d4836b023534a614782d69a4f144c34f4d25832604fc0dd4d238af21702690c5850761347e386860d8f821c62305c60b0ab61832068c0d1001e034a3cac7df072a1d2e370874a8d6b17fc33886b48da31b443ca85529a3b1ae413187db0e631ec43984d1b8bfe346629a86b89a2f037400a4d15832606f23e3c7c90f8d344e3ea87d29a230cbc1754d0f864e08da686c191015e1c1e1b781ac8dbf1b7c38341ab8322041c0d54d0b832206aa684c40d087917562ea834509fd) (q (ReplayFast.packedGroup 6 0x7d42568c31095e2eb43438c09040a2fe471e82d50e321c7c3e087a90dca1c140b5800482f72aa46d9817b00923aba2e1c25d03d905ee0bd8e77175a36cc554807313ea170c6188683186630bc731818101ba125415b84cf023604643328549006a353a2e1c17b03ea39dc5d680691b662aa41708e7d1d5905ee0fa8e77175a01a46d98181155201cc37386ef0dda39c43e187470f122fe43cb87510f421c842c981ef058e05ec0ae8b63001a006c6c08c3100e619b43418c33185e170c60a83e51cb1170e03985690742154c2dc84130b8618442ec8c2b0afe37b26c0c06902f62d8c03985ad0c5e36041f28c2f182a159c7584e77955239dc0b58eac9cef01cc37687890e4239c45fc8e3d1cee389a738c2051b6730246d981f49cd3164c74d4db380e61a1c61885ad1ce107d65548c1b009639a4039859103ea12741de87590f821b946d9875f0f121c8474284b11d5a30c43418c2f18660e641028bf903de0b1c73f831a9d0b2eb45548c1b03ea12740b58e84812717340494e8580e61644554804b077a1d643e086e500f136ce0b181851d0907d660d8e691d662eb40c081f518622aa402580730b2216d43418c2f040a2fe46d987c10dca3ab40b88b63056e037424a84d11b1a1022759c1f51862306c7348aa900963a24757c20517f107d660d8e6903ea0b8433d4e7d82f639f2741ce8304ba39820facc1b1cd207d45fc8bad155205ac5d68ead00e61bb43c487211cea389a756c079155139a66048aa9009601cc2c88e69093a0ef43ac87c10dca3a8e0bb80789cd301cc2da82191cd23022738c0730d1239c2732c57f1cc915462a885b89d3301a41e14e8d892606142684e818d1230ba73dc683186139de6188e75858e19ea736c687186139a63448687185e30c43218e678b5e19da731cb63003638960b880769bdb1a942f84dc78dde37b42dc4c299b8e01da59cc3cb078901ce73180728e7f01a47464485890a13fa317c069096a0f1a2b6c0531c4901ce2b68c290b4601cc1e5862f0e07017c1e2462f8e7e2fe455480490ada30a47338069175a18bc2bd8c15003e1c0c618859b1ba91c0e0398c290ada168c1e58e1c8c5f3024554856d1cce01a45d6873f17f20b340328b39009230a42d180730796170430886270c5e30b4615859704ba171438181ee9ccf15b403983cb1af630a22b6ce630ad91bde3e086f69cc7084c61447a78f6a1e9a3d5c04b02ce03643d54e2383023a623d5c2d5093e388c6a3456d985215b410a8aa88adb306c0398c2907a2305431e856c8e07180c39187470f5518f62bd87028adb306c39f8bf918523024734805716c605d42b685a1186238ec6f1456d98361cfc5fc8e63175a30a403983d1182a15ec6048e6900ae0f2c2e086270c5e30b461585c500e2167402b86e70dda1f0c3c487970e42378c6a38c31058e12c433e863d0c86154c2b68c2e9cc730a46048e6900ae3aac0b78e3b8e321f0437280708e7f082461447038926399a369c7d50e7e0caa2ccc7050f521baa039cc290b3201cc109806900be01ac554804317f230245d6816f059a374c2cb8c2d0c4e0ee460a801f00ee1bb43c487211cea30ca1dcc5a31ced0b7e7408db9182901ce6148599042601ca0fac2df0cf501ce10a8c1b155239b4604804300e6019c0308bf9167239a40bb859d1c5201dc12b825d0dde1bb461687470f12189c2cf87610e420ef46f18d47093a30c416386090abe19f2039ce691812010c5d681f500e62fe20fac16f1d5901ce6048bad02de39a402180090022018c59c81b300e61b9c37786e903ea1f0c3a387b50ea21d8438483b91d06045c616819903aa075c1c9853d1866189c36643b99d02398a0fac5a500861b9c37786e50f861d1c3e087510da61d843818e3b186207d41fe8c15077212747578475074622e62a783ba87731bbc3a38761077107d65b180d900c62ce42d280431d46001c32181f903ea19f445c849d017e04c2736cc1b008639b40338bf91552058c73d80789cdb39b460d4eaf96c63abc61785711d6311e41d14eaf8af2190c33386610cfa0a441b682ba9d5b01dc6e88eaa9cdb2eb40b18aa91812010c73480770dda1e243908e6d1d570b346a34ea983063a9e01780869d4b168c1fa83c49d472d8c6048c2f05820a9c46145998b322aa410a8c289d4314840d44e9f8f821c0a74ec54f1d370b340f74e8780723a1a740c493092a3a0460a4e9989620b840ad4e97856e3a5624a8666856709a41a542af85660abc1a54e93809639ec03b4e918b8a178a747c0d902653a362d183f11c5d3a2e12b80ce9d130b5471d8d471ca339443af4e8788760eba21cc439085a13fa73bc57b1ced3a1603b801b16c5364e2d083f11b253a0e2ca83ba812709a4120809304513a062b88c2e9cff0adc73ec17116c539ee37787470ec2378205cc013017139e60248de38b36378a03dc5c90be901e603c800100f539de1f385c09b13007c1d1417b82f63622732c6430d4a19822cccc291cca166273ac1ef03d6165c12b8c2d0c46182a6e3cdc70ea139ce2cd82d503dd39962d183f10789166660d8c29009639a403a86ed0f121c842cc82c71a8e2fe47398595185a39946194e73985239a46f24e71985e39be32186769ccf00f47334d478b3a07ba2ccc04b1cd201d437787470ec216645d68e3b1862351c5fc859d1cb9) (ReplayFast.packedGroup 6 0x2fea5afc0731cda38842698e5f000e0b347108e5f02da06cc3f58b5f0fc522c60d988b0986f0d946854c11871606da5afc38f036d2d561668de0800f001c44247518526039a003c4d300e6001c7368e7f1c8e06cc0c18825036e06e473d832d0716138c44c8d0b0df1188e31185c0800f001c0c181871c822ca45998b3d0582398a385c5a11cdd001e0c18007005a134c0c38e410e1615ec1d884c70af62d5401683af076214743a881b3058220940db832d07161ac436486fd18212d561608b5510b91c2e72084d300e639b40c382c11c42397c0d98c37036e0e2c37ec85d05fe21e237cc8790de3074440641d78a4a06a2003c07309a6001c0c18163110a075c6fd8e611c8d075e7368e7f009a1bc41e68b0b16be022c010819b0366030c37c86fd0de61c2c050844b03ad1bc60268c13161a39dc012841b011606cc05086f10dee030a73fcbab079a2ea26fec59100a200946fe8dc09cfb1d0c3a94bb5859a21a25d9cbaf174e1a1c5da4b5596aa2e9c1538bb29cf714e40dc4e77961a066c5b04007800e2212738c4991a4139b602f83c29cc3017c3e44007842a134c0398e6100be01740038e16986f30dc1e98b611cda308a61bcc3716ca39b6153890c9cd7103c04c4e5f975e0f4c5d54007830e38840c181631cbe0f4c0288baf161e2fec5b282cd01b206cc0458021025e387c00342f3871a0bca730c0731cc20ed41e98183030e39045b28e21058230dc731c2a710b9398603982110786397e60e8e211c821a246114e59859a0b3c5da4e5388360e8245cc8b90741134e02d8d31001a05fc0ac815d071e134c68a4e47966e0f3459a4d539aa638a2722c591077538a62b485b89c43302c1e98c069c2f2cec1e98b369bf72cec1ec8b3488af371422b4de1986637567288d3a9b83106c6d54db19cc230ca6d4c581075d193632685609b4b350c6d44da38a8613fa69fc5391a2934de28d81a89a63016c0bf80869a57031471881ec8fab16c41e347c98b460f1a05fc0bf0da9181e2d386068f87166c6e047c1808e37523dac5931c411ece0248e288f63064470b47a9832234aa3d1c5951d05187e2e4861e8bab1a5c2ea479986ba34c23c9c0531d391e4602b8e888f13015c75547878d2636923c2c5311b451dd62bd8db08edf149469f41a3831a068a3a6c3911a6d1cee3a6873a8edb1e4c3c847478f261dba377c7470ddd1d7e3c4875e8ed31ec43b647418f921d0236bc7c90dad1d9e3e487688c831f5432045c78faa171a270c7d509c11c2e3d4870a88171ed420547438f6a1dd2384c7b50e111bce3e186f28d9f1f0436746418f6619022e3c7a30b8d154e3cc855289c31e1427047418f0e1382205c76708150cae3a1832a8daf1d0419540078dae001a367c6cf000d35fe352857f1c8935e62af85f29acf06447504d478b520f0269dc0571a8d349e2b78dfa9867015c6f0411f8d26047a618c0691afd30be0348d788e0f064438340e7832a039a326c6950c99069e0c881a6835306440d441af832206ba356c6930d591aae34986aa8d531a4c35441b9832606e20dfc193037d06de0c981b68d631a4c3584c2d86be349a317c5ad0c5d306e0358d6697f3148c69d4bad80a2015c5984b63886a0eba16fc33f06720baa039c07318360b7c02b8b6317f105ee09b801480e705ec03989f580b60fcc25783c280e705ec039805d175a27d402a8c1b0b620f140bd8bad13ea01541f98c1a80e7391c0394c09893a0f0a039cbad17f23024039805305be05ec3d08e6c93eb05ec10889f49857017c60ac5a9078927d6039817b05be1e84618868718111e861f984ad1c6d1d6624a8e648ea3160474344d38a72134a391c29d02350b7e60d817b00e60b7c1e78e5f18290b7e3a8817b18362d8c5fc82df1ca51c663a3872285bf0b7c03985910d121a1c6178c31186612543218e6518561c645d68e690e461d1c3b087a1077a16e424e86131c9230b238cc2df02f6060c039859100b6037425887191c921f04616879b13e91c6638c875903de0ef4163849d02b93936207844285bf05ec03985630ad20b7a3a8ce470ea139262d386769c8f08440bd4e2f8b2237fa70ec095019d1d466048073183605ec3a883cf182a39047404751981201cc60d85910ea22eb45b18bf90d0e30c4708ce491bdb07bc1638e6a9a9f002c0674b63840e05ea3a8cb631812306c0bd8751040e2fe2554ce470b711d46039859102f63a24734868918621c6c3918c2f0f861d1c72087510f4230542b480291c9a0e8c61584751cca30ca2fcc4f5096d07d629285f882f72aa4039817b07960f5c60d81f5008601240238bf9175a16c471741f5955201cc0bd83dd182a0f5c60d83cb03ea124c01e83b10aaa161461783c1095a39ea0facaa900e605ec1eb8c1b079607d4382c4af1d3107d65548b630036353c039817b07ae306c1e58bad01b2059c6f6849d095a30c40fa81330e0a1ea438f8e271ae22fe26f6c073155205ec1eb8c1b079636046188ded00d62fe471d8e3c9bdb01cc554817b07ae306c6d9c3cb078536062d68e1c9a9f3024554817b079601cc1ee8c1507ae353c60d47798f921de26a7c0730d121a1c6178c311cb612b42d683c693eb184c2dc479780d235a2376c64509fe039607284728cdb01ac6b445d981c213fa24bc4971c2107d616a8eae82f701cc554817b093a))) (q (ReplayFast.packedGroup 6 0xa42b48c330eb635846c18dab0e3a0e8c2098b23005a2cac05a80890daa03b41068b3383be30ea595c22b0492365c61d47ef84223214389802516a2013c5898b99042a08346798c3b0b26369c386860d1cd207bc5f382fd02fe1fba389c02516a2013c5898b99165633941088c850e2632bc014820d187615d415181df0e1a183410a8cf30b2639a41e781ed17ce333c12e8c2f0b5233fa595c215042233cc64283d9166632ba589cb13199e017c1f98ea89627060c017820718b62c4c754821100b608541068c8505de2f9c6798c3b0f1215ac38d8d8316560f4c1e78ce5195e39c42498d01075a0a9421a81df00462c8a595c2cd02da2322589c3ff195e101c679802516a201442c883cb07761d6c3b087191b0615a4108820d190a34ec61d82f90056077a3cec63b1a05020e02f8ea4804b016410a8207042233cc62d8c85167e1c4c6578083004a0f641e78ce5199e3aa45cc83c318621274126c56d17cd00960418713195e083461d821519e6093459180230ad608446428207004a2c4c3ce802f19ca184459540838e2632bc1e5808300491c4e1088c85042a2ccc67947018e021c4a012c025042a33ca012cb35049a2c8c0128183030e05fc5cc8c8517ce03641038c5b05de014c734871b0daa022459d8bb4967f164c59ec20718b52cd602c8087042a081c6798c5b049a2cd459180131677016420283f319ca333c38e8aa90e9d2cd61268b23041a30ec011856b0422321459a8ce50e3a1d5c36c8da703be2e6414e82a51a02060c59bc49502352cd61268b23040e08441068c3b0f3a18440118c8500b210142b58ea916572e646d387150eaa0e8420984671013152c681479d804615ac62d8593190a123c7148ce50f3a1e6c6b08d8307420e8c6d381dd03be11d45cc809d053a00bc4048013023602140bc8be705de2ed2404c02f00b22aa466783ef010e005407c8808849b09346728b2b040e08441068c5b1876164c59b8caf07b22cd259bcc85166739043448d00966304141b585251a1509360468059166633fc2c6802d080a021c1038c5b042208345988c8518762cdc65784351c6a37ac1d68015049a040259bc059166a0f3c667817f03060f0c5f38b99093a15b259ac02b0ad616e43ce8d611b060e840ee8413045638d2598cb311a0618442a58464966709c40674b31965610146724b2b80b2185c67f8b2984e237da589c031005e00b461d8b9916461c743ab86d91b4e0844642472380560e8c0ef84750e45139e1e583e507d632bc67286171c51111e2c981ec888311042738446962318345548d3b00262ca2554c59d00ae183474581ec891f354c38e4485891e1212097c0d902d204ba45cc475053a04622e6c2450b9a2aa23b8c025083611543b987711ac2272445c4b0f85220aea586cdc507752c2e24c83b2960f156c2f845d18ba22aa60478228800f081c00347a7882a13823acc525186d187e4e48c328c0730cc6e2845285b7146435442a785b60572040c0531cd101362d483c8800f085400383cb04220a9c0268bfb18162d541f98c1c809b0a9c1088007079601345988b33059a37841f98b36809b0a9c003808100e6180c026858b0b220f245fb404d84222fcc1ff8bf50ad201341e586870d1230045ff83f30c862fdc7248bfd0c0f0eec30b8aa88c0708441e583ff0c060fcc60387911bc239d460746038b2601341e58e690e4218343af879b18660fcc6098e290d0e185c61286890c063082153c211000e0f2c03982a716622cec599859307e62cdc5d686871bc20b1c6ff87a70c2e1a2430f42a78422001c1e580730eb22ebc5d28ba7009e164c5838bab1866378415389c9058e39643cd83ff0c0e2ea2583c211010235ac5d947598422001c040808501060f2c5838b3516161d6460e8bfb1816378417e87f28eb301cc3ac8bf717e62fd40288591077627243cd8e290c2e1a1c3448bfd180215445ff475980e6397c3ac8c07180a30cc2b48de10eb627241638d610f360574714801301ba18645ae8c0d005209445884759809e01cc587815d058e07bc390860d161a1d7c3cd8c33182638a43438619184a1a246138c1f0eb2308a587c04f00e6037458681ef03da378c163825d161d2c461d0841301692c3e3448b0f186627243cd861f1c5219ec60b461f80e6186433d8c41187a30ec30f8c3e961f19ec6124b0d8e361c843068d610ebe1e6c6198c1316c215a471480290d0e18641d18c250d12309c60f84751cca308a585c3ff000d2c2628b843c960f08440038081010a0f2c0398b35161e2c241ff8b0716562fdc6fe8bf4960f2c345838b0b00a2164461987a31bc227245888687058e1e6c58986079c5218443034b2b8116013c72f8b3d182600945954b09980e2fcc59e8b08961f30745fd8b0f167b013c0458c331bc21d7416386fb02b606c40614b3587e6001a595c71d0e9e183436781ef01ae2ca6163815c8f4f16e47148567166a390459e471d804a3702301cc230aa3190c72444d389260ec2003c00711090a9e5d78ba51762013c12e861703da1c7430687a70f361544301400789a62d7c5958073000e2cfc7308e470c7a2ca47208b3d042e2ccc1608169054e231259fce17167637ec71b8e41167e1a0c59e4b5f840e2d7a731c0331c4315ec1d74b5f842a39b40398e2104222d7a72fc5930b3a3072710cbf707a6) (q (ReplayFast.packedGroup 6 0x3140008b2319fe0934679858d004a2be46068043091f01240258c5b199e305c6728617091e32bc25783e50fa9305e2d88c2e981b03140128af900022c8c00c8074980303140128af900022c8c00c80471c7e300461d802515f2011c0628001164633fc1268cf30b1a1b9c71c8d610f3e30346728bb309161c7466785630ace32bc680803f09ce395a609c20b1875303671c879f180230ec60686110fdd30360628cff049a33cc2c685b91c52158c2b38caf1a020fdc605c491101300fc1d847ef8dce3584404824d19e6119460583f70fdd302e062802515f200045918019181930060128af9008e03140008b23003233fc1268cf30b1a15ac2458ce5180216e43088d0318161b9c6b0854b181b118c232841307ee0e846574c0b818a009457c80011646011c00c8e3e9803011c3cbc0190e032d7c3cf448b8032163430b83e39b8e01d2062c24d19e6122c5f380c5187615ac1f140c5804a2be42458be7008e000459183cb049a33cc1ef8ce507ae333c1ee8caf003229b453585891b0a00fc2128431076206942498b9902ce01c41e186e50c1a0312245c24d19e6009457c83df19ca0f5c6188cce87c70004591802515f2006402383e308ab05ac03843e3804a2be41268cf307ba32bc1eb8ccf07be33941e58001164600645368a6b0dce1b946c1860d03be03141f18455034a10941e285550ab6377a22ac43109160eac6d0858517320aac68040c5849a33cc67f806b00ca03121f1c02515f2093467983d71b66333a062cc5b018a2d420d2c4a9094a13fa000c24d19e6009457c800107960f7c1eb83dd19ca333c6578039086a0f8c6c283ad0ac615542c28c3b08ea124c6178d01003a2e645f382ab02ce0364098c70103bd00060128af9000201145a8804918b6010c1358df6800306941268cf3026230ec2b5800108aa333c67f858d004a2be403b86e70dca38e46b08d830c1a1e7c6cb81df0b7208ac308861719ca340c1598c5b040a32141518ba91732340401a8c0109ce152c657846708260e82159ccff049a33cc2c6844703de095c17c828b073232120d2c24d19e604c461d856b000233fc2c682b3034a1b9c3728e391b0618343cf8d9703be16e411586110602340c6058c8485671154667802515f2011c0248be718b612bc3cb41a58002009403a8af8826300040128af9034a2e640988b51008a0acc03b8175180f082c64242b3826230345a84131834a2e6401b800108aa333c1268cf3004a2be40468065002a035c6f381b1180e304c03b86e50c1a3a7c159849d029604c45f34c13804a2be4023804917ce316c0a58d68980f00940b88af8834b11546678c13034a2d42159c065019e0f2412b85b1180d069601b8065011a005406f8a6d14d6379c0678391034a0aca609c02515f201140008075181b009457c8045049a33cc67f86e50c1a080c62d80c584ba111a000c455199e09346798cff004a2be400080170006007400f801b187632bc5cc8c0d16a2080c62d825d018a38c42234c0d811a01941248e0701610f8e1f18bae88ab009457c804b19fe0934679858d08aa005c01c8037006a32bc61d8b990ad230347004c0f82ce01da606c02515f2012c6068e391c4930361268cf31a0618442b487210e2a23646cb8c850456302e1cc828b040a095c603c44718b530161018c3a88ab33fc0128af900960934679858d08aa0eea600c3f71ce12ffe2498da088ab1154672802515f2012c3b086ef00ea009457c801d003e30ec657858907ee2eba22ac02515f2012c67f824d19e6163430b860717fe0eec2b185690ace006c3ae8caf1a022e643a1849908aa104c1d94bff804a2be40258cff049a33cc2c68607077615ac3b08c3b0dde2ff603b8bf784162e9464246078b1a181a1fcc57b07f22eba5f9c03d1ce12ebe01c8b6297530a945fb4b3f804a2be403a807102de05d45f38b990e7e18f466783d1195d093667f8bad17522c8c1078213041230ec6428c5b0b2e2cfc1268b51011609746954b3d80d235ea126c3cb004a2be45d78ccf00ca1f2459e849d19ca0f6c657863d0e7e09345cc4baf8796009457c8019175a0f44657857b0c7a2e64151817500e21b9c3728d830c1a077c0f688ab0ae6095c5f38d0100c212446a783b0967f33fc1048c5b004a2be45d48b2300322eb45d78ce5167e2d4459e8bf3199d2fee2ba83a097e733fc2cb80251b862be259ec5a316792cfe2cb8019167d2ebe67f820918b6165c1078c3b004a2be45d48b2300322fcc5ae8bb3175d2fde2b981de97e70f2c0128af917522c8c00c8bad19fe01d43738d6117ea2fcc6574bf58aea394a5f9c3e7199e2ed62ca8bb3803237925d8c29105d92ebe6678b510b460b125d6c02515f201245d5c20918b51c0638080f69753084c6428ba519fe082462d8597004a2be4024820f1876084c6428bab03da22ac12b825d17ce2ea45a84bab804a2be400e8e3a975301846fb4ba79b16076a5d2c02502ee2be25b0c2571b612d7e71c807496bb165c0248b3f84ba01d46e881ec967b0fb41624b3b9d62340259ac3e7075d2cae012816b15f12c4e3118d0291b300a415181de9157014c74d47ef8ad232ba389c43519c9188e2cf8622804b009459e4629915634dc46c40ed8c52340a044c3991a050096389802516a2013c5898b990fde0ffc1f98405080e32bc6678ce519e6) (ReplayFast.packedGroup 6 0x111c0f7828f06aa096412d86d30e4a08da001c2b318b6027c01e863d19e6164c24980eb1646009457c8b51008a16243f784d30762104c21a8ccf07963394619875d0ec2379430186fb0dde000c06181c900f103ae0978cf3013e00f40758e711a02159c1598c5b0b26009457c8b5101160064022800109260ec41d685550aae16242098c3b02be1b9c38d807503da0f7c12b8ce50c5618220afc02515f200643798d8301422ea40ef8199190a0a740c2811881d70acc62d802515f22d441e58c170dca2724075412f8c7a027a051c20f1875027e5cc802515f20aa464281750566006c5a88045013e028c0af8ce500e21b9c6b0812f059233cc10c82b1195e1c740d08b228593009457c801b008a05d403880ed0dca27243738d830002167c1078c3b0546077c2b18575183a32ba097cb51004a2be402282b318b62e6400d82a9190a05d403880bf17ce16742c98ccf0e7e33ca05fc6e51d3e183437382cd01b207ac05f812e8563009457c8b9900360acc62d82a9190a2d44022817502be339403886e513921b9c6c183df1b4e30cc61d8ccf0b1200fc3448d0109220f941d8415f97321e740128af9055232140ba801b16a2011403886e71ac2057c61d82b1195e0b24195c20f19e50b260128af900360f742b483a11a06104c60642b18b1200fc1078cf30d1234041fb8e5682bf1b9c6c1802515f2006c00082a31b4e077c67985750b3e057c65741a18dce360c6b0802515f2006c0d085630afa2cec1ee8cf2834300dc373800114da29ac0f3836104fa083c2e88cf30342340c0edc397069506866c18d61004a2be400d83dd0ad22cec1d181e708f20ac468040a38506027e5cc802515f20aa464281750566316c00d8b51008a06842a7809f19ca01c437386e51b0618340f6825701da0a2c11580a303b630ea076c0ed0001028e0128af91732006c1598c5b055232145a8804502ea01c437289c90dce1bcc11582491646022c0518413083632bc6c283cb01d730cc1f28cce813f06842a78b99004a2be41548c8502ea0acc62d801b16a201143ce82c900ee1ecc37386e504ae1bcc6c1860d051607bc11581db187609240f08b230116027c36a80eb05f621620edc2a303b50b265cc879d0342009457c82a9190a006c5a882c919e61b4437386e5041e360c3068c3b07da0a8c12b8ba685930f2c2b185690ad6159c6578c3b181634020d0cb99004a2be41548c8502ea006c5a8804500e20acc62d880919e6164c23b8ce517321e740128af90552321400d8b51008a00042fd8a690dce1b9471c86f31b0618343cf8da7088e39a40f78c3b04ae096412d8be705920a2c11582491646022c04f81a106561b7459f8ccf07ae18742dc4b3f800216a4617480988ee33945cc879d004a2be41548c8500362d4436886e70dca360c306864104ae0fb2368c02515f2011459f43ed8566316c0128af916a201140f681eb0b3a0b346678be707da2cf223bcb99004a2be41548c8502ea0acc62d801b16a2011400080711c721e7c23b86110c4e33cc2c983df0b7111de23b8cf3004a2be45cc801b0566316c1548c8516a201140ba80710dca18343738d830c82095c0f681eb059a2f9c2ce873f199d1906145820f0456077461d4477804a2be45cc801b0566316c1548c8516a201140ba80710dca18343738d830b26369c22381ef1876095c14582f905f6078442c42a99732084c67982b318b6164c0128af905ea006c5a88045000217ec61280750dce1b946b086ff1b06183474f844703de096412d8c3f199e30f46728cff01b2059c1698477195e0f94154856b18250aa617a82a90c820aac6094641804a2be400d81df01ee30ec23a85c78b122022154c02515f2006c5348d010d1a161424887b707621b4c01f8c3b0552077a23bc56907460e8423c8477082a1a343db85c70c821b4267fcb51042633cc0128af90566316c6128593187e333c00085a917ce01a43cb4c3f8036379261ec001004a2be42d483eb185e0f045f3849d01b2059c7194c25804a2be400d804500020f2c1ef83d719ca333c2d48c2f07822f9c24e80d902ce01c43728e9f1c65308e1ea83d119ca32bc312c62502bd30866198cce8e4715d43914c1f8a763452323c34b0c8e0a6a60ec5c1004a2be402283cb07ce0eec6674b3b9676236461d4c0d8a96118a59dc5630b12161c59d8cae980300e41d644d387ca134a3f7c589007e0eca3cbc4af07911a9e2c883d7003a0f8e2b583e28b1b08a41a544e7803e01da159c00101da000413682b2891f125433286a709fe069432280e108e50ace3058000849b38e43cf8001004a2be41eb85910b721844069c609092a03162af85570ccd0006069824d19e633fc06284e7187615ac2c680010b72185c67286110fde3032069cc0117ce00041598c5b00ce009457c804500962d44667826b01a500066008be7018a00045918cff049a33cc2c6802515f21e7c71c8c1716a20184247802515f2000459180c50f2d0ace0128af919fe012406280011646093467984e7187615ac00c858d0b7218446818c0d0dce1b946c1860d1b2e077c11582b2982f006402280749767080c62d44e799fe093467984e70c2e339430887ef182d139e60b8e390f3e03140008b2319fe0934679858d004a2be471485b9195e158c2b3803f1a022ecc2488ccf09ce0ec260bcc0117ce)))) (q (q (ReplayFast.packedGroup 6 0x2e40128af9174a01da05ccbad002f00040128af9002e010c023804900962f9c62d8ccf0b561e5a00bc0b9187633cc0018001004a2be400b8ccf0b5201940448b3901a62e6400d81350dce35840af8ce516522c8c38e83e5195d057e000800307d6022209ac02515f201dc09a8c0681a7057c05c8c3b0076000c00b8ccf00ca00042d483c9011233cc5368a6b01a632143448d031a020f941f584a90976161c15c8d751d2a123c009855f082203ac220419981be0a6a0afc017199e000400180650b52022426183c881a702e46094017804a2be40698017003e006c00c8caf17322c8c0af8185017230ec2c4815f09260ad407587ee82bf02e461d858919e632143448d01057209240f340eb83ce02bc08c40d3817230ec5d98cf3004a2be41eb80b91876034c37280eb0c1a1e2460340eb99e616440128af907ae02e461d80d30dca27241de849d17ce057c374870901d6301c3068c5b1a760b1c001806119e602e461d800114da29ac3448d011652161c591819902c206c40da81a1173200ec15c81e7047a091c32341a183360bec0ea4199800601840098aa882bf02e460240eb81722fdc61d40d3804a2ff457c40b999e6000c05e80010bf6009457c8a69003a02e4667804b07ae034c0318c5b017603ac03b40bb8ad6007437386e51b0618346cb81df088e0d5410d80ba81d7000c0308b2b17cd034e0128af919e602e466783d70b22012c00180d31646057c62d80eb0e1a1c5430689c91c7234ec1de8079093a058c0938b1117cd057e0128af907ae000c00085ab04e608146428ea3004a2be42b5801d0dce360c0ef8ba91b4e0a74680824d1731034e0018b29000102e6001800100ca02e400085a90006019459c802515f2007406987151c7201e409a8c85040a316c0abc04900e904d60018065000216a41e4802515f205bc2578be681a70004001827119e616a40328b390ad6009457c801d03be0a740758c5b040a32145d482a31a022e6407680d281d733cc0128af9003a365c116822f0ad6077c0008003017a17ec534804901762d7c39040bb8b26012422381ef051e0dec04f40b996522c8a04fc6d70e5e098a044c0651829000e05c809f030a02e4075802515f22d440228003195e007c03a86e50c1a0acc62d80bb03de0b1c09a8cf30ad2055c044831a82af02e4075802515f22d440228003195e007c03a86e71b06027c14e82b5166504d610980b8817702e41598c5b0b26084c67940b981d6009457c8b51008a000c657801f00ea1b9430686e71b060acc62d8001017202ec16381ef03d6153c2c9815e8177055c09a81990176345405d809f01ba03ac0128af916a201140018caf003e01d437289c90566316c29d815d00d230820ccc09f02fa04d20afc25719e6189c3204135990a03ac0128af916a201140018caf003e01d43728e9f0c1a0acc62d8be70f120b346e98e69199e162c6798135190a0acc62d8be7059a009457c816f02ae2d440db88b082af32140128af90566316c0ab817702be06645f382cd0fd50666075802515f22d440228003195e007c03a86e513920acc62d8c2102ae057c04f80dd00d212bc0ae415f804a2be40758b51008a000c657801f00ea1b9430682b318b60004163838d03de164c67986270c15055e64280eb004a2be45a88045000632bc00f80750dca3a7c30682b318b6055c5f38789059a374c7348ccf0b1633cc09ac163036604d41f8849d0781055e0be809e825f157c33340b9990a03ac0128af916a201140018caf003e01d43748709013e0e4c0bb812f070e0e2c05c819903aa06cc5f3817d0177027c06e80eb004a2be45a88045000632bc00f80750dca27241598c5b02ae056c034849d199e16741de40b9804a2be41c980eb16a201140018caf003e01d4375873d0dce358404f82b318b602ec05c8d010ae20e8c0be8be70caa057a05cc393013e068405c8c3b0076161c14181e6817303ac0128af916a201140018caf003e01d437382a9013e02ec0bb86e90e12360c0ee80b903aa06cc0be8be6817308ac0d0802515f2000c657801f01d62d4402280750dce358415483a10826027c24a82b1013a047405c8b2283430aa4075802515f22d440228003195e007c03a86e71b06027c14e81a08563009457c8003195e007c0758b51008a01d43738d610742360c04f803b006a30ec591809d03b904be0128af9190a05dc3f9809f02fa04ba154c003195e15d42b4832b187506860ef82b9187504be64282b318b62d445f382ef036e0b340d9881c817703ac0128af916a201140018caf003e01d43738d831ac2027c05d803b187615d41d188b903bd02ee075802515f22d440228003195e007c03a86eb0e7a1b9c6c18d61013e0acc62d812f053a057c5f380dd01761c8c23a8c3b07460ae42b88d0082bf05bc1668304825f03ac0128af916a201140018caf003e01d4372860d0dce358404f82b318b60464334847517ce1e4c1d140eb8002009457c8003195e0f74679859f07a2333c1e583c1093a1cfc5f382b318b62d4402280eb0dca3a7c0b581b3026a0b341098c8481d7000c657802515f20f4466783dd19e61cfc5f3801f16a2011422a4003813e0acc62d802515f22d440228a6901d62c8c31e849319e6000c61d801d018601d41e583df0e263682061c56b003a164c02286e70dca360c3068d9703be) (q (ReplayFast.packedGroup 6 0x4a44cf8019002e062c4fc815714aa0f7c2b583b91412012424580bb00e90ee600b89c501ab09ac06a41eb841228220abc9f902ae28b41dc857b0252267c22484fd09d6026c22184f3068213e41e583d503d60ebc6cc8a3d0baa00242d18d93092219321dcc3fd1109055e094899f00320f6c5fa875704121bbc0ab8a08802f005c4cf8129889213f4275809b08860d141998191025228b4681825507fe3612094c41b1115005e00b80450252298c101820913f2345c52a41298252286400b8019032a06440f582030412305c4fc8a550dce15ac6b08d8303be2fd45d48da7053a28b453289d5007a126408e4129840a005e5048045011604a453181eb182e374400b41eb87aa0f7c1ed8a3d14aa28b4012c6270771005e0458045141204a453181eb13d2006460b86e70dca35846c189c9018230cc51e80251c4e295436a80d90426275450c8017041e27e200bc44909fa13ac04d844317ea2ea45168017007a2cd2012c25700320b1c16682d5143200941098a55041627e41f186111c9507ae5048019008a1b3c60b86e70dca35844e48c33147a0f9c30681ef058e07aa1f3c54f0b26166c52a8a6b0c5e0f9c7298a2c8d9f0f541ef8a3d0e7e29520f5c6e5139206540c98c33147a01a42578160825309742cb8d2a81831bdc30681eb018204a43674d53899613041e043e387be164c1f14d4f916623d447481c7115d22ce459891103822342459c1cd038622ca68dc5650b7103560cb819300c6035268cc51306be1a8268bc3df0ad6122a681c80d107202744454d01904a20340e1887899ff06540c88e54976b0f545da4caf941227a451e8a19149616741ea8dd2936716742b643fb8b0200cc1fd8cae935f06540cb89af1b0e26ca461c1750546230a679c195032200ec15a8185022933961fb8ce49367006400f89b2859715dc16585f4935f007400c89ae8cbb00ec32e4ce589220eaa353c04b0d4d333e0ca81910076045a65dc58107ee32be21983ae995b06540cb8014990b065419d8341032605640b0818105d5316e3878070987f011c0b38070987b107c1ee83a08c4b167c3124c3b808e059c74747878a3e0db43c34c2f9aaa00d45d54c2583a2074c3f041518296054400a465d85722fda32cc6590cba15820a9c38f0a76054c0dd4c238aba15543334c21871e04fc0db4c1d8a7605040dc4c158a7605040dd4c13871e053c0db4c0d8b0a2fcc1d8823b815a06ba11ac23b064208d2605c807038a207a571cc9915c60f4465d4c0783f20bba602c5cb08212ff61b986ac9013149c4044bab8a4e2eaa5fbc58703cd2eb62938bac97cf041c6b34b3b86d62cea357c5050abe1aba392c5330e49182635b827305fe18225dcc66f1a652ece28d8d2c975b04145d5c3731a152cae28c8b2a974f0d9c360809e974b0d9c6b14b9986c20c541cd4b5f8c5e1f541754b4d97c206cc5a647978f2e1f2a5a8c3851a312cfe1c08d1a967704140d34455889e115259cc44f0b7d2cce36086ad1ac604be2bf812f0be92cae3608d62964714443504b1383662fa2588c68d04e61ada3dec7bd0d752be63388bf09537026c54d4aaf8846137429f4a9b81d2069a536c365073529a6281853e9173161c2c186b09163086c11b480986e6358a3e9c5110d5d1eb61b981aa864b0c94156479d8a6e153203dc57f00f51e5e3bd847e8f2707fc702478386f2191e29886468efb0de435b476183aa128a116c52d04591d26338868c8e5f11ac337847f0fa61ada392c3850c8d1c8e0f082ba8e2717fc35c470989de110a20ac4e10ef6105423d46fb8b020ec2370c6e10ef91bce1a987490d3d1bb629a822c8dd7143434681ed0d3d1b4628d8d0a88df11bc07346698e92120a323c66f0d6d19163e5869e8c83355429382511ac5187614386c48c131954346460381d2342a2e8c10d057d16fe2ff84548ae3176c34d40ed8ab203b22afc7cf0eda14fa25dc67109530a6c116448f845a19443eb87c71b59122617e8671045a194414d44838a1a353223bc2b70cc911563d686b8888f26940b589ea87eb14e469243ed8e62097a1cbc5ad07810cae32286668597156c2e042c98fae1f1c6a642b38a1a194434f42b18226342a154cd410d3d0a6e34682738db61f62138c48309fd093628d8c36845f19d435b422d86fe19c435b41ed8db61f2a0eac7830fb906d620884fe826b00f46d440ed8abe17c2069c4950cc902e628d8d568147146c0d6409f870e0c3c1cd4055813e028c02b80551535028e04f8aaf00a62a7a04fc0470092012c5dc408987ea398200bc5790af632b2001c4e509121bb2000c0010006005c09a8089199e027c2ce8baa813f027c5f380258002000c09a8089199e005c1048213004a316c64286e50c1a1e2204fc0ed036a028c0008003026a022466780b9002e02f42fd8a6900c2009437386e51b0618340ee81df06aa08241098b2918b632145918d3b03da0a7c11682cb013d009601280a3002e084c0698c8481db03b409a8001002e167c2b185c0804b000400181350112333c00b859f004a308c57c41b59876000409a80170afa2c4a0d0c0611a2d04d600b83fd0269028e00b802515f20074051415f8b3a07b209ac0170b7e16f41e580010b3e000c0128af9195e007c1388213041e321461d85750c12157c06986e71ac2360c1d18ba903be11d47218d0081a7) (ReplayFast.packedGroup 6 0x7d450cc0ff00291036206840f0451282668581ad13f300d405a49e9835a342c01a8df28cfb15642aa867c8fab1f5416149d5837634544e2c061019d26e601c83b2935f004c0ae454f8a42153a4cfc36b0561236627a843c916b176c59147d5867e09523e8c36b1a1516fe1c185be81d700d4075400389ea000a3b8c3cd0ee1062e1e9818a8f83164c68d47b58a0611fa247c52d091d181e1e986068f47014c3da476f8092374a0fac00b03e912662c284988e270e0c389474d8a5634ca0cfc573033d03de02580f68c83006c61f42a786e21902071c0e3054d13ce29a84f2845f0dfc117474580562fea0afc05702bd0ac629082b089a700f426946ff871634fa37bc3531a5d1bd60c8876e8dd3064c3a646d586ca06aa136c58504d91b3e1b38b2a8cbf149c5fe464d8802398a313c06b0fa9188601f8e128bab0e2c60a45ab835a30bc05a454f9a1606b4046811089e70e1435b410d86da043432f82be89d707cc702422f8a6208ba24cc3ab0a4a3032245c13f071e0ba221bc3530565106e2ae8dce87cf119421f43b98bde047a1d1c42b086e13fa136c03d1615096e2a586c484b307040e48810833f0aac0ef419d853a19920c5c0570c0d04c672d83c48257082c15f412980ae1e8a079c02b0aea077206dc57511b1032e06587e901e2200a065c0f501e61f82060c3990d8d028631080a0817700f467f40a18b5609b47074021901a070441240178042005c52580c1019628f402580a1145a02ec4fc802b00420f2c03a80bb13f2008400b8a4b080629540658a3d0b220284516857500560f2c19984eb0dce38e46b08d830f3e0e8c1d081df0b7211d4209829d0caa184453284630cca152c6b140cb8042005c1f58a4a81870f2c03a40bb8256008400b8a4b01760306202899e8177008400b8a4b01760fac51e40bb8b220284516801f00420f2c6f240a1802e292c1fb8021802e292c0508009017628b44428021138a019402c8061147a267c4f483d714aa0fe42bd863d1cb626e41d889d514ca083c00c847501b2059c4fc808b8ae60aac09840218252282444280bb145a02840218017149600844f4805b00d2267c51e83d714aa0fe42bd863d1372006410782130185008605d8a2d0142002400b8a4b011600844cf801d003227e44dc858916c50086050808b017628b400480171496032c4dc807d00420ee2045c129141202ec51680a10086005c525818b066606442758193019626e404581b30ffa06740cd819f13aa2fcc358882d083601f44cf83e70dce1b9436a80c101b6096c12c87450fa21a8220dc017149602ec51680cb137206440c987fd03362754050800919fd0f9e05d8a2d0142010c0048071187e058c1dcccff13a904a644280a100d6017451e899f07ae082452a40bb910a0284004801714960cec1a080bb133e0f741e88a55147a168c09480690c72084c6918a1905d2299434285c114d6156438b40bf8b361f0205dc0a100be28f41e780be81430ccc0c88341017629541dc89b9014228b4656888507ba267c0178031042227544fc8a190576066c15188028143065c0ca8015077226e40cb81951b0e27e40118033007a267c4ea83e7082635444e2808b008a05c40cd807101421bd437443e7807a27541a283b90666065c0ca8d8704aa27e44dc819106820f9c2c28a6505860aac4018831013a216a1f3c197032a361c4fc803d13aa0ee44dc801714960ccc0c8834119ca299416182ab0336200a1f1c58519c90ee605d8a55002e292c0658a2d195a00b44cf81eb87ba22120abcd1f03b9032e01c84351bd102ee00b8a4b1afa085451e899f0176005c5258d7d147a082450480cb110903de1e883ba81ab00d405840cb819608544cf40cb80ae06540cb89af07a228b431e82131b0e15ec061c9f913aa0ccc1a08a19057605d403886e70dca360c3068ba91bc6299453586430922199a05dc3f9145a00961e88884802f06540cb80171372035401c8015004a02ec05fc21514a902ee012805b13d2017450480bb147a0f4c5aa8211143102ee06a8017137200e4012805f1959009600b89b901aa00e406589c5017627e40c5899f003a01140ab8129141202fc03a8b5d0186298c0128a54817f03dc50c80d5002e26e401c8157025228244cf80cb138a011405d89f9003a0f7c3678a5513d215ec269816f13aa02fc03840f7933e07ac1ef80f683d7035400b89b90072055c0948a09133e032c4e28045017627e400e818b00ea030c07b4157933e28f41ea80bb13f200746f285910b3a07ac52a4129832a065c0358014816700b405940f78426295206ac44909d613f421e8a2d0196271405d89f9002e26e406a8de9045600b44cf83db008a15d40158dc903b9032e0658d5100c6282451e859d00ae354402c899f07aa064c5b080d08197005c4dc844901aa065c0c9806504ee032a06ac4fd032213ac0cb80b7016200e421e40bb802e26e401b8191032e09240584017802e271405d80f701aa282205dc0bb0252267c22484fd09d6026c22183cb07b6361451640f7817603dc095c20f14a903de094899f0032012403a86e51392183437386ff1ac207a405d8017138a112427e84eb0136110c0ca8333032e064c2c9871d03de28b46c38d850fde01940308475147a27a465783bd19e61244264812d024e04ac4ea8a650d6222d432980f68177))) (q (q (ReplayFast.packedGroup 6 0x1c8470f8e390ebe19ec24e8edb147627944cc856d02de273c00283cb07ba3b5c5124edb841a0ef41e5898d07ae279c755856d1db3171c24989d2931b0f2c106899d13220f3c2b68997131a3b5e24985c69dab28dc1e889aa9da7269c52283d114693b464c98a0507a2280a3c8ca0113c2284c3c88a2097f71a545fd4ecf892a1982765cecb14423b363448a7a9d971a1c7564ec98d0e2852763c68714213b162c484d29d87302c414887d03862042760ca230d0e2a1a75fcebf07a60f645124ebf94720f3c5134ebd8cf2283275dc68714893ae62aa86768c1f169c3074eb78d2e1a542c485609d6b161c759c68514b53ac63448a0a9d5f16442c98a049d5b1a0c50f4eab947628ac1e8899c946315a42b38a3089c30d9c2704ea58a8e0692751cea3115217844484ea38bbe17744494ea186ca069a74fc539071606ea6f5c2a3054a2e826edcd1f0f11372602c8086985b16746ed4887910e112c448488388a2220a525c0111b911a7e1b08e710735144e1c58a4a89c31b04356447b8a2614fc6ae8c2c882f0a3c6f543238ca21444235852b14d21e2c3c687790f8e11ec34f869b0646105c270470986ce1afc3844e9d8b460f0274dc50910190d361a686b185fe1e5232dc5eb0cb61ac26f8c21b1be21c4a3cbc4830cae1e5a6b4c5331ad107d60c881f482730c4409c4e9586ca33ca591c0fd1645067e013819e9d1f00740394b338a322cca397c5310e5d1f0e02b87c296bf01a45af460986f2182249bc37f126d3a2e2578e809d130af45f982ba9d0f0d7434f4e8589220afa741c7d310693a0603483c69cff003c00480b09cef16c42b049b9887626e214ac295075939d61b686b08efb14b43be4e71866e0cb415e4e6f8026003405a4e6b81c2045a734c5270d61096629e825894ab29546854e658a0a140c4464e539ca6205a2d5c5271aaa02342d54c1b8af215f415e4bf58af60ec21b4c3870712306a14ac03f06d1096612c87e3039e1ff212cc259038a1f82149c29306860a545fa4e638a4a10f247bc5070a12141447b448d8a0e14144494271891a09c2730c26d057930962c083aa937316044dc47ed90f6194444047d5984a201c0e787ec86d30da401c803d0fa9397e2ae84729cb301840318cae9817302c0e881cb0ff9395e2838505123939562ae85550cc108de10d86510bc208da729c7d31059392e72581c903a6207a725c7e303961fb26c5c2bf0c86298e6c58a629c8f0d3c1a988409c8714ac2504e3f85fa219a4d7c00f135d1e561bc87950c8d1c9e45887270e25128e2518d4c8c37186c3ed407b8cbe01ec4044e3b8e26350445a4e37851e381a0a1c14303fe0bba719c5870cc5148629081ac8b07160c0f34e3198fa2ef424f8c6c820702ac08181a69b67002c6d94e27801600240664e2586320e6a709cd130f090a7e29281031c2504e609c829e84e709cc3474e178c163412133c12d04cd292e29d8a4a815f0dbc05746bb86fe1aea4c4c5dd13111bde2ee86f69c2702b40d441dd8ae60772707c97f181936d62d68db4947b13bc51e4e0784360d5436b49898ca61a724c0c4051d5124d60058013023524ce5d58c2f023524be1c3830d0735135e26b8981126a177c4c444d789ae176c49744d789ae24ca1dcc371077138161b8834a874b147422283a5088537fe339868c9bfb004c00880ce874b0e94232442d8a3a13fc216849a9bf70a6417547bd87de021a16cc37f0f7a0b6235dc5310d7537de1ac88b49bd7049c13342ad81ea195415644eb8b46158216fc643184619e214fc29709d508ce194829f0465099e1bf86751bde08ba132c26705bd0986132832704c137a66a086469bcb15e43314ddf80b2033a695c36d1a560e6a095c12b0585374e2b581de9ba3379c03280590811372600481169b8f0afc01d82bc92ff003c00480b489173084135848a8e8b0f2c3a247bf85021b1226bc5e112fd128e26b84a28e77089c0538e6a8dbb1cec3df461b8dba186a6e1c5830be51aee33a86ba829f053c0a480149b8300d401b82c09b6700240674d2b9a56197a11dc52506d608ea6d8c6431a9219820f1c36b021e078a50cc99f06d606442928b310dea07d450c87d09b2f14c43b0c675045e11ac09387609b170aec2c382be8d4701a40ae423786ba08dc70d86a29b0f0d74159440d881a0d2a6bec02f022d35d629185e70d61098e1c185ff04c535ae2d686789ad319cc235812d094516be2d786789aa30a243624d2f89b61de423f4d2b856e2eaa68dc09513a9345e2da82189a0701240f7479384920aea35ac1430f250dee1bd86b499ff03c469a4cf387160e6a04cc4ef014a0262672c3cf15a932be14882e8995b06ec0308d14987f0da408780ab034d305e3e28d13045d3036016808697fb1f5c1174bfb8b4219e25fac47309fd2d8e1c1864696c3016c0ae4b5d8a621c4a59ac29301ba0aea2fec3530d3d078e0f182ba843f087c2fe826296570ce412a47098bce047a374c18103750896271870882f71a5c112834a827b04f40bd40af815e1ba2591c13708dd28b60648a2c8dd71944375423b821e08ea0ecc1d905752c2e5328b3a94d737d40048df294cb345404689d494c7198415f4a5581fe043c00a4a4b82a206ea51ec40f13a90cfe19f8331057928b60638014925f177449746e98a4a06ba158c52506d60ac437a8d0b0dd2) (ReplayFast.packedGroup 6 0x1840468a551c190ae602a820f140e062c0f2833d06860bac52e82cf1cf21c7c39e82b90512298431d867f14921a54349868514b6198426384c5092210f41ed8a2a85731a54349868514c2296c3638e3305720e4c14e89d302ea0c1221ecdaf11920bec466425b9baa30b20c5c055041a083c4ce412b896219da03cc6970d2a13aa02ac1e5000a083409580551326265c1068079133212bc2b68695031501e62c9820d079e1a1c4d3825b1c521a2403c89a5096215444d1425b879e015c71741e181ba05f40ae40558256079400286950d261a1c344825b0b0e19847198475057201540f0843d07ba36243a787570c1a1bbc27384b10cf619dc163858b0b5a340c50244e7941a276c024817509cd10f634b84fb069213c42748a351b6a289202ac5690aca28dc517863100a907861eb804b000a04ac0f286870d12096c34a86931c660ae40f0829d0b0e198423a843d1396280c00d81751852362221ec3d700960ed434385b5041a159c21e863b0812221221ec0550879159e2c88e111d8110f627d833509d21a4c36286c70a7a152c25c84c5098e0e4c685843d016e159c16382fd0cf618a44ed819b1379159e69d871f0e7a05dc182425b8d2a1a4c5188a7b1502282c2588e49009219dc53885ad1486181c526863b04b504ae0f2812b0b1216e4758412b8b66159c75b858903ca1a54349865d0b4e273c19a83430c3e04ac31082850496092438b87910f36058c0ba8701176a26b23cdc3d71d251e4600c801b13591c5e3448a708e030f5c3448a4d13b2299c1fb81750c26236a30fc589007e124c1d985c707ee187c3448a4c8c3f0f5c30f879b0d1229c430b8bb50f8226ec21d8a668cbb07943438ecd0b1216e634a8693139d16ce2c481e50d2a1a4c4e7820d0d1226922b3c589041a079434b84fb069213c42748567133236d42b6c687134d159e2b3856d147e01543188a468adb159c0f285890d2e13ec1a484f109d236d42b680550c623b022b6c6870001159e002856d03ca159c75b858b000a28140248687148a16cc3cd860d1bd916ce3e083cb0d12171c2488a428acf3adc30880550ace28fc3098a410b4e3aea2b3ceb70b121a5c27d834909e213a46da85a90d0e29cc309800083cb00140f28a110ace284c2b6c069095e0f941e145678ace083c50b4567841a265450083d70ace15b430f879a8adb1f0450d80550c62288a2b3c61100aa286c30c8a23142a0ef6349825a83cb28041068995000a0794509859d07a2083c50b8567143a04a44e085b300c20f442ce80490f361e7c30689c9155238e469d83bd0026139c163849d02c605722b3c569041a26541e8859d00923804349861100aa286c30c8a23142a152c365827d0c15079634b869503ca285c2be84ea83cb2804002820d132a159c510859b07ba07942d48a1d0ada16ce71486110c26015450d456d87ba007c024870083cb1a5c34a856103ca1c5a2b3c695096a062e2d68676800b083434a833d06860ba41078005132a280450b89e10b2615b45108791031628442d985671ad6284a2d9c6951c52184402a87af0b66286a2b3c59300921e6c3cf860d139238e469d83bd024e139a0c5c20d132a083c50b879100921a5c27d834909e213a42c48db5142638bc75b85a7143a13c4274869709f60d242c48db5142600fc1068995041e285c3c886950d26062c50f865d03c238ca0c5c5930ace062c2dc8a150c2632ec50d465d8c420cd434983430cba12446c5479187ba0f5c5088a130b5a3ada2b6c20d000a2654500804913c2083c50b8335068638f43908e390ada1e441e583dd07ae28445098ec50c423a142e347918d06287c32e89cd0036303a38bc6950d261a0c7198a1e8adb083c0028a171402278471e871b1ac208344ca82850496092450d89b10ada284438b83cb0b8e124475647178aca28044f08e3d0c1a1e6c33585930f2216e438b85b38c2628722b6c0190aca30f2002c20f041a00142d9898d140e279c024859b1cf205bc3908e3913be28ac00f807707963aac1ed8a4913c60a742b6899117ee3aca2b6c0090076274c604856c93c739e438f873d059e1a4c182839314c218ec36349df841e1a5434985890d0a296c4e7c4910cc126461078a07009209244db801900e12636343800480ab1a5c34980548e2f1a5c6ee45b3841e0834343899c80f31a5c34986110c26268402ac24b1b8500161078343067a0ba41068695000a01546b589a680ab1a5402a8d6b1419015602480550b5a29744f6808102de1c8471c84e7146a01e41e585c709223b32273c3dd09cd015634b86950ac2161c02a87171d99015634a871714b900161078343067a0ba410686950b663adc0028ed31da23aac3408eaf093a0154372c3d707ba289202ac20d131a2662002c0550d2a001433c89a6800b264400286e493231a5433c89ec800b0b340b780050f12020451d40058d2a1c7c3908e1f1c72001403b849d003e1a0451a46e58d2a3af22d9c20d00aa083c1a1833d05d2162c2d98a071326277c5028a0d07ae264437289c91cb926460b783d700f116ce106820f0b66169c52e89a713da29141eb808102de1c8471c80788b67083402a820f06860cf417485b3139e0b344c889e70cf627941eb85550b161a54349849d077a1d6c6b0868913d61984248847513c615a46c449cf8b16083c10681ef0e3e)) (q (ReplayFast.packedGroup 6 0xd0c1ce81fd0f42060c52e82ed0576274c16882a310ad06be043802f035d030621a8df280ab010c0608055110905d620e8231106d01561098205000a0cd41a1805513ee29245038211033a26740ba83db003a297451580bf0492279c52d8181095e3a344e982c302e20aac3f4405584220ae4124805507be0f644cb405580aa266a15cc3050ada0f7c2b342498d2a1a4c2c289ce83fb3afc15c419d860a29244ce83d51475034e0ef8475033902062d086768087010c0698a608087020402189aa81030204523812987ae2212040c6970d2a04a40408a610b4615ec2b04081825205d454385b5110a020452983df135639042754081825200144ff856b010227740fe87110f4a05d4543824914ee164c21a82e7137d164e2da83e309d50b9e00289ff0ad6104c2198a6f0462096a040c00513fe15ac09484fb09d2134c24985811b4229bc2098081137e110c1188d270e221e9412d824914ed020609484931b42134c2aa8885086a294c1ef808083fb00144ff80270d2a1a4c0ef819f053a3824540412982522212021c211008504a651b804301a629841ee82111355034e109804281031c0c4d540438086288c0408bfb150e1a144648a808103288c0028695066a1a4c1a18a610d123b0454086791b6215544f24043825202045238627008629842568ec0808704a40408a470b62010c19e83431b263a2c1764081825202041048a608103288c00289ff010226ac00e83d70ad607f44f885930dce360c06981de83fb04a41738ec082530b1c511800513fe02044d5801d067a0d0c50782eb05d218bc5238d3b0e36360c5d48a8101a612c40ef870b0ad62982021ca23000a27fc04089ab003a0cf41a18043058e04a40fe8a0f05d205540348a471a761c6c6c18ba915021c2c0698dd314c107f60fc804282530cf41a182eb00ce0bb2021ca23010226ac34b869509e213dc021806b00ce291c4f88129150e12dc168849f12ce07f476a83d70ac215ec53041298d2a16ba021c043150e04a40c58a468253010c5438a0f14461a5c2ce81290e42057c455825713e201844e3825d0c1e29da094ca0f0b3a010c5438a23000a27fc04089ab003a1a543aa812915022ea4386860d02be22ac4f880610962271c340825d0b4e29da094c6931b62396c5fd8475146e04a45304043941e010c511800513fe02044d5801d1bc61c6c3908d830ebe2ea45408a0d00d2291c5018c32941b288c00289ff010226ac00e8a0f0086378c3908e3913e228160b780709407396c76a412b8d2a0cf41a182eb05d2168409548c9800a1a5419a8693068615e44648de493cb382c24a82ba81a700144ff8693053a0a941518a8101a62772040ca03042a29841038a0f13ca288c00289ff067a0d0c75489dd1b4e1c34306808113e205fc698800d006628dc1e78a470f4212bc175815c940708545308207141e2794511800513fe0cd41a18011001201f402f805b148e27c41e78789146e1c6c72d8d83057a369c4ee89eb8926046a4f2c9e513d608545304179805e016c0bc808693d700144ff8a230d2a0cd4349834313d6277415d8da70e1a1834040868913e22a0476084b11d72382a4f5ca23005e3aa4698805f13e22d5452349e5840e283a4f1c00d1c55277e3218dfa8e47041439146098cde18223b5c77b0ed52766328850d0e5d08d604d8234939b11443728712939713a4278854c8dd31ba467949bb870e26ea4e4c3071b1d27062968712937b1b9411649bb860e2ec24d8c0e3069526b61c18df09347157c6a649998bbe16fa4c9c3d307be2b124c8cd410fa526361c781ba91b719bc2988608919b14c432882fb0975232676782ba91072b4c4418ae0910f221c4648cfd0d0a320a464c6830d12322a443cc891a0e1a1c67d4883879e2bd225ac4b51d552046443844f11051fde1eb8ac68f83179c40447af860e0e6a3cfc63908c91e6e28787918caa34d22f4c6bf0bd22e923abc373035d1c661b087188e9f1944379473d8cde34e4279466986b219a238cc291060e0afa38bc291060e0e1c174470189962212377c6b70dcb367429f4267851e099a350c38b183d197634986c68c6b0e4460a462b84fe033a314c4e31a1518862cb88aa8c3f1a6436246078cde00022f1cd1f175116e61ee8ce48b670e440dd45a98aaa156c2fa4593808e00740b780768b0f0d742ee85070d41138628c84e08adb26943418175134d0306349863b0181159e526868302ea293a028c0511c8915464e4859101ed0ef631d83bc89d729843418a8089cf152c34986350d8912d63728999079e265a21ec7d50fee21f40e68810860b36f44cd83d714710ae651d8a2b079a292212dc5c50c26178a0f8c63f05aa154c38c81f084931a5c2d4862b0c09079634b86951ced0016101820b000905d634a817483171a546b541758b5a12b433b41298ad20f746c440758d06000202ac3dd144d0016107805503ca001434b869500ea04a42b0858714b605d425a867682eb1a1452e4129841e015403a8eb7140e07941068a3b1d5604a452e8eb5057104a634a86770cf21274163825a80eb062c02a820f140e01240f280050b16155415c85ad0b4e12c433d82c703de1c8471c8129136e0064106807500e20f2c75581751db104a652c8a3b041a00dc12481e7060a270c09483cb07aa3aac5d78a48860b092401b833509d2) (ReplayFast.packedGroup 6 0x1d3e286874e85cb194c17249c9813a2c9a4e3c3991781270e28d80a31a1600d44df47278bba1c9a4dfc38f0f06023469f49b9975607f46aa45e98a4e17a24cbc2b31a8208b2374c00d08e50f8629c838b06ce1b0437483e08d571b04695437186e20ee41d58c250b0a1aaa4cac585075526261c5853b13121a820dfc53b02a206fa24cc373132e12644ca854e936f05144db407f80fe26de6aa80ad814e02b400a49b18af215dc32d49a583560cb460a499d812205424cdc21b0de5265e01e8bf30df6196a4cac9b90cb5263e29d86a1071635545d5898983fa06ea3a8c471029603fc3a84967827a1d5a4a9c391145a06da3b5c66f0ed504460888d66859f0d941c582ce8eaf0e2c3ab8c368ed70c04346447d8b6e1a2a210c4210ed611f24a8c30d05dd0ebe1e083c30aaa00241d7490b86de1c1c0528d0b01560682477c6571b7523261d58c250b0a1aa2461c03300be021a331c66307591f0e28d836f0e0e07f468547418e821f0a460c5390a3615323bbc77f0eed1f8e360836707163a7c1cd8181097e0f823e1c7d70c8d1e6e1b08dd887af099413a415785aa055a1e8c3d719560f4466643d787ba0f5c64b45d9884a17646c6479785f60bf417c88c08f0714e40a781ba8b5710cc61242c98a0e0b24116452186e616aa08ac015022a046c05285208ecb0dbc0d6476380a639ca3abc4e303751d560d987e28de70e0c68e46e789da126a34bc36d0ccd1a0610d82628cff2a2c1188afa86eb14343288374886f10dc3e28d130f050aa6154872489770be429884ba85cb0bfc37942738cde09cc32342e385ca0b8c1a546298c5206ea08bc7a9022d19e62aa83ae8cc700241e1465d8a0e194c3dd8d4c8cb70dcc7344615861e19ea307c3af076216e62188425090213fa2b2c49313710576006800902b9090e002824281eb03d43cd425b8aca096a20bc3d90b710bde17b8416800713b400145af870e2722217c5230cb505d6217817487df0fbc61542b196620ac22c9c36716650a56612829486830dac52a429386820a4a27cc355131108ce18f8232800713e400140af820e02ba2bac6931c0915b623981b48acf12046e7445784ea0a2a184c30908ad0dd61ba86f28a9f149c3ab44e7890210e226fc4df09ce2df41ed8b7289cf0f441ea8b7489bf2a4454783cd152512d6442847f88a2226a22bc1f31b1d110e7518837107e176c42043e1871614e46568e9f0dfe064c34983670d9e1b041cd809313610df609682f90ce60df469442bf85220c2c15f43bd8842137c23e4343872234fa182cd0d051506861c881a085cf195439742d189063574534425386ca146c05182531a150b3e68a8cad0a9d0ae632a847e84a73a7c0fe86fe834314e469f81a10375055e00e804902ae07ba121c24304a60d2a124c5a10c961582102c04502ee01c20fec08d006a06820f2cd15065a06b20cec5190a720dcc68580a3185e34fc0dd808d0341062e03283c282eb172c048841082df011c5024077878a156c208405187a6115c028405589261342021c04300aa01dc0b78885077a05d43828175067a0d0c174818b033a09240f28a4f07b228d20f2c1e507b23b220f2c2491d8d06760ba833d06860ba40c58eca82eb0d0c18285b503fa3904019833d1a620ba4765869502ea19e433d8555097236e20bac6930d8a0a2433f416f808601dc6b883bd040e0c14442412b88d6036e286879681a700cc1d6407780ee085403b805501a626544648209134a04ac5fd8685134d034e03b80430c6e015434b86930412139c32e812b11921b141418bfb01a6036c50f8a0b14f6299c167887310ea177441940db9192036c0028343066a0af4349816f14420a940bb87e9098e372a0b7c01d0d0a280450a80bf13c21cfc3e18a1281b700144f989fb0d0a27f2069c5770c5a17ca03bc00500aa010c06d8219110a267403b819d01a628ac1ed83bd1491034e0f28a1713ce05bc023800513ee00742c28a5b18b62ea203bc077095e189a03bc00513ee267400e8a170d2628ec025819d02ea058c03b86e71ac2360c5d48a5b040a28ac2ba80d31b1108160028695066a1a4c1a18bf30b0a0aec3314175833a26741028174833b0ef40ce4205800a0cd41a182b9040a2fcc15e82cd807a27aa102c00513ee285c19a83430576081215cc00513ee285c19a8b3501ba081646189d282eb12d444240db80aa05d41028207000a27dc50b8a07131e0034017803313a628ac06d870d0c1a0ae45b084b114ba378c02b89f514750ae6503833d06860b1c1758d3b0c5e28ea102c00513ee015450b8335067a0d0c4f38205053a0af415d8bf31456081c2ba802b05d2281c02981df0e1a18346f1878914ba062c51d420582ea00144fb8055142e081415282a314b6274c0178087005e004459b420582ea015410389e7142e0cf41a182e9140e0b340b688be82eb05fc02183bd09e20cf44f381bb040a18c40ba89c3036620920baca57149200144fb84fb09d20164142827f1bea26dc2218174840b015402183bd09e20cf40dd8885040a28ac4f38a49000a27dc50b833509d20d0c0c18e410576274c6858a5b004e0a8c15c8a3b000a27dc1038a071bb62ea215cc9e700de285c19e869306860ed43d083e114ba0bb43b1876505a2344c3e3890b12a2254c4778b510c2a3462102c9e7000a27dc50b8335067a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1e465867511c50cc633788bc844f0cc41138a088e8311ac3a0472b8bfe22ea339c6730cb9196e047888a8bf70d843d744159bc2097a195c1270cea34ca171c7c5082a1f2a13dc307161d08f60938125103908ce180885882eb089c195408f83a6023a0a5c2331c0d023e43c865b0296149c3498505059e225c1b281910a5a09ec6aa85211412023c1448175071630443cb89af05c608f429f82750f1617ec7094175859e225c0e482891aaa149c1b28a09011e026c34981911056205c22785df0e8e1f74395822f103a13dc475817484f70b3c44b85e90f2e09e411ec52d0a0a14fc3c58d1304f5052e11e88430a5a052c3cd484385020b3c44b827b0fae1f1c47c427b96c6213211ec2cf112e09ec2968505050e210c0a5853f04f2267c1b281910f161e346898779045e1abc18382911d2a08f40ed80e9057a193c69a884f13822282421c2870a5a14140a5853f04f21e2c689884310aa270445448438f1a1f1c3c58d1312ae214c6fb88428d5f25a44e0884484f70724296882d11e6394c40b87c50d5e344c227882b05022d8c13d48f38a0a072429688f30a7e113c143882a939f19bc32e475781d204843ab48f9913a1f4c41c48f38f16344c5b182791031196e0e7880c8b9b173432d48eb86aa343c32348dd8cde273a0ccc27d0331123e1ae8996859f1fcc0e980ed044614ec0e7815310f220344c782cf091d1fe62318ce68d43240c2f0892883e707cc10c454f9d062202195c38d1bb10abe211883a83330abc195819911ba054c29d852d039e202c435898f059e224c244888c855f0abc2a7832b04f622ec50280ed0a5a281c417898f0d5e2152157c54f065623ac15786a1017a03b43fc89c10fb61cc434087e4855f14b4475854f01da1f9447c82ae91d70cac2a788eb11e60e0c296898f01da110c59c889a8e8f14143b68747155d23ce29681c90a9e03b415788f9102d0d8e5d5869306ca06441c384f706c624ca475c54f11d614b407687e511f21fe2475c1cf039223ac0a988f291f3113c4cc48f38a0a23e4479844f137923ae28288eb089e270429686e4940f073c400454f85120caa247c89d112a21b42a7848e8d6714b437286b2940b113c42949b788962212444c44b1111230e1c18e368f3720e4357889c8ba7174c20847838bb6177c48245d38ba60d2a2cdc44f0ff1022e1bf8a0480a7014c045413b827626da27bc3870f350fa61c7878286130fa446141f1871a0c22001c4f70005022e2cd81f0804f009c04542b183220ac241bc0ed106d19661b686590d5926e646881c91221269644d85ff1099153e44585e1107100de0f3803b006e153a4a7c37f129d25661c387ae92af270444d494f8706211249bc8a9167e20b20abc59b02ad23665768bdf02ce2e3a1dfc59d077d231e3418cee917f0e1c4fa4883861e0bba343c6870d1233b23fbcd8b13751f9e2718e4e8f7b15646a445139b660e2c29d81930376144c04a84aa8f2715545834363832a35da11ec793034d076e0028363047a076a272c4e511b11616434844b10d50a561d5858505291ed60198da881df1a1467840cb8196203c3fa80ef10bd1e5e44d844f11151da61818e3e8ecb0dbc685465b818a196a391c7650f2e1c8a3b2c79706060bfc45f4723918e0c044a746499c322564328895688e319243b2417b82f617c221ecae3082e1fdc64643d186f20e0c49b4151814a05420dac3d11105054605581508027004c23881b4828b051421e4649814a1922379c05f0f791b660438d3100b206e22e8c5d1101d187e16488048c3b14f430f443d82760052211c44f0a0a19442ed8dad0f961f343e7877b0ed21db429f84dd09b6108c54d87b4855f20ac0e487f884f720640e487e684472094110c1c90fe506663f881c9104505d63f481c9103503b614180ec8297113c44d40ed81da21e408ac1cb104903b60c9853b02a610f41b78d0d022a0e441108d150376031c4dc8151015630fc0d38765007613a412a834b04f603b40cc4115887a05d429d898f071606ec0a586a10baa14f408a82230c3904561c58cad06de033c532800b022a3a82111c53b071606ec0a58cad032630fc1118a651aae3a8427482ae8c3b187474a417582ea0cae43c822d83a61fca0bac43d182a0cdc4d281530a760a1429e8d0d0d9a1c8c36c82f5062e05d4338822d0fb21b6c6e5868c82eb064c2938d551012197c0ba85ed06551b6668687230de61b62391c52d1cca2114439886b1382113c37246f386de1c8a36cc2a70cca372c64482fb05f2216221ec6d90722305429e827908791b6614186f28aa71b642a94a058ce237bc11646f38faa307405e815305322004403880505f608b429687df0e961bcc14288128de717fc37983948533074443c4081853202022c6c0110012046a06fc01301be1632348c6550d2106761c8819c9407357c119464981560052072c64901c926f629689bc81330e44110836f020618a44a98a2d027a026468a4629826e03e43144a018ab235e24ffc32d14c9040e1b7810293fb386c3cc49fb815a35624fbcd410905259e0528966848f08f4123834a8de70c8437949f58d2a3642485c51b12151ba637483b093e702f40908e7a93d70dbc4e149e78d8e15324f2cc011b4234da4f0c36b1385274e516873a8deb356437a8101014e053c4a949cf86021972245c2910915) (q (ReplayFast.packedGroup 6 0x69e44b853d0f2e118c39c40fb862e0e4460a81b7018e032407d873a821b04340a3c29d04fa1152086c361053a0c540868147014a33cc140861c833320e444d88970b0e1f146898161845e21b20a3c147020a3a8404d8b31133e04341b0808f04fa213414484a1120623fc21188fc828f0a24047829d0a7a043434c827d034e2134296836110561b1404f881704c6066444284c9104d043618a829d0a7a04345d68147014a1efc74a4147821a023c5d6882c821b0a740e4816106c2023c14e882d021a0a0435f8709034e027c05b849d0cf61ff4411866f13910436047882b028e0c542968827021a0a343fe827d031a0d6c4d6884c828f023c415852d028e225c235827d109a086c0cc82c70cde0e0c38985ff139a1f643ed87810e621054721419984361ff440e894f031a0d6c33786b70bfe26b43ec87db0f021cc40cc8d32828f0a7424e827d028d058614e8161039309f40524161811e205a096c7bb1d0d023e0b0899f036204b423f82210396072411b88b7119e235c46982cf06ba023c32882a8846f05840968221020a267c0e5829d110221ec41a835d132e194443382a902ea08da0b0c59b025b0884096899f03920a7429e816108aa10343fd87e50fea123c3f5440d87121bc42fd4161853a14f413e81a7093a0a240b0437b906621d41bd886a82c306c413e81051d422cc453583610d8a17dc221809f16a60584589412d836209641b08221038a0a7418a827d109a069c1c0818f102a1ffc323835d04361f5c36b82a9051a193c32885d0815704b4055422184422eb435d41e389fa10320bac36b062e05d40028b0e82eb0c5c1b58291027205d435a81e300291cee266808503111bc63df86c882eb065c0ba45f99cc61f9c2fc416196762cc4737897f02c11bbe33d87388c0b00740ef43419a1218120fac52503ea0d02371c1b70376383411246dd844a00e43f346d399fa333424f8be48abf2f7c63f8169171d06fe1c88751047628b439d81be88ab069c0528454899f02ac3f54455893a14f412c899f099d0abe1d4849a83b30d844ac41a7912e051e0d3884d014a051c144855f038a0e040c78413059e0c541b080ed08aa2eb436a81051676026c15788a903b220fa157c0ed070207141578455902611543ff41d984360762157c0ed113a08e4157455f81da20ac227852d1332205a250c239105507663e9835d0bc207620a3c1a70942157c0e286d310160c541b08bad0daa04144468893106e0d744cb886b0522051c3fb46d396621aee0e2880c8abf0884250c0a5104908e610d89fd0b0d07663e287cd0da61ca414681d90471069e0d38896846f069c4b7408f811e23520d3c1a7039621e20d3c6dd0abe213405281a7133e302a0d3c1d10d76128472b88e9059e208c076836b020a069c04d8827046e205a35dc92109431aec25046dd814a244235dcbad059d166e0e281cb11e9157e052847e89430744474447f9c962cc4605440b8fb21e046b442d3940a212a131c5070b0e11442af42479a5a13a40828191062a0d841c38291048e2c3a130c6e5045d0296052884c84bf17fc4cd40a5814a217210fc555040108766d98dc8839f1fa40e7880283330b4c12f40a5833202942cd88790a12063414485d5112e14ac5b187dd0eda14fc3ed87310fb21e043378383096a11fc3cb84c90826226c4d2889508d62ee43a084a10242304405e826304c2087c10e8c3308161d722cdc879101a0e2c69684e316150ca633786ee83331a34052832910f206643f0853d133e263c2674329901a066443c865b0e12267c4c78a19112e1aec19444fb85fa1d220ccc19911a2066447a852d09f622044cf815310f6122443344fb8cb614941c188971102267c3e8887b01d22762194c9a510da0ca444a419986c21b742cd819909f622ba2cdc897115e267c37183830fea1fec3f8837b06461f94143859a8dc7267c44b83830a4a1f4407488e113b2239a370c4fb03311b761b0865b101a267c2928c3709f603a444b8383113a276444a46bb87160c1c72c8c1289f7149461b89890359103627d840c8d1b073c3f944558a5a17fc2ef8454814b2174052822d175a1bc2300c65b0fe50d4e1a788ec814b1bc41b5868d01da225c11681ab014a0c2c44e83530c011a361b58e47045a2cc459d81ab1a5a138c692889d0d1a307430088968d1b36cc6f94601886e1e5417d886e815719d411781d50e9902960828b3b0fa202ac05284e3027a06e46ef8188854708bc43741a386aa068c15182388947194c34687b70f721dfc3e384a286fb0df436e8dfe81cf0cbc07345a7801a00240b04527957a05c45b6446f80d205621f6c0dd1bad0ca619481d50d750cae2d38560865314c419540fd852e03f4237431f863e05dc0b68aa4863f2afc0b58bbe85b30e143004109863e1b8a07ac0f50dc2042201bc3730a4e22e401b429b8cde0a6c5b142ad8a6a0e0c09686750d760b643ed832907d904261ab82ac81f703ec08480149013149c69687ad101204bc32f45138dfe1a4c14085190a25210e298866f1a66356c15947df870a27623d7c65306b20aa23a5c5f717d11ce63378cf0872b1464360854c86f726443234321836a221216bc2fb06f61f7c3a587db0e621f6439c8671072a0c8418f826313e60b5a23ec7250cde1f6436d847c8f37194469a46018a160b9a2a9c6010aa5) (ReplayFast.packedGroup 6 0x12d42978bab01d2355404d808f01f2140c29f878b0f1a1e3c68987790db61e4444b810b112202b409d84f3137a0c643358c0712d1042e32a8bab01d2355404d808f0a0616dc348868b05ea0be433581a3021609f442541a3975603e46aa80ad027609f460386ae831b218c42d84510a5e14fc3c58d13175603e46aa80ad0e4a042c27989bd112e21343358857027607fc44141618a0620ac13e810b1031051e031880d038a20920a0c28901cd04f63ac8890826f20ac131882c823f21941318862823b08641b481b4821714b44e68884818f1f4c3e287a7018d03f617c826681cf039c43c40fb8caa0be41be40e7839603260318824818f23bc3e9408f8a0a112c1cf808f0f1a14fc26e84db0841023e3b387790779022e18881f280c7018c04584bd112d022e04580630f5a023c0df86d517ce041c26480c7027e308471a818905ea273c44e40c7891a08840638379023e0dea063c8770a9e305c433408f80c6022c0d5832f16462f9c19681070daa1eb424e829f026e132405380ad027a02940db818b00b2062417a808f139e2102047c1890a7a1b2424e83110cf60f440b0808f0fae21b433a828f16062a0c66c8e0707aa2122047c52b02c21f743b6853f09b2141c073408b81160324031888b099226da045c08b011e031c28480fd01f614ac4d189bd108220cc35f81f4811f032405b808b0a56018c063850901fa03ec04789a31139023e0c6851f05021afc1b38ba5013e18cc047809d163903f614c80c78192022c2958063018e03ec07e88f7023903f624e851f0d7e0d9c5d2809f0c661bba063c0c7100d023e435808f109503ee14080a48193022c00d8e9b019220c43ff80fb0e1221046a687c51a262d8c13e882e81f7074441a40c99d36018c28e808b01920e2c384810b0892203444e81bf0cde047c6a6865d0f8a1f343e78d130e521b7c3238b63064e21b409f8d2501fa03ec27785d70346026c21f83a912a62132085c01b00c6022c74d80c90e1214ac0a0810b13461c24295853f0f16344c5b1828110a9042e28e852b014a26f4432885708f604fc692864f01fa254c276810b055d050674d852b100604764d1881481cf21d40478854819321e400d81d1069a200a063ce9b0a560de4194408b818e018c36a853d0f5a1b2c045889b00c61eb422185f70a7a222c22787f8818f022c05b880d0df2226c41c808b0f2e222c29e8463013a177c58c85a91ae62c6c13e89a48117018c04586d5026e0a2a049c83310e6097c422408b8df20e2c4068509093a018c0c9801b0a7a022c09f8d25184213bc278827d1b6638341d285830126031c18786c51402389419782ed1cce0ba2063c30f06ce17ac2f2834b13ea15840fd82ef0cd6092410c8085096a2694359408b90da022c03184c90a1214ac25a82608117022c00d81471005022e00d808b0c9e12ec401408b893a0b1c33d8063003614f406380a5011607241c58367182219d451e80c9085e38340f380e70a3a132424983e681cf14f42648465096a2e3403982ab19d9032628e800b02160ea437389d4818f147429e8391011606ec0db84ed0192031c6b6849b075228b4591832f0d5a09f4366408b8242200c17c828f0115018e44a811d00c6039c0528141034e225c0a981f68443224c43a8889137907de296889d05920b442618584834f11ac052852d113a18241ac884301b61d5c43c4141823a018c2908c1d112e30845d580e901ce029428181f702c1039e0318635112e039c29681bf0c1221e40d382810f2d039e08e8bab185e05f40734063823a088460e81371bfa149460a832d035a02b4032805900c6342c0a085d5046e029400d853d0cca1b2432a81a718be335c5f78b010b3a06141ea876f1911088611b811d026e02942928503112e11ac1108c3701d2036c0e989448443088400d86650a7a1b24324893b047629f41c18b6305360a844958e070fad069e29681a6846f047411b88970baa21e408e8237112e2eac07c8d55015a307403281530baa14ec14f80a7027a03a41b98137014a14b4281801b051a14fc224828b0bce35d416f84c31cb617e2146c5030f161e3468987790efa19ac25b8469057108ee28186550e5e0e0c49d4237975603a409b80a50a06074c42641f783ee1f5a110c52d0c1104de14f80e7026e274c09e40e78722254c0dd80f90c5213b407341f78ef21e420fac367013d047644a801b0a7a203414c85d503ea047414c85d5112e029407a886c83eb203413e8298823b3084187813f0239074e1c182e683930d3447a41bf803621720d3c2d111390666478861f102904766d98dfd023a1cea0a3c2c91029047e17c8672821b195417c829a81eb0a3c17c80f4811f230c5fe401b803614242818505021a023c32d88ad133e237a047c10d028e023a086c01b0a0234b474d401b821a006c300808f8faa267c14e84551c960ac40fa81bf047614a400880c91826225c4a98121011e2344433876110f5023e0e984cf0fe9006e00d829d011e09fc05240fb83761b74371401b821a0a2c086853d0d9a006c5d68b310bee1e5c231844319cd023e047882480370434605801b0616122a00dc10d18160e4460a801b0332227200dc10d18160e4460a867b112e14f4366825702c60db43c380fb034e19bc266817d02fe0f2c5d18b030036148c08f85e50cb2162c0fb87b318c1))) (q (ReplayFast.packedGroup 6 0x39ec0dd832d13d102f628d85391a6e27fc68540af86b21ac203fc01b10a20d3403f828900c501fe05380af06ee01fa057c01b014e1a64036849d0d8a229443e8e950bfe19bc30a8e168157006c4c240a7803601b4053885510a21eb4129884f11b6211a053c34d00da026c12983f510ce22043d6810d10f5026e00d889880db0d34036407f8036229417f86f705ca19a441e8511113e02bc447406d80da0a2403f406d9222026c263896d00da029628687ae813701fc144801b127a24541c0818f00da0d64329864705521f5c286897517ce35bc04d892d014a0a6a04cc5110551024e074812a80ff01b403f881f103220ac36a88270a6227dc389407f80fe01b404988470daa093442780e90fbd024e03f806d012602e4126809b01d21b5429980991a1a0d6409588a10e4e20ea04cc3590256228471d888c812701fc036835910fe024c43d8d6f17ce20d404d821b0e5a13e2049c50d10fe146c6a6812b0f9a03a43948d371a16026c1b7883504361e6203fc01b128601b400d83590d3221f436a889f08d6120c3e680db0e5203a47508c370136149414184d7116220f2036c34d01260a2404986d5053a026403f806d014e25344a489090caa11f42658940814f0e0c14e8093013201fc0368525186e03a46ac809b1a1a1b5429880a7125224940648904814f01fc049829d013201b46ac809b1a1a1b540c78531053a22a4420893706aa1f5c6e580aa80db0a7c2928c3701f2356405380151a1a1b541b2849d0d821b3c2708ba7006e38942f5843b0c9e0344265817d030a060c61183c10b8201b40f480df017a213206fc11d104102f64d282ad10e611f4434407f8036024c04c88a700360a7c2928c3701f2356405380151a1a1b5414e8037017a252c48389470cde195407d872508fa24e43ec893f061e1b6c03f81f91a2e1a2a05ec01b0706149461b80e91ab2026c68686d50a6202f4491892712020326389865505ce0d543eb829b09b2280c4d640bd831e006c298889f114a20f438983550caa1f5c055c9ad14060a6a04cc093013202ac12680e90daa228c41682d9112502ae36082a71011026600d8093114e1b545d580e90036227c4288099111d024e0498305015625cc35e87c08157006c04983051a1a24544bd893d125a063c1c283731aaa35d404d87250c9e0a6c3eb80a59abe052a049c9730f5a2eac07480928133142c0e9409390f6207c16c887680c725c400dc063045a006a031c01b03a22034052801b00c603b444b81cb1ade02644138093086e20b2049c063014a026404940a58156029400d806301da0d3444b40ab822a006a049c01b0396018c1c9853d1d8635bc41380ed112e14ac5d686090319006e049868d0035024e0d388788037024c05580bd10f2037c06481cf04f2006a064c259053a032445740df915e037c0e7825901931a640cc8153019102f605e810384fa21e205ec0ab012602f43f98223023e0294064c8dd112d02f605e80a50156024c46880c911ba024a064c89702a60b2443340bd937202ae40688790126018c07688971ade040c05580bd014a0324074812b112903264b38ea0815721e40ca806310f2024c0a3828700c634346b780ed112e14ac06488911046042c44680ab0fae21ac3e382470906216a064c0631ade03b444b852b0a0e113c450882b08d6063c05580c902b1051e0318879050e018c686809301da225c2958507028e2244372810a828f018c6b7809301da225c295884d028e22842ed85be828f024c03180ed0646225a064c4830cae0b8a034c06500d23042049c09302c22054049816103461c2406481470fc1068e049880702c3227429e8bab10f217a438486bf00c605846ca865e829f1dac3db87b91a261ccc19286b6817b02640314093901a227443c81ab023e225c04980bd0036053c43682f710b9053e0d387f2817b069c0d94093834e30bc6aa80930fe6032405381a3029e0d8c1348c108127069c0d9801b023e225c1b98d550126040430080ad182602f44268383134a2d8c3ed8731036a385441f41b58d0220e20d9cd0d0c0106ae0d3822281270e1c1b98bab1aaa1a4c49983630b9a024a0d3c28300c5068e1b286f4832b09e4031411f8baa047a0c6c1cb103505d6070811a82c30b3c076806282b325a41238862828f0a1c03141458b4a0bba0a0c05b02b104f6286879a827704140ba41378a1e33fa08fc3650dc1039e2988bb881bf0a7422a40c982c6196a063c4310bb1004e0ca80128127065406f408f87ee183a031c0c9038a039c03186d51019018e41c88950282024c047801b01ce051c031818f0a5e130c1b28897023e031c09582d101d230dc7508525013608e413e82d2823f140c4318d8708461f2c42d877b0a4a180c3cd409381262272063c50308d604ac16880e9018e04f2085c7131095018e073814700c6042c1b2882b0846208c6ac827d013608e440c410b8126018c41640938036023c0a38063175603a4412885d0a0619541c2872f0986225a047c88501ce0a2400d808f01ce051c031810b0a5e047c00d8dcb0a5e1994073853d0d8a13340498467102233ba049c365013e149414f8d59014e342c0a2818517de0e6c64481b307120be4049410b86ca206c09b882d1056136c21180db104603a43ac408f81ce051c031801b05122eac0748d550136023c2818161031a) (q (ReplayFast.packedGroup 6 0x7fc64c432f804a09ec65f42f586060bd2195c025179d0ca66758aff19ee099c74e8cd285e70e5c6a38e9905e50c9e193825f04ce2b4a193cae104f6325a155c2ab19822ba40128c9e864b336c13d8aee864709a40f58ae485eb0bd43ca431d95be07ac64a431995f633440128cb0812f025c27f4317999632a40128af2862301cc747802b158d0aae1558c9304ce2b3a155c27b05550c2e63e8ac104ce31c217fca4b03c1074e0e9817102ca2a8a0e9c1d316b10bde1f281f7078d0bd61a8835285db0c1c1b0829118360a246a582e7841216ba172c7170c5e16ba171c02515850b7e63a82d998ca098463642d7827205940a742d395da009466242d1897e08dc34742cf82b626bc1c5853913a90b262128496857f117c04d42b9811a18aa159c4e717e900de01b8896855f2b4412f8ade855b3284661802515d50aae56e825f15d10aa632586768543371407c429f80120ec214dcaf119ba099c664402797e2341c5d18c4101b2059401342998c860caa147c23711350926124882683870a3c0e187ec851f09243288814851b098c1308c9e81f30f2c07c40df8796037a143c3cb07410a061e583ba84f70f6c442426987b22212133c3d51109098e1e9888484c30f3c442425f879a221212dc3b7110906fe1ef8884836f06fc0db40b58bae02d2022c3d50089091e1fe82468347058c0d141cb809e072a0cac17d03290966355809a81cb12cc07240518af60142129c2231ce9093e6b186970d51092640781c310f5091e3f984c71b3108ee0cd87e08473174c27f413d858e19ec086816302b6048c57c82c70cf604340b1815b024619c417e89c681db276409e86510a1a0c743bd864481b703b406d406b8b6201ac29b83c884670c0c11941a38322064c0d142378b6e221211acc23078908b62268884844f2b9c0b88b88831b22140c687c909bd088e28c809a844316046dc421b8cde225a0bdc40902f622120ffc39f1109035606a842c829f0c043378531029d07ee1bf82fd0ce213ec58887b909aa34ba0fcc3c10aba156c0fc418d831a07ec5ba83df16ed07ee1ee83db170907e61e1800f002215b20d9c5c71d11056629c81930a321a4c74f83e10d9e144c360854d0366109c0ac41f789720eb20facd2704621c443d2825a83e7074444341e986c209ea0f3c51b1a6e342c60680590379073e0e7895c812f025c1a541d5812a12120e9c16b152d07462ac8eb8839f194c32a89868397165c2e141c9908e073440041c582ca2dc20dfc17102d62d6a0dbca9902ca2a9a0dac815101e042440241b38a8e12aa053c6650232029a0d5c6650232032c6e58b6e834f2f9457a8167172d01160228b0d07aa03e20d1c8b311d2071c47a419987e639b20cac49307d9063e1968b2a82f705ec21e8417132506365478a9307b22a52052c0a51b0906162ae86e882f710f40bd83db079a2b5a0bdcac907aa323a0b0c24f02f5056629c83950fc611820a5c7771a65051e3ca889682730c0409c4071809601c20a1c37705ad042617e8108827707343f941398a6219bc25141098ce20dfc32884fb0dd604243db412d824a1c940ea80e68257186c3c2411f84fa213208ecc4d1776127c63041159ae60d02076c78311fa177448e40db8d42246a05ac4430d9e03b406d85df01690436129809a82172b9c0b58bda820f2bf40bb8c86820b149c0bb8173152d03f63208599187503ee02c808d1ada3032028c4011b6d006e00d805081f3006c22940ed8036223a06fc01b08b1036e00d8930816b006c4c140b39caa348a057c54b081102ae0528408814f372c0658ba0814b13143f7409f811a02ca04cc51b0fa1024e04880b4811710d46004081806e130444b407f806e225c036c4c1013500de01b806d00fe0a041c48b99175a2ecc362407f806e2ecc03f80ab00da04ec049407f975a00da031c86510361f7c42f403790ba027c036827f0cde018c24e80370cf601fc34c86c70ca6341c263866480ff0d3401b866f00c601b44b9819d0f5a01fc48980a7121d01fe07e87ad12ca25a432a847d0996258201bc34d00c6131c01b86990cca1b1c324835907ea146c03f8081122e244c47d866f0256143415985dd025a03a43e68deb1a6e1ca411a4081815e02944bb407f86b20dbc6868d0b01d204ac489809912d500de1a680370f5a25ca01bc07f006e02044be403780fe018c1fa808b006e2462045c07f00c6022c4bc8037806e3552045c0630caa02ba040cd5500c600de01b806d093a04e418880db015a01f435a81430102022a06dc06d02720dcc349838d0a3612740c88227141220244fa809108e6368a057c47d0e0101fe13b806c80c7018c03f40a785f2195429884a880c7018c04fc27d00d9018e1a6806280db027c5d9806d10b9027e426806d013e036c34c80a7071601fc6a88b98814f01b404f80af014e036a049c99f003621f4049889e81b7006c03680da815f006c69284e31a5a256a04fc01b00da027c05786d5113e027c00d882910e2102c37640af81be029e057809300c5027e03680df0d32029c1b28d51013d029e03680df00fe0dac08282bf014e193c1c1850d00c637a42fe40df8036036e03f8bad114d02be03f80a78036267c44f409380362334438407f80362182036c06d015e029a036c06d00fe094c04980bd020e25b2049c06d00fe029c04980bc8193) (ReplayFast.packedGroup 6 0x26ac0b5817713e2288c0fe847709d634fc7118a868103026c04084c50085020604d808109d206b468580350d2616346fc89810cca1fcc6e5844682eb13fc242817485a71b4404d42d1979232a424f8c8e85432f1c5e7826117ad0a0643c8275838e20920edc1db111509b6383809a84cb12e404d425982ca2e1a125c419083a2c5211cc25f153d08be0b68c78845b2a9c0b68ac284530d9449741ef85420a020f4cd9f0955076e116889a828b00740d781450b8106be00e8d4a82df0c9c0b7413f84b204e6445835f116a1f2c36d87c51a26026c09c88250e4a070444b84c10fe504e604d8e9f024206bc44b822f10da000c09f885d02721fca0d7c09b0baa054c3f9886d0ce20bf4168416182ee05cc0b68ae1170605e45ea409d9126205404e8840815f016c0f740ab990631ac1308c72812f31cc1718c6a80f701ec2fb4071981a06ba035c01d0c45012605a85f70001000e1b0809b03b20e1c14882890d82000c29b804900e200143f782830a2a11b42fb8443002e01aa038c291060e0d8473081e88093026c00184bf0006026c0ec86c105120bb414180ab095e12b44dd400385220c1c1b08003012e0122001c0030e320c1c1b08b0f013607643608291070e1314531820313bd012604d81d900061c64182830706c22c3c0fd82750512226c3608291009202ac12581db046e01c44e88a29136a107c0cd880a815702ac04d400381360764360828905220c1c1b0800305da012404b8283015717dc2218070812f361474440718a9601c2024c62705c9000e04d81d90a920a0c1b081fb060e0e1c148828901360764360827502c217dc221801700060124107820d040632bc2d78d9b015e02ac3f784870a8a01ae04b823880070a441b0838706960764183826d060a0b4c2ab81d113760bac13280030452081c04b806b015d0c16104870b0b5d0b4e148838703b21b0418382d305d6081c33680ae85a7131439a4161912e026c1a48695068e001415e81610bee110c337800103a21314330416184aa15fc0b04275850602da12cc289113507ee169809b17661fcc126811301d20434412888b112a14d41c28275113a096427083870c9e07ec43642758a16194435c87d70f8e0a2413a42d384fa0a244d242c7838e21e213ac571113509ce328882c84af0d5413940c98a3614e406442058aca05ea0f7c087097205720e5c5171c9902fe00e85c080e301c405f8cc704be336a05fc26904c232f2038cca51922098c64d40699966015e669802515fd012619f84f6803b082400e402b865e2b9a00ec57d00d2007403982130af615dc2bc85bb0b7a15540248c771936338c627802b17521c3430680710e060b145a38d4300ad01c6034801d0aee01242bd85bd042a09ca024c5bb1a860122029cc6518da085403840498afa01a400e8073042615ec2bc85bd0aaa158c0248703058a2cf41888053017e015c5a08b490c422cb205fcc4318a2360412b405783962b9c63c8e791b0233a2029c71b1b06077c3908e3900ae31ec6218c7916822ef42e2825d00a6360463e4057854a2ba41028b4a809315f403482130af615e42de80490e36360c10a80be8093084c034857b0b7a085402b80490129015e1ad8ab08093015c56a8cbf009239e42cb81ef055a22ac1638275179d015e02b87891a76378c16382ad0cfa12c45508025178d09d6258867c84af1a14629416f85a6328a05fc07306220aac5d4809598ca31b4038c0251571007610a82090b7a1e7c2a585bb0aaa084c2de879f08c2145c2be857b0aee15e405f82c5012a09d400e8ad315c22b0c5568ab500562ea4386860d0f12057c12b8aa6803b05bc6358c19192e00745d4817700e21c520b7c37b003e00940248c73184e2ea40bb8c5a817f16ec10985bd0afa15ec2bc80bf02de09d61bb8b0082df05bc1828c6b18322d0c00e8274860b007c0128b4518e6309c13acba90e1e08120b7cad315c22b0c5568a8d156a00ac5d4834d06dd02fe2bc85bb0aaa084c2de879f0af63a7425c8b3d078a15dc16d84610afa05bc6c08d531b4a09d46e58b01196e2fbc683801f017d09d6160833f1ce21a7c5258275060905be2bd8c49156a16f459e82130afa15e400f8c5f188a300c5dd8ba90e1e05ba1bdcc4d004a2ad212bc2571389025604a808d08890dde65b802519ad0dbe5618aff16022b4c55681cb0056178a1b6c9e31a610d36386860d069901c671c807086d3015c1df427384e6326a1adcc47004a312a197c32f19390d360af82571c0509ce65e802515c904ee5ec816b15c901a62dd8069113503561c2827280d316f4116888b0136035434c84490af615dc2dd87e70a2e279c2de85770af6112404d8b09081e110406a85790aaa04ec3f9834d06b63a7459e83c51ae201a46c084b9104a225429a848912a221b21adc449042a0aaa1a6c6510ca6225442e83131b82267c14180b08277026c2aa8559098e13046a98895112e19dc328866f19aa097c65a40d58af2035404d84e11139035604d85bd045a010c224857b0aee15e42aa887902761f9c2728b09088213f4207889d17f2094c4d880b11cfe035442e802d078a225432a82aa827715dc2bc889304a626c442d880b069a225c260813a86ab0d5412f826715950d56648827b15b10d4e1aa835304f609a455d435598ca2ae40f58c7486a72adc0df8c668683)))) (q (q (ReplayFast.packedGroup 6 0x2b62029cbcb02d62b2a020c1d300820d3413282c104b2014c5c880890c9a2e0412f8b7880a709a41318b7900a62e02160c2ed173501061a6826503a60594165825905822f84044864d00810b2e1768be8858309a41318bcb00a62f4a157c3ff01a5096612c8bd880a7017c0198052854b0ed410a8207041a08445b28b8516ce2dac0ca859d1c8200cc69882c1172637245ab82a511561c843af836906f6243409288c4855b09841318b751c8208445c5868916d106560ca826304d22dca0cacb7f04be2dda013c195004e09dc1f0826904c6325213bc027032a0bb465c826119b1009e13b81951c82009c66a82110d1231c2013c277004e065413182ad042231f2156c03302da34c45ee402784ee390401982e505da34c401381630066021c008808b0f5235f45d1816517e1009e176835b08ea124c0218a85004e16240474277832a09dc0d6428d863a09840948ad0835b06b456f81bf198509de1768cd905da04a4581419582c6332c13b8af3004a099c6548cdf05ca05ac0b88be3172a0654249803d01ba022c3d44277999609dc5f1816d0422320213bc27719be097c65480331a6109de1768cfc80ef109c03b426d997233640128b0284870ab4157827b04ce3252117cccd037e2b82113c2ed063107761a4835b090206320e5ccc7004a2bba0e4c2ed0641069e2d180be83471c8c04b418d89fe020619a8080826b2f3412f8bde81c701bc46c81bf034d014e33c82f680832f4c12f8bca8027004c3828041002634c431881db1b520bb40bd85771a9602fc15687930d4a0aac0bd82130d0a014a020c63100820c9c14185f6808318c400982ed008201b41aa817f184a076c44b822f06aa30940bf873f0c5e0f72020c28d0fe618c400982ed03b6010409a803b006a01cc382817b0aee352c03582cb017e0ab4015822b04da162c3c986a5055609dc2b9863f03ba154c0e44041851a1fcc004863100260d7c17582ed0086089c0718041034605ec1a984af02e606320d1c04305d60d7c3f981a30016309424081ca81c72eac3b285f680831fcc0d180091a9e0b641218041184a1604240826509fe057407185cb071e17d42f882410ae9090e004800d014a05ec74584af0d4616a4071838f04850b6612880b6844f18c414687f300d60b2c31881db05da089c13b89a4851b08540098705005e1ed43f9863105da08440ed828d05b205cc1ed428d970a05cc63a40138c62004a137c21b196a33e41348cec812b02540eac1d504d2097c66441d59926098c653411187b62e12085c263179103461bb81d50221025666e828d1981004e009835f05d60bb402181db0216034413785771a960b2c05f87930d4a0f7c15682ab0d0a084c04a41dd8622077403943df9b5209dc6d9426f87be05ec3f983551849034608581db00260d7c17687b5042a0f9c2fb8521064e034413783e9837634021f3c7b50026042c10a81db05da09dc068c0d1043a01b41be821b0cf60f866618cdf04c23282117c17b0aee352c33782ac8217042c3f9806d006e0d7c0dc8d01064e17dc08587f300da00dc1af81b905063402085c1db05da0f8403582cb04ee26940858bdb042e08ba1f0c16306be06e400982eb05da010c1ef83e107ce094413643e78506353a1f0c5f71c1e0c9c6aa8d4e87bf05ec5ff8c251b52262c240800b0395004e6c082ed0026225c1d78e6d1d3a0f7633781e08027010c175835f00ca099403687f30026003c02f8c05034a0644525898a802701b41af82eb00860f142ad87930b52004c19384711a9d01960c9837b037601940c583911c3a06921edcb7d04c22dd2139c32f1a95057e49783871a2102c62b78d2704621c34388860d0f4a057c2ff8e90812302c405b809107a5065e15b81971a79072e60284fe8387070c13982488137072c04d42f785ee026a064c0c901350f666b2809a85b70b6c04d40af815e026a167c2cf01350f564f5809a848f091c04d43d39612026a0fbc1f70135079e0f3809a82b3056404d40a5814a026a1e8c79d01350f3e4f0809a8133026404d40bd817a026a1e6c9e501350e561ca809a8287050c04d43cb9216026a0cec19d01350f264df809a878f270c04d43bf9182026a1dec3e901350eee3e1809a8343068404d43438686026a1dbc9cb01350936126809a874b3a7c04d43a189c2026a1cfcea501350e6e37f809a8717354c04d4385974e026a1c1c6cf0135028e051809a817302e404d43819a7e026a1bfc59301350df61fa809a86f739ec04d43779a6e026a0dec1bd01350dbe29b809a86bf150c04d435b8a82026a1aac4c701350d36262809a869712fc04d43498a2a026a1a3c4cb01350cfe35e809a867b14e404d432f8d86026a193c6c101350c1e22e809a860b116c04d42ff8a9a026a176c54b01350bae2a4809a85cb151c04d42e38a36026a15bc5170135045604d85170b3e04520f0c1e1056e2bac1348af2856f07ac13d8cde83c332a456881bf194106b6131812915d5020604081ad0086026c2a584cb080a13143f98119135605c44ee41ad813602042a58043099612fc20284c508061fcc0d681d90cf6078410d89a683c3225c337817102d6276c17f89ec835b1fcc278833d1356353c0bb8171037632b451189dd03c20adc27582e1150d020604d8081133e2ecc2748d0b035a1fcc04d854b067a1a4c02184050806) (q (ReplayFast.packedGroup 6 0x6641f0862d08820a140168090811309140368187112e0d1c1aa81c30222075417880891caa19bc63e825b8d0e337a0eac355055e01b444b83470cde08541f0411183860d54157824500da061c1448183006e0d1c3d0867b03a20df404ac735042a0444070809504921a2423c8c9883870d541578245051201b401b834703861e8433d81d106fa1cd410a81d483870d541a3806d01de18c41228289112e05fc01b81c30cde0abc10a824b8496098c12f82d0849732541348cca83870abc17880891caa09bc445821b038600041bd809f049503be036819901de01b4144889702fe00dc1a383550c2207cc135833d06f60bfc15b82af013e19bc5938cd91972096c3b8426b80da095e01b8d0083e701b4144803704b107560e181d481df091403681870512225c0bf8037068e0d540cc82570cca07cc0778259847219ea077c0ef1c6107ce6dc805103e5095e0368037030e0a240bf81831a020cf40dd8337065a083415d424580da0a2401b8223067e0bfc0efc33d1a0103be07781de839b01b444b866f060e05740e6423986fa34020aec34700da0b640ae41cd80fe07341448d00839b01b41a38307056e0cf41be82ff0cf618dc0cf41c199b233c41338b02827b04fc44e412f839a209412b87f30472076c0e381c1069621e4406824d017207ec1d08383027a1254097886d048a0d8a0e6c2570fe608e40ed815910f207341a5834d101a225c44a8373078e365c436423984d60a4c44d8259021a08e212cc449052621e40e6825910190a4e44581db04ae1fcc44e88250a220704406834b112e0b1c0fd87af10b909ae12b87f284b31b1c1df4257868e076a11cc89d0272203211acad3037e32aa117c22f004a04a45bb422f952a0984547422797a22a7c0f58bc4817702ec011416182c231ca0fbc1cd1019077e65b8cd704be33ba0ebcbdf04d22f920e4c33d1319042e15081c902162f120e9c1730221072e01986d881370ef41e4809a807300e401e837682cf059c5e3832b1541059e0b3826704f62f1209ac13517a901c61718070839309a412f8bd0835b10940c64071849a0d942c680708217042c15040cd819a389c1d640cd9c4e379c06686fb0135067e0d68cdf15e6099c665419b914603c440a419584d60d0a088c19502210616237815b052e2d7a0b3c2391539057674e839703c104ce0e4817a820b090c176826c81270d240c88d670eca13fc01c809281fb041411780fd04ce2bd2082cce1198a04a457640fd84c608ba070c2df01c2097c1348c6e81c3319c1318c62803313fc14983330585005e03980790032095c07e8bf5007200f400b8377020a099c58b80e1170104161bb8b1901c22e1a07ec10500e6005c133801904ae01e431e8b8706aa03f2082c01700f2006403982570c7a0d545c080fd82e21fca00bc01900e6095c03c863d1342005c07e8afb06be041454b8a8906ee0382082c039056503f600c807304ae01e431e82471c423664132889702c6074c082815d05c2181a03cc073003201e456c8ae504c62bba03cc079037e099c663407999b604a465e40738032005c03980790396059c07e81330fe503f600b802301fa0c1c21a81d7030a0a3c663418582522c7c070c19b1019008e04082e506b62ffc01e8493086a1094047818d0ab2008c070806d08e5059e172835b002e058c0b880fd17fe124c21a84250046063209dc30702670b941ad806d06aa0eac1d685590aae002c006841108e6063207ecb9102522e0203cc01900f2089a06bc82d027e1ff203cc57b002e0d6c172807902c601b41aa8247060e109405f8185031901e61fc863d06ee0bb403980791736066c6e6407987f20bb4592407385da2bea029c2e506b60eb41d5800b0ab2155c2b384110319008e01e80e10f5239aa00cc0190046014c1768afb03d60bb467a40538046006419183248047168c0118637017d008e01185a30c7202fa011ce9d04ca0dbc24e8b3d1af635c42d1801905fe36041c582e30002292c57d827b189e2f645c382d501f9006606b802300f201cc02981331ae2315c00b82d90e0a36045f0800105aa1d8c38d871f1b06387c09d849d06de12941328c3b0872171c5c88b1f186a134c00c85630aaa077c1e2829d0b1904ee6c080011ae2315c3828be10ec61c8471c829f092619045c84133808e014e011805281af008c06b8053994a3a7459e805281af0ebc0fb8009078a155413283aa80f3295c517857b00f1014e03680530fe501d668f819e80e7008c5658aef008f15ec74e8d7b001209941d84023808e2b2c03984af00462ffc0e982ca804701cc13285c7155615ac2578aa3095a0004252836f1342005c21c8a891ae2008c55987630e36360c0ef829d0d062bdc72d823480e70a7c248807515ed011e0df8259008e01cc1d7801703ba0a7c2498b8702ce1c145ec4073808e06fc00b84af00e6077409d407397fe074a023c1bf002e0b2c0ee82d905ee127413284ad095e171c0008bd900e63a3c6b880470ad6313c16a87630e361c7c6c18e1f03be30ec099829d170e035c16642f7802e0b2c0ee829f0922338c03acd8100e90a7e1e1829f07810b66036835507160f0c14fc555053d0b2e3f9835500da198a0eec2e506b610940ee818d094a0b061e183c10022397a12cc1bf19360bb465841cb8396329456581291921072e0e581eb04c2) (ReplayFast.packedGroup 6 0x15746e7806f00860bb404a8d9900da16940d78bf5001232141d181a7012216d444b8181024202a418580bd0c9e094c37e40bd8d161edc689877f01ce0a8a04ac00d068e069c0d7806d112e02a43378242812301bc00686c700cf003406c834708c203641ad82e501160d540488425012a019c064819306fa06540c6841b040102561aa83470122171c05e808b030202a410c4091817a02440548094817b036403688970122022c054834706aa003405f81af003a15742d280bd0cde09b205ec35b05ca2fd405e80091909036603780d9056e0bfc19e826a81b30244054834706aa03646cc816e81b30244054834701f9024604583470e09022e037807f0116064c680408b80da225c3378347001a022c05f855d034e00740d780a906aa024417282ed06b6118413680bd8dd206b2048c06d112e19bc1a3800d0116069c0d780a9048618f41098188811701b4048889706b602a41a380c906fa0dec2d981bb0cde19ec0c5832d067203bc1a3835500de00342e385ab01160954145409180da02440368897068e02a433780bc8123024406440a982fe0216037807f1a020cf42d9806f001a0a2c042833d06f601642d980cf01520cf42d9806f001a02140dd807d01b217bc363408580fe0cf42d9837b037601f40428013013e0366037800d051608340c7407d80fa032419e85b280fb01b40cc818703060d54036807d010a225c06481b106fa19ec3378ba319162fc466c80d9042a1b4c13087a31972047410f8db8819301bc13540c18c16269467482ed1a0902f60ae819e815f0d6c213818c81230df433d406f812201b444b803700de2032048c06d112e0d1c030889b046e0c9c44e889b04fa0a0c4d288390bba04aa037c061093a19bc037885d03b22e6433d83890c162694682406f80de19bc24e809106fa0e14412873d11390246436867b05f2322a037c315061e217443680f506aa2252030c06101220a2404b40618512018400783bf001a00e2030c061065e01bc04880bd015e10dc6cb80ed025a25544b180f112220f3c47a40af80c201bc04880bd015e22544cf885c817b194c1ac82d6815f0cbc048809783ee21e2048c00d0fe501be00687f300c2225c132806f065e21e2037c1c706f20c0c037874f123d01be1818153112a0dd44364061867e227201cc2810fe5008e1718191004600e41698765035203040de405388c2003e0488307057e00343f98061111601bc1768289015e18e4319801706420f8c16d805304ca0a1444b82f5001d014e17682bf0c7202bc030806f0642041419e8193060e003426883ab00a6054c3de81bb020a0e441bd8db3015e0afc00683070fe60cf413b821b04ca12dc1d684f5012d02be1728081020a0cf415f80998e0a019204bc00d057e13441728081012201840378105067a064c3f9818d095606941bd8db302d605c4735822f044d02460488105021a0afc00687f300c201bc176811104660264086837b07021c141c7809681330244082810d057e003418387f300c208cc08882ed010201bc04c80c90e0a04ca04cc10d05c60cf400683bb07aa019404bc31b012d024608282e3060e0afc006899f013203fc08787a909a202bc09d4061820a0244030827f01790186089806104fe36ca030c113001a04140488081067a064c183806102770a14064406185c601840fe80d10f61044e00682bf020a024404e810d05c60cf41a1837b03ca0e0405e838f006a0bb405784d102260c6c3918ac2815f0204171819302a207a204ec1e7005e05e46e4837a81230afc0068633051218ec04e8211041a09fc10e8105067a00343f982bf05ca06e41c081bd02f20cdc1c78d63057602bc048409d8c760a240828633001a0c1c3f982bf01020b9404e81530ed22b0c1058285155a02dc33f8838813b222c00b800d09a209fc14280b71072178409d809d151504ee19e81931ac60b6c19681bd1a3609c2099c6390641044618382bf079a02041ad8bff0902024a082c00d0fe6209414482c681a709940694091846606aa044c5110a16228a00cc2ab17ea0a6c00c812904c62ba200ccadd037e3302007c9730bc220d2006c089039a02241a3835500da02441448897020a003c08885c7075a0eac4ca8da1001600342ac8557082211cc33781d1033e0d6c1728081027600646e58a7882230d1c099400f80da225c01b834706aa1c141c582d907860e5c0c582c10ab6003c1bd866f0822222c124815d03fe0d6c1728a33031904160368897068e0d54111833f119204140bd866f02b9041619f834706aa088c464869300da225c01b835b020a1c141cb806503f219bc445824903fe28ca082c33f068e0d5411188c9012903be1468316812b0d1c1904091851201b444b866f068e3a740b18247011200dc12c834702090226036808906b60a240bf803707d201b4144803704b20cb4044835505ca0bb40c381830122358c31c832d066e083415d8665110d0246319808980da0664048835500660884077808906be0bac144817f04d616cc1bd8dfd00b204447268014812303bc044809103e601b4144817f068e0254316844102220dec12b411180b20ae204ac8970cde092a048c245030e0a240c1806d006e0d1c1aa80910f4219ec0e8837d1b720252048c08901de01b40c3889706aa19bc63e80911c82014412d4091868e01b444b866f006e))) (q (q (ReplayFast.packedGroup 6 0x9431281a7035e1694014872b0b660332014cb9f18ba334c68287ab15fd0096007800d11ca0b9405d81a90051004600687f30012007c007800b002200ec0d381af0b4a09b40b58ae1004a2ad2008c1b7001215542ae800b0b6a05ac190822d0b5a3a5c0158b028013007c172835b001e0034021800b017e00b419082c5037200c40db816b135211841e083c504ca0e7c0088009149610a43d4403b82d62bd2018c00f11ca08dc3aa8b4e805b007c00680bb036e1fca014c237172e08ec590401f803e16d407e802900622bb41348ad30b6a03f4006802d09a212b458183c51cb600aa018c1eb037e328c6c08cf10d0604c4677402d84ca0f02014c01f0b6a03f402185ad005a07ac0df8ca314a233c401488c6805b16d407e85ad00862bb44d48b0304d22b4c014802b8d062c02014c5550aba00342488c230cc213441d5822307b210ac0d2401f803e2bd4005802900c202fa014c5a50b46168455a8ae10382009616a849f0179007e005801f19c200a431e8b8f008e33140128cf1005616943d58c54805701843ba402580c206ba00fc01f004a00a60b78061034d009600687f30c7a06da00fc27b001a08d400f87f317fe038a00fc27b046a03f4006800b003e189c02a8c5901c6062c1cb8d47169e33f4194825d0e8e0bcc198401f94be03f4021836f04ca12b425284390b8e33f41d18b21187235c403c8c590ade08c40ab401b80de1fca005c01b17be003c00f830500162f9401281a717a900960058be500362f7c00f83050826003c4f789f100522a9c012801d179a0d6c1fc8775086636940478b050b4a01cc5f6803f177602c45db4029801608545f2400b80362f7c00f830513de27c4006835b00162f541308129179a2a9c72080330866031c04785b903962fbc16d8d4f0b12372c189869e8017003400d8bdf003e0c1420989ef13e200ac1f7805f0de639b45f68c0d001600c41cf8b05176e01dc0fa8be8803f006c5ef802d00522f9400789ef13e200341a6835b05ca10143f98aa7036e05dc5e1801f176e0ad401d893502ea104460285cf018a2fa416d8bed17de184c0e7401f803e00343f9801b17be00b420281b7007a2f341a6800f009624d402280f3045627e45828d551a4e1d2a022c01b17be00b42028aa700522f941f58bd5007a01145e6404b805a006c5ef8405154e00a45f283eb17aa00f45e6829d00da01162a8870c803f00343f9801b17be00b42028aa702ee2f0c1f58bd5009600f45e6801f036e0d340148be502320a7415a8bb700da1c3c061402d8036014c5ef402980362f7c007840308c1006e00d8bcd005200b40228bd504ce2a9c7208bef00c2085c0d78bc30d0a2fc2022c02d0052006c0238bcc805b00a400d8bcd17ca06fc1318aa717aa39043d08bef0d062fc2014c01b007a2f3200dc02900360e74224827b026a020c553402980522a9c00d83f117aa00b45f6806500360e742248061022900b603284130036165407b875b1ac2083c3a28bb68053101c00dc065005a00a400d402d8892075c2098be5160a024438e402997ca185c5f6861917d2184422481d704a20114209834b005239fc050804d16522eec5ea8b2f0b3a013c0f7402997ca18645f486110c2e2fb4128844903ae17241ce80291a8617ca014c449077e2f9430c8be90c22185c5f68251008a104c2e4865f00ce2fc42c780a11ba22eec597804f03de37745ea401b8892075c5f2839d00d200a400d809f077e3742014c06917ca15a422481d7073a104c06f87731ac20a1c0148b5b17ca1124016801b965e006c1f98bd4805b00b402c808d1ba2068406740698892075c5f28aa700ca007c2098dab1cfa037a032c061025d011603d80b6807b00341ff87f307fa2f941f28bd50b220fdc5ef834d001a2a9c0db8177007a2f0c0328413056e0e9c02282ff165e0cf403482051b7e045a034cbdf044a2fa430c86a7176e0ad40754065814a0ecc5db85810d4e18645f4402b954e27bc1f581eb179a00ac0ee81b7059500ae00683eb017607ac5e64023801a00ac01187f280570434021836f05c60194006809d04ca0bb43638499033a05ec035806902ce1fcc4d2816b0056025456d40699aaa30bc1718191133a12aa032c4af00c9008e021815302c602741b782e3077e008c0348099064101a61df8461021a058c04e81a71b4a01a44d282b10426068a070c805027e21d206cc14b026d031e0c8843501460ddc1b582c9018d033601087f28073003401c40939ace064421c809280b7016c00687f305da003c1908211015605840b9816d019a05e41478be4819b2dec1308b9680b705ec066805b0216036406440cd801a05ec75387f302f6074c06640d982da033610880e0819300343f940bd9a7639441b4407580ea34ea057c6531a9a07b43b540a98fe621b40918824812b097c56640918ea61d0c07c408b87320bfa036c56b0c09019e2bf8298801b022c054834700da225c006806705da19bc064837d0cf61c140cf400d812a0d6c0488347001a02fc2ae8223003a0d5405e824f0116373c2d28da500de010c23083b9032e02bc0c9833b068a1cdc22b4095817a0d1c00680bf0b4a06bc6d280910446022c0c0835500da01bc04a82ff06e22fd419e828b0012169c066838d07ad02f6048806f011605f45d5823900da225c337835f01160d541a3800d017e) (ReplayFast.packedGroup 6 0x4b4006c34b112d001e004800b064e2054002806f0fe6066c000834b000e225c0018dcb12be0d5c0a7400b80c200041a6800900de0014003800300160e0c1d0836706fe17b4611866704f209041538d45134a22fc065811913ad002e002800900020d340038003070e0d2c44b802b00de19946e5866f14fe341c00580b906ca29b401182dd047e39ba005c001069a002c004400780020d2c44b8005001201bc3f9800f074a0564086812101c206d46cb813f114500060108005001200040298394800301840038897001200143378001001a000c33d8283009100360308005001201bc3f9888b1136003409c8511015e200a006c009000a04f440a400180c2226c11b8007112e0024002806f0fe604340fd800112be20b418080d4800301840028009001a001c086800f0452004c1b2810103f602e4126889b046e225c337806f0fe6222c2ed8511015e005c000881b028203ec00e8b4c801b0044003c06104ca127400281db0012222c44d8237000e004c17680150032003400e80bf1b32169400d81ff114604e4407401b99423234623867101790036030800503b60024445889b19b6176c05a88a3001a0d0200cc06104ca001c1768015113608dc00281db001201bc3f984af034e0e9401b8bd701ae048c070401580c2226c11b800503b60024037824d017207ec01a86651b9601c466e81a70031001e132800900de001400384af09620054126836503f60374011401580c2226c11b8009000a01bc3f98015017e36642d2802d01c20bf43388c8b042e09b200ac009000a33f4019867100060382006c009000a0f346cc8295006500260048878801701bc05340098012018444d800d00160d4400a82fb0286051c31a884c802b00341be886c801b0e4c135400b80fe2032004c00900162092004c01f001a20e41e583d50012086c33d8061000a04bc060400d8fe60c0c1a7801f0f2a002444b4005804201840028393056e005400d800d1a1a0024008830505fe1b1c0ce828a80130184004400d801a007e0fb87f2803700141c980c9012e00141c9834d008603241328015001a267c0148025013a0c0c33d821b06362b046458c6905da09ec63e4015801a1fcc41281c70009002e0e387f2800b00bc43c802100160c1415b808b0042002c1828395069a005400d8897050600841c3806f056e20e400f864f1b961c641b0829104fa078c15e8005199e080c27f82e901ca16ba00fc66f0a62007c451812d105a0724086812101b2205200fc061113617741ae869d0f8a344c5ae811e8017018400a88970a62226c141883900161124176892f06ce047c2df85dd1139002e00a88970cde0c34021801b003e0724005803105de0824013403180420adc17f8011008601bc00e803080170e1c31382e900160bba00fc061002200e401d801f0332069c74085ad03c1007e1cd801b00de016c00f827d043900ee0108193075212041d1809a80730c34008801b070e01bc0c2836d003e00c602d80250199007e030830d035e369413e89a5020d005600d806111360d2c021823704ca00c419382ed002a00dc030806f061a09f44d2860b063e007c038403780c20d2c1868145061a09941a5803306c20a444dd8717036612b4103817a806701bc0658036802b00841768265069605340aa84b1094e27ec0cb8015064e01bc1418039019600cc01b403980c20c341c38361052207c46e381b303c635fc1e9403780de372c3328119172500ce030832700de369405982e704fa372c08c89a5173900c60308265069601bc0ec8007029a055425889fb0232032c5cb80bf0b4a00b2017c03110f221b40ac83a500de00bc13e82ce805f04840378265113a00bc3f94031820621e4030802100de003c1a5860b134a09940198037072a00c43f9403785da10940038cb3186238b469880568067003c1a58043056e00cc176800714ea12aa019c00f04ca00841ca806f003600c6054889d10da00be0848894801f086c007402d861a057a00ec01d04e500ae04083b6805300840c8838f195a07241c08149015a0342012c0210902124c049402385a6028c01a811a8043009400d833d004200941b2802900460d7c497402986de225a011c02506de0cf4011402586de009401b81de804b1fcc43c833d04e9008e337800e803f081c38b4011801a1342007c00f003608f444b400f80de056c33d828904fa182c4d28bea801716b415440098696008a003c009000e02143f94007801208440b18025001e001c004800b002200bc379816d01550046005816d0389003e00480850fe600240428007001605940b68011042e016c02f8ea9001d00465b88c6b18fe3a9c12f805f02c1003e5bd8b8f04d22e5a003c00900fa002410880090066021c02e8309001e002c0148007093a09940288d21003e00441528c591366320a008c0090016098c1568c7f13663152003c029001200cc043805d1b920c24008800f0016001c72088970fe6157c093802b1706098c152402b82d231cc6448075188900a65ff800f056e0f4402a4025842a002200fcc73199a1a2466b4011841a0022007c00907f6003c019800b001a39041ad80bb05b6072c00880d30fe60eb444b80390082049414180da80230024006835b0396010c1ad800d018e0332004c00b001a007c007835b05ca00242aa801101762ebc0db81a911ca)) (q (ReplayFast.packedGroup 2 0xe030800900160c9c000800500de1fcc445889b0112001c2ed8139001e203c328869b0f961b6c27d80e10006032c076800c801f0184002888b1136001c2ed800900160c9c044800100de1fcc086824d03f603a46e5869b0f961b6c1a588970ed6018a003c00900160c9c000806f0fe6228c003810d105a) (ReplayFast.packedGroup 0 0x1834d0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25303 : (runProg 6 (evenMask 217) (s25303,get4 s25303 0) p25303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s25303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4754 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u81 81),Z6408,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1860,Z7499,Z1860,Z1860⟩,(R u63 Z2802 63)⟩,⟨⟨(R u84 Z177 84),(R (R Z4857 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1236 88),(R Z6708 u64 64),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2164 108),Z7721,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3051 u127 127)⟩,⟨⟨Z492,Z5217,Z492,Z492⟩,⟨(R u60 Z1429 60),(R Z6882 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,Z7846,Z2329,Z2329⟩,Z3417⟩,⟨⟨(R u108 Z601 108),Z5809,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1567 29),Z7260,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2554 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4774 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z6528,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z7535,Z1946,Z1946⟩,(R u88 Z2870 88)⟩,⟨⟨(R Z269 u8 8),(R (R Z4885 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1310,Z6771,Z1310,Z1310⟩,⟨(R Z2210 u44 44),Z7746,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z512,(R (R Z5290 u39 39) u103 103),Z512,Z512⟩,⟨(R u29 Z1470 29),(R Z7026 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2362 109),Z3505⟩,⟨⟨Z688,Z6012,Z688,Z688⟩,⟨(R Z1735 u33 33),(R Z7291 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2603 113),Z3800⟩⟩,⟨⟨⟨Z87,(R (R Z4811 u8 8) u72 72),Z87,Z87⟩,⟨(R u88 Z1125 88),Z6588,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1973,(R Z7566 u64 64),Z1973,Z1973⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z321 u8 8),Z4980,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1357,Z6837,Z1357,Z1357⟩,⟨(R u108 Z2275 108),Z7773,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3306⟩,⟨⟨Z545,Z5549,Z545,Z545⟩,⟨(R u93 Z1494 93),Z7120,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u108 Z2466 108),Z3591⟩,⟨⟨(R u16 Z778 16),Z6128,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7351,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2675 u124 124),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4833 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R Z6672 u64 64),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z7632 u64 64),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5029 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R Z6855 u64 64),Z1396,Z1396⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7807 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3339⟩,⟨⟨Z564,Z5653,Z564,Z564⟩,⟨(R u93 Z1527 93),Z7206,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3651⟩,⟨⟨(R u84 Z920 84),Z6252,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1842 u44 44),Z7383,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2754,(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4758 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z6430,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1867,Z7514,Z1867,Z1867⟩,(R Z2836 u103 103)⟩,⟨⟨Z194,(R (R Z4866 u8 8) u72 72),Z194,Z194⟩,⟨(R u88 (R u84 Z1245 84) 88),Z6726,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2172,(R Z7731 u64 64),Z2172,Z2172⟩,(R u60 Z3067 60)⟩,⟨⟨Z499,Z5233,Z499,Z499⟩,⟨(R u84 Z1441 84),Z6948,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2333 45),Z3471⟩,⟨⟨(R Z612 u80 80),Z5864,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),Z7268,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2558 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4779 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u81 81),Z6546,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1954,Z7540,Z1954,Z1954⟩,(R u88 Z2875 88)⟩,⟨⟨Z283,(R (R Z4899 u8 8) u72 72),Z283,Z283⟩,⟨Z1324,Z6798,Z1324,Z1324⟩,⟨(R u108 Z2220 108),Z7757,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3205⟩,⟨⟨Z524,Z5308,Z524,Z524⟩,⟨(R u29 Z1477 29),Z7039,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2382,Z3531⟩,⟨⟨(R Z719 u80 80),(R Z6026 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1756,Z7310,Z1756,Z1756⟩,(R u113 Z2613 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4816 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1133 88),Z6608,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2030,(R Z7596 u64 64),Z2030,Z2030⟩,(R u113 Z2933 113)⟩,⟨⟨Z343,Z4992,Z343,Z343⟩,⟨Z1362,Z6842,Z1362,Z1362⟩,⟨(R u108 Z2283 108),Z7784,(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z550,Z5570,Z550,Z550⟩,⟨(R u93 Z1498 93),Z7148,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u108 Z2473 108),Z3615⟩,⟨⟨(R u16 Z784 16),Z6170,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7356,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2708 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4839 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1177 88),Z6681,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2083,Z7695,Z2083,Z2083⟩,(R Z2998 u124 124)⟩,⟨⟨Z459,(R (R Z5065 u39 39) u103 103),Z459,Z459⟩,⟨Z1407,Z6860,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z7813,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3353⟩,⟨⟨Z568,(R (R Z5683 u39 39) u103 103),Z568,Z568⟩,⟨(R u93 Z1531 93),Z7240,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2525 49),Z3672⟩,⟨⟨Z936,Z6274,Z936,Z936⟩,⟨Z1848,(R Z7391 u64 64),Z1848,Z1848⟩,Z2775,(R (R Z4738 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4763 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6496,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7521 u64 64),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2840⟩,⟨⟨(R u65 Z227 65),(R (R Z4872 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z6755,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2176 108),Z7736,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z503,(R (R Z5260 u39 39) u103 103),Z503,Z503⟩,⟨(R u84 Z1447 84),Z6955,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2337 45),Z3491⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5968,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),Z7278,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2578 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4800 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6560,Z1114,Z1114⟩,⟨Z1961,Z7544,Z1961,Z1961⟩,(R u88 Z2881 88)⟩,⟨⟨(R Z294 u72 72),Z4925,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1342,Z6810,Z1342,Z1342⟩,⟨(R u108 Z2225 108),(R Z7762 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3209⟩,⟨⟨Z534,(R (R Z5483 u39 39) u103 103),Z534,Z534⟩,⟨(R u93 Z1486 93),Z7082,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3540⟩,⟨⟨Z724,Z6060,Z724,Z724⟩,⟨(R Z1762 u97 97),Z7316,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2617 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4821 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1137 88),(R Z6626 u64 64),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2047,Z7609,Z2047,Z2047⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5004 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1370,Z6846,Z1370,Z1370⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z7790 u64 64),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3318⟩,⟨⟨Z556,Z5594,Z556,Z556⟩,⟨(R u29 Z1503 29),Z7165,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2491 49),Z3633⟩,⟨⟨(R u16 Z793 16),Z6210,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1822,Z7364,Z1822,Z1822⟩,(R u113 Z2720 113),Z3879⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4844 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u88 Z1184 88),Z6692,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2122 109),Z7703,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z472,(R (R Z5119 u39 39) u103 103),Z472,Z472⟩,⟨Z1411,Z6871,Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z7817 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372⟩,⟨⟨(R u16 Z576 16),(R (R Z5727 u39 39) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1535 93),(R Z7247 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2530 49),Z3689⟩,⟨⟨(R Z962 u17 17),(R Z6292 u64 64),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u108 Z1852 108),(R Z7397 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2781,(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4770 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1039 84),Z6514,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1936,(R Z7530 u64 64),Z1936,Z1936⟩,Z2852⟩,⟨⟨Z244,(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),Z244,Z244⟩,⟨(R u93 Z1293 93),(R Z6763 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z7742,Z2182,Z2182⟩,Z3158⟩,⟨⟨Z508,Z5266,Z508,Z508⟩,⟨(R u84 Z1456 84),Z7011,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2358 109),Z3498⟩,⟨⟨Z671,Z5996,Z671,Z671⟩,⟨(R u88 Z1650 88),Z7285,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2589 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1120,Z6572,Z1120,Z1120⟩,⟨Z1968,(R Z7556 u64 64),Z1968,Z1968⟩,(R u88 Z2885 88)⟩,⟨⟨Z298,Z4969,Z298,Z298⟩,⟨Z1353,Z6831,Z1353,Z1353⟩,⟨(R u108 Z2269 108),(R Z7768 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z541,Z5527,Z541,Z541⟩,⟨(R u93 Z1490 93),Z7087,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2412 109),Z3575⟩,⟨⟨(R Z772 u80 80),Z6082,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z7323,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R Z2651 u20 20),Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4827 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,Z6660,Z1160,Z1160⟩,⟨(R Z2056 u8 8),(R Z7622 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2979⟩,⟨⟨(R u1 Z408 1),Z5016,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z6851,Z1386,Z1386⟩,⟨(R u45 Z2301 45),(R Z7796 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3328⟩,⟨⟨Z560,Z5606,Z560,Z560⟩,⟨(R u29 Z1507 29),Z7183,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2508 113),Z3642⟩,⟨⟨Z883,Z6224,Z883,Z883⟩,⟨Z1830,Z7372,Z1830,Z1830⟩,Z2737,Z3883⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u88 Z1229 88),Z6702,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2156,Z7708,Z2156,Z2156⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z486,(R (R Z5168 u39 39) u103 103),Z486,Z486⟩,⟨(R u60 Z1417 60),Z6876,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),Z7840,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3384⟩,⟨⟨Z593,Z5736,Z593,Z593⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7252,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2550 113),Z3708⟩,⟨⟨(R u84 Z970 84),Z6382,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1856,Z7493,Z1856,Z1856⟩,Z2786,(R (R Z4747 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4755 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z6412,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u108 Z1861 108),(R Z7500 u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u84 Z183 84),(R (R Z4859 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z6709 u64 64),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u108 Z2165 108),(R Z7722 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u60 Z3054 60)⟩,⟨⟨Z496,Z5218,Z496,Z496⟩,⟨(R u60 Z1432 60),(R Z6883 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2330 45),(R Z7848 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422⟩,⟨⟨(R u108 Z606 108),(R (R Z5828 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7264 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2555 113),Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4775 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z6532 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z7536,Z1948,Z1948⟩,Z2871⟩,⟨⟨(R Z270 u8 8),(R (R Z4887 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,Z6774,Z1321,Z1321⟩,⟨(R Z2212 u44 44),(R Z7747 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3183 u61 61)⟩,⟨⟨Z518,Z5293,Z518,Z518⟩,⟨(R u29 Z1471 29),Z7029,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2363 109),Z3506⟩,⟨⟨Z696,Z6016,Z696,Z696⟩,⟨(R Z1736 u33 33),(R Z7292 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2604 113),Z3801⟩⟩,⟨⟨⟨Z88,(R (R Z4813 u8 8) u72 72),Z88,Z88⟩,⟨Z1128,Z6592,Z1128,Z1128⟩,⟨Z1974,Z7580,Z1974,Z1974⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4981,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1358,(R Z6838 u64 64),Z1358,Z1358⟩,⟨(R u108 Z2277 108),Z7774,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3310⟩,⟨⟨Z546,(R (R Z5561 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1495 93),(R Z7136 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u108 Z2467 108),Z3594⟩,⟨⟨(R u16 Z780 16),Z6148,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7352 u64 64),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2681,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4834 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),Z6674,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7688,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5030 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z6857,Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z7809,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3341⟩,⟨⟨Z565,(R (R Z5655 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1528 93),Z7207,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2522,Z3652⟩,⟨⟨(R u84 Z923 84),Z6256,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1845,Z7386,Z1845,Z1845⟩,Z2757,(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4759 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z6440,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R (R Z1894 u33 33) u39 39),Z7516,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z6730 u64 64),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u108 Z2173 108),(R Z7732 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z500,Z5235,Z500,Z500⟩,⟨Z1442,Z6949,Z1442,Z1442⟩,(R u45 Z2334 45),Z3472⟩,⟨⟨Z618,Z5962,Z618,Z618⟩,⟨(R u93 Z1582 93),Z7269,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2575,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4780 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z6548,Z1095,Z1095⟩,⟨Z1956,Z7541,Z1956,Z1956⟩,(R u88 Z2876 88)⟩,⟨⟨Z290,Z4911,Z290,Z290⟩,⟨Z1327,Z6801,Z1327,Z1327⟩,⟨(R u108 Z2222 108),(R Z7758 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3206⟩,⟨⟨Z528,(R (R Z5456 u39 39) u103 103),Z528,Z528⟩,⟨(R (R u29 Z1483 29) u61 61),Z7054,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2383 45),Z3533⟩,⟨⟨(R Z720 u80 80),(R Z6028 u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1759 u97 97),Z7311,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2614 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4817 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1134 88),Z6610,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2041,Z7597,Z2041,Z2041⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z347 u72 72),(R (R Z4994 u39 39) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1365,Z6843,Z1365,Z1365⟩,⟨(R u108 Z2286 108),Z7785,(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R Z3314 u127 127)⟩,⟨⟨Z551,Z5577,Z551,Z551⟩,⟨(R u93 Z1499 93),Z7149,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u108 Z2478 108),Z3619⟩,⟨⟨(R u16 Z787 16),Z6184,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1818,Z7357,Z1818,Z1818⟩,(R u113 Z2713 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4840 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),Z6682,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 Z2084 45),(R Z7696 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999⟩,⟨⟨Z465,Z5069,Z465,Z465⟩,⟨Z1408,Z6861,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z7814 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3355⟩,⟨⟨(R u16 Z570 16),Z5718,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1532 93),Z7242,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2526 49),Z3674⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6284,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u108 Z1849 108),Z7393,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2777,(R (R Z4739 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4764 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z6500,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1924,Z7522,Z1924,Z1924⟩,Z2841⟩,⟨⟨(R u65 Z232 65),(R (R Z4874 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z6756,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2177 108),Z7738,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z504,Z5261,Z504,Z504⟩,⟨(R u84 Z1450 84),Z6957,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2339 45),Z3493⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5980,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z7280,Z1606,Z1606⟩,(R u49 Z2579 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4801 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),Z6562,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1962,(R Z7545 u64 64),Z1962,Z1962⟩,(R u88 Z2882 88)⟩,⟨⟨(R Z295 u72 72),(R (R Z4929 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1345,Z6813,Z1345,Z1345⟩,⟨Z2231,(R Z7765 u64 64),Z2231,Z2231⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z536,Z5499,Z536,Z536⟩,⟨(R u93 Z1487 93),Z7084,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2395 45),Z3564⟩,⟨⟨(R u16 Z729 16),Z6062,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1763 u97 97),Z7317,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2626,Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4822 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,(R Z6628 u64 64),Z1139,Z1139⟩,⟨(R (R Z2052 u8 8) u39 39),Z7610,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5005,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1374,(R Z6847 u64 64),Z1374,Z1374⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z7793 u64 64),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3319⟩,⟨⟨Z557,Z5596,Z557,Z557⟩,⟨(R u29 Z1504 29),(R Z7166 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3635⟩,⟨⟨(R u16 Z796 16),Z6212,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1824,Z7365,Z1824,Z1824⟩,(R u113 Z2726 113),Z3880⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4845 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1193,Z6696,Z1193,Z1193⟩,⟨(R Z2133 u97 97),(R Z7704 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z3009 60)⟩,⟨⟨Z475,(R (R Z5130 u39 39) u103 103),Z475,Z475⟩,⟨Z1412,Z6872,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z7835,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨(R u16 Z577 16),(R (R Z5730 u39 39) u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1536 93),Z7248,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2531 49),Z3690⟩,⟨⟨(R u84 Z967 84),Z6360,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u108 Z1853 108),Z7490,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2782,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4771 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z6516,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z7531,Z1937,Z1937⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z247,(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),Z247,Z247⟩,⟨(R Z1304 u81 81),Z6766,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2187,Z7743,Z2187,Z2187⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z509,Z5281,Z509,Z509⟩,⟨(R Z1462 u124 124),Z7012,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2359 109),Z3500⟩,⟨⟨(R u16 Z682 16),Z6000,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1655 u80 80),(R Z7286 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2590 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4806 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),Z6580,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,Z7559,Z1969,Z1969⟩,(R u88 Z2886 88)⟩,⟨⟨(R Z299 u72 72),(R (R Z4971 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,Z6833,Z1354,Z1354⟩,⟨(R u108 Z2270 108),Z7770,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z542,(R (R Z5534 u39 39) u103 103),Z542,Z542⟩,⟨(R u93 Z1491 93),Z7089,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2421 109),Z3579⟩,⟨⟨(R Z773 u80 80),Z6092,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7331 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u84 Z2667 84),Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4829 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,Z6664,Z1165,Z1165⟩,⟨Z2067,Z7625,Z2067,Z2067⟩,Z2989⟩,⟨⟨(R u1 Z420 1),Z5017,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1389,Z6852,Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z7803,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3333⟩,⟨⟨Z561,(R (R Z5627 u39 39) u103 103),Z561,Z561⟩,⟨(R u29 Z1508 29),(R Z7187 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2511 113),Z3644⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6228,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1831,Z7373,Z1831,Z1831⟩,Z2748,Z3884⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4852 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u88 Z1231 88),Z6704,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2157 u44 44),Z7709,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z488,Z5211,Z488,Z488⟩,⟨(R u60 Z1420 60),(R Z6877 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),(R Z7841 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨Z594,Z5745,Z594,Z594⟩,⟨(R u29 Z1564 29),(R Z7256 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2551 113),Z3710⟩,⟨⟨(R u84 Z971 84),Z6392,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1857,Z7495,Z1857,Z1857⟩,Z2787,(R (R Z4749 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4756 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z6416,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u108 Z1862 108),Z7512,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z6710 u64 64),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u108 Z2166 108),Z7725,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u60 Z3056 60)⟩,⟨⟨Z497,Z5220,Z497,Z497⟩,⟨(R Z1434 u20 20),(R Z6931 u64 64),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2331 45),(R Z7851 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3427⟩,⟨⟨(R u108 Z607 108),(R (R Z5830 u39 39) u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7266,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2556 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z6536,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,Z7537,Z1951,Z1951⟩,Z2872⟩,⟨⟨Z281,(R (R Z4894 u8 8) u72 72),Z281,Z281⟩,⟨Z1322,Z6775,Z1322,Z1322⟩,⟨(R u108 Z2217 108),Z7754,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3195⟩,⟨⟨Z519,Z5296,Z519,Z519⟩,⟨(R u29 Z1473 29),(R Z7030 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2364 109),Z3527⟩,⟨⟨Z714,Z6020,Z714,Z714⟩,⟨Z1749,Z7307,Z1749,Z1749⟩,(R u113 Z2605 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4814 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,Z6596,Z1131,Z1131⟩,⟨Z1975,(R Z7587 u64 64),Z1975,Z1975⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4983 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,Z6839,Z1359,Z1359⟩,⟨(R u108 Z2279 108),(R Z7775 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z547,(R (R Z5564 u39 39) u103 103),Z547,Z547⟩,⟨(R u93 Z1496 93),(R Z7144 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2469,Z3596⟩,⟨⟨(R u16 Z781 16),Z6150,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7353,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2682 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4836 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),Z6678,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2081 u72 72) u103 103),Z7689,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5032 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z6858,Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z7810,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨(R u16 Z566 16),Z5656,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1529 93),Z7209,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2523 49),Z3653⟩,⟨⟨(R u84 Z924 84),Z6260,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u108 Z1846 108),(R Z7387 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2768,(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6444,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u109 Z1905 109),Z7517,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4869 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z6747 u64 64),Z1254,Z1254⟩,⟨(R u108 Z2174 108),Z7733,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z501,(R (R Z5239 u39 39) u103 103),Z501,Z501⟩,⟨(R u84 Z1444 84),Z6950,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2335 45),Z3488⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5964,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z7270,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4782 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,Z6550,Z1101,Z1101⟩,⟨Z1957,Z7542,Z1957,Z1957⟩,Z2877⟩,⟨⟨Z291,Z4912,Z291,Z291⟩,⟨Z1330,(R Z6805 u64 64),Z1330,Z1330⟩,⟨(R u108 Z2223 108),Z7760,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3207⟩,⟨⟨Z531,Z5459,Z531,Z531⟩,⟨(R u93 Z1484 93),Z7060,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3534⟩,⟨⟨(R Z721 u80 80),Z6036,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1760 u97 97),Z7312,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2615 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1135 88),Z6620,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2042,(R Z7604 u64 64),Z2042,Z2042⟩,Z2942⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5002,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1368,Z6844,Z1368,Z1368⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z7786 u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z554,Z5582,Z554,Z554⟩,⟨(R u29 Z1501 29),Z7158,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2485 u80 80),Z3620⟩,⟨⟨(R u16 Z789 16),Z6192,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1819,(R Z7361 u64 64),Z1819,Z1819⟩,(R u113 Z2714 113),Z3877⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z139,Z139⟩,⟨(R u88 Z1181 88),Z6684,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2110 109),Z7697,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3003 60)⟩,⟨⟨Z469,(R (R Z5094 u39 39) u103 103),Z469,Z469⟩,⟨Z1409,(R Z6862 u64 64),Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z7815,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3357⟩,⟨⟨(R u16 Z571 16),(R (R Z5725 u39 39) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1533 93),Z7243,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2527 49),Z3675⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6288,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1850,(R Z7394 u64 64),Z1850,Z1850⟩,Z2778,(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4766 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z6504,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1925,Z7523,Z1925,Z1925⟩,Z2843⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z6758,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2178 108),Z7739,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z506,Z5263,Z506,Z506⟩,⟨Z1451,Z6999,Z1451,Z1451⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5988,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7281,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2587 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4802 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),Z6564,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1963,Z7552,Z1963,Z1963⟩,Z2883⟩,⟨⟨(R Z296 u72 72),Z4935,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1347,(R Z6817 u64 64),Z1347,Z1347⟩,⟨Z2235,Z7766,Z2235,Z2235⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z537,Z5501,Z537,Z537⟩,⟨(R u93 Z1488 93),Z7085,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3570⟩,⟨⟨Z767,Z6078,Z767,Z767⟩,⟨Z1765,Z7318,Z1765,Z1765⟩,Z2628,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4824 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,Z6654,Z1146,Z1146⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z7611 u64 64),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z352 u103 103),Z5006,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,Z6848,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z7794,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3320⟩,⟨⟨Z558,(R (R Z5600 u39 39) u103 103),Z558,Z558⟩,⟨(R u29 Z1505 29),Z7174,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2506 113),Z3639⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6214,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1825,(R Z7369 u64 64),Z1825,Z1825⟩,Z2731,Z3881⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4847 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1200,(R Z6698 u64 64),Z1200,Z1200⟩,⟨Z2136,Z7706,Z2136,Z2136⟩,(R u63 Z3018 63)⟩,⟨⟨Z478,(R (R Z5140 u39 39) u103 103),Z478,Z478⟩,⟨Z1413,(R Z6873 u64 64),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z7836 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨Z579,Z5733,Z579,Z579⟩,⟨(R u29 Z1554 29),Z7249,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3691⟩,⟨⟨(R u84 Z968 84),Z6370,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1854,Z7491,Z1854,Z1854⟩,Z2783,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4772 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z6520,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1940,Z7533,Z1940,Z1940⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z267,(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),Z267,Z267⟩,⟨Z1307,Z6769,Z1307,Z1307⟩,⟨Z2189,Z7744,Z2189,Z2189⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z510,Z5283,Z510,Z510⟩,⟨(R u29 Z1468 29),(R Z7015 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2360 109),Z3501⟩,⟨⟨(R u16 Z685 16),Z6008,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1712,Z7287,Z1712,Z1712⟩,(R u49 Z2591 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4808 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1122 88),Z6582,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1971,Z7562,Z1971,Z1971⟩,Z2893⟩,⟨⟨Z300,Z4973,Z300,Z300⟩,⟨Z1355,Z6834,Z1355,Z1355⟩,⟨(R u108 Z2272 108),Z7771,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3304⟩,⟨⟨Z543,Z5537,Z543,Z543⟩,⟨(R u93 Z1492 93),Z7092,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2435,Z3585⟩,⟨⟨(R Z774 u80 80),Z6096,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1789 u33 33),Z7345,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u84 Z2670 84),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z6668,Z1167,Z1167⟩,⟨Z2070,(R Z7629 u64 64),Z2070,Z2070⟩,Z2990⟩,⟨⟨(R u65 Z434 65),(R (R Z5021 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z6853,Z1390,Z1390⟩,⟨(R u45 Z2303 45),Z7805,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3335⟩,⟨⟨Z562,(R (R Z5628 u39 39) u103 103),Z562,Z562⟩,⟨(R u29 Z1509 29),Z7204,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2512 113),Z3645⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6232 u64 64),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1834,Z7375,Z1834,Z1834⟩,Z2749,Z3885⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4854 u8 8) u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z6705 u64 64),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R Z2158 u44 44),Z7710,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3049 u124 124)⟩,⟨⟨Z489,Z5213,Z489,Z489⟩,⟨(R u60 Z1423 60),Z6879,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),(R Z7842 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3386⟩,⟨⟨(R u108 Z595 108),Z5748,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1565 29),Z7257,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2552 113),Z3715⟩,⟨⟨(R u84 Z972 84),Z6396,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u108 Z1858 108),Z7497,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2791,(R (R Z4751 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4757 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z6428,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u108 Z1864 108),Z7513,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2835 u127 127)⟩,⟨⟨(R Z189 u72 72),(R (R Z4864 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1242 88),(R Z6712 u64 64),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2171,Z7728,Z2171,Z2171⟩,(R u60 Z3061 60)⟩,⟨⟨Z498,Z5230,Z498,Z498⟩,⟨Z1440,Z6946,Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R Z7852 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨(R u108 Z611 108),Z5848,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1580 93),Z7267,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2557 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4777 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z6540,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,(R Z7538 u64 64),Z1953,Z1953⟩,(R u88 Z2873 88)⟩,⟨⟨Z282,(R (R Z4896 u8 8) u72 72),Z282,Z282⟩,⟨Z1323,(R Z6778 u64 64),Z1323,Z1323⟩,⟨(R u108 Z2219 108),Z7756,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3196⟩,⟨⟨Z522,Z5303,Z522,Z522⟩,⟨(R u29 Z1474 29),(R Z7036 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2365 109),Z3528⟩,⟨⟨(R Z718 u80 80),Z6024,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1750,Z7309,Z1750,Z1750⟩,(R u113 Z2612 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4815 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1132 88),(R Z6600 u64 64),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1976,Z7589,Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨Z340,Z4991,Z340,Z340⟩,⟨Z1360,Z6840,Z1360,Z1360⟩,⟨(R u108 Z2281 108),Z7782,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z548,Z5567,Z548,Z548⟩,⟨(R u93 Z1497 93),Z7147,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u108 Z2472 108),Z3613⟩,⟨⟨(R u16 Z783 16),(R Z6168 u64 64),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1815 u97 97),Z7354,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2705 u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4838 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1175 88),Z6680,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2082 u72 72),Z7691,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R Z2996 u124 124)⟩,⟨⟨Z455,(R (R Z5034 u39 39) u103 103),Z455,Z455⟩,⟨Z1406,Z6859,Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z7811 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨Z567,Z5666,Z567,Z567⟩,⟨(R u93 Z1530 93),Z7221,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2524 49),Z3665⟩,⟨⟨(R Z934 u81 81),Z6272,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,Z7390,Z1847,Z1847⟩,Z2774,(R (R Z4737 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4761 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z6448 u64 64),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u109 Z1906 109),Z7520,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z4871 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z6754,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2175 108),Z7735,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z502,Z5247,Z502,Z502⟩,⟨Z1445,Z6953,Z1445,Z1445⟩,(R u45 Z2336 45),Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5966,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z7271 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2577 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4799 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,Z6552,Z1112,Z1112⟩,⟨Z1960,Z7543,Z1960,Z1960⟩,(R u88 Z2879 88)⟩,⟨⟨Z293,(R (R Z4913 u39 39) u103 103),Z293,Z293⟩,⟨Z1336,Z6809,Z1336,Z1336⟩,⟨(R u108 Z2224 108),Z7761,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3208⟩,⟨⟨Z533,Z5476,Z533,Z533⟩,⟨(R u93 Z1485 93),(R Z7067 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2386 45),Z3538⟩,⟨⟨Z722,Z6046,Z722,Z722⟩,⟨(R Z1761 u97 97),Z7314,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2616 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4819 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1136 88),Z6624,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2044,Z7607,Z2044,Z2044⟩,Z2946⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5003,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,Z6845,Z1369,Z1369⟩,⟨(R (R u108 Z2291 108) u124 124),Z7789,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3317⟩,⟨⟨Z555,Z5587,Z555,Z555⟩,⟨(R u29 Z1502 29),(R Z7162 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2490 49),Z3632⟩,⟨⟨(R u16 Z790 16),Z6200,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1821,Z7362,Z1821,Z1821⟩,(R u113 Z2719 113),Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z4842 u8 8) u72 72),Z141,Z141⟩,⟨(R u88 Z1182 88),(R Z6688 u64 64),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z2116 109),Z7699,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z471,Z5115,Z471,Z471⟩,⟨Z1410,Z6869,Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R Z7816 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3359⟩,⟨⟨Z573,(R (R Z5726 u39 39) u103 103),Z573,Z573⟩,⟨(R u93 Z1534 93),Z7245,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2529 49),Z3677⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6290 u64 64),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1851,(R Z7396 u64 64),Z1851,Z1851⟩,Z2780,(R (R Z4741 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4769 u8 8) u72 72),Z35,Z35⟩,⟨(R u84 Z1035 84),Z6512,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1930,Z7529,Z1930,Z1930⟩,Z2846⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),Z6759,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R Z7740 u64 64),Z2180,Z2180⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z507,Z5264,Z507,Z507⟩,⟨(R u84 Z1453 84),Z7004,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2357 109),Z3496⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5992,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 Z1641 88),(R Z7282 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2588 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4804 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R Z6568 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,Z7554,Z1967,Z1967⟩,(R u88 Z2884 88)⟩,⟨⟨(R Z297 u72 72),Z4955,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1349,Z6829,Z1349,Z1349⟩,⟨Z2241,(R Z7767 u64 64),Z2241,Z2241⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z539,Z5521,Z539,Z539⟩,⟨(R u93 Z1489 93),Z7086,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2409 109),Z3572⟩,⟨⟨(R Z771 u80 80),Z6080,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1774,(R Z7319 u64 64),Z1774,Z1774⟩,(R u60 Z2645 60),Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4826 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z6656,Z1148,Z1148⟩,⟨(R (R Z2055 u8 8) u39 39),Z7618,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2965⟩,⟨⟨Z406,Z5010,Z406,Z406⟩,⟨Z1383,Z6850,Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R Z7795 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3323⟩,⟨⟨Z559,Z5601,Z559,Z559⟩,⟨(R u29 Z1506 29),Z7182,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2507 113),Z3641⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6218,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1828,Z7371,Z1828,Z1828⟩,Z2734,Z3882⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4850 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z6700 u64 64),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2145,Z7707,Z2145,Z2145⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z483,Z5163,Z483,Z483⟩,⟨Z1416,Z6875,Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R Z7839 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3382⟩,⟨⟨(R u16 Z582 16),Z5734,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1555 29),Z7251,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3707⟩,⟨⟨(R u84 Z969 84),Z6380,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u108 Z1855 108),Z7492,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2784,(R (R Z4746 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4773 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z6524,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,Z7534,Z1943,Z1943⟩,Z2868⟩,⟨⟨(R Z268 u8 8),(R (R Z4884 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1309,Z6770,Z1309,Z1309⟩,⟨Z2209,Z7745,Z2209,Z2209⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z511,(R (R Z5285 u39 39) u103 103),Z511,Z511⟩,⟨(R u29 Z1469 29),Z7022,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2361 109),Z3503⟩,⟨⟨(R u16 Z686 16),Z6010,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1723,(R Z7289 u64 64),Z1723,Z1723⟩,(R u113 Z2602 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4809 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1124 88),Z6584,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1972,Z7564,Z1972,Z1972⟩,(R u49 Z2895 49)⟩,⟨⟨Z314,Z4979,Z314,Z314⟩,⟨Z1356,Z6835,Z1356,Z1356⟩,⟨(R u108 Z2273 108),Z7772,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3305⟩,⟨⟨Z544,Z5546,Z544,Z544⟩,⟨(R u93 Z1493 93),Z7093,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨⟨Z776,(R Z6100 u64 64),Z776,Z776⟩,⟨(R (R Z1791 u33 33) u39 39),Z7349,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u84 Z2673 84),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4831 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R Z6670 u64 64),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2073,(R Z7631 u64 64),Z2073,Z2073⟩,Z2991⟩,⟨⟨(R u65 Z440 65),Z5022,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z6854,Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z7806,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3337⟩,⟨⟨Z563,(R (R Z5630 u39 39) u103 103),Z563,Z563⟩,⟨(R u29 Z1510 29),Z7205,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2515 113),Z3649⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6244,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1837,(R Z7376 u64 64),Z1837,Z1837⟩,Z2750,Z3886⟩⟩,⟨⟨⟨Z176,(R (R Z4855 u8 8) u72 72),Z176,Z176⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z6706 u64 64),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R Z2159 u44 44),(R Z7711 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z491,Z5215,Z491,Z491⟩,⟨(R u60 Z1426 60),(R Z6880 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),Z7844,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3413⟩,⟨⟨(R u108 Z600 108),Z5807,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7259,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨Z979,(R Z6400 u64 64),Z979,Z979⟩,⟨(R u108 Z1859 108),Z7498,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u63 Z2796 63),(R (R Z4753 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25303 ok25303)
