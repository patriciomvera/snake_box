import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s21507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923977362178134) (lf 57349) (lf 57349)) (node (lf 1908901) (lf 1135019264605519936) (lf 1908901) (lf 1908901)) (node (lf 12618104419557713788998) (lf 1071984268622495824) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3277077)) (node (node (lf 1646729) (lf 8265042148516679974936) (lf 1646729) (lf 1646729)) (node (lf 3825655861) (lf 1130533261190987832) (lf 3825655861) (lf 3825655861)) (lf 1843421) (lf 3211609)) (node (node (lf 99516071190661) (lf 86865713922078) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738222010401) (lf 8560181037701221892104) (lf 35738222010401) (lf 35738222010401)) (lf 16443547813) (lf 1008889885857439768)) (node (node (lf 253979) (lf 900818886352863278) (lf 253979) (lf 253979)) (node (lf 8560262138234951729288) (lf 130856379940896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 135805928259798) (lf 138549404860460))) (node (node (node (lf 872488965) (lf 8264843990133075312664) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 1130531058946473992) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777753) (lf 140753462198380) (lf 1777753) (lf 1777753)) (lf 3260709)) (node (node (lf 10537246859) (lf 8264852999531353325596) (lf 10537246859) (lf 10537246859)) (node (lf 499739) (lf 1130531063107223622) (lf 499739) (lf 499739)) (lf 1585320401323098192) (lf 3375473)) (node (node (lf 87421443301511) (lf 7896017198347805163550) (lf 87421443301511) (lf 87421443301511)) (node (lf 11953832472922519257092) (lf 1099009160089862152) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 860233) (lf 89620667170844)) (node (node (lf 8117414155484147122316) (lf 918844280247222318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8117504253868195217548) (lf 9002902921859335503928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1693418338862825560) (lf 963877534721294388))) (node (node (node (lf 1006706695) (lf 900803493190008856) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579237) (lf 1130504671606538262) (lf 31339638579237) (lf 31339638579237)) (lf 123709622509721) (lf 3391797)) (node (node (lf 10671480967) (lf 963856087935991836) (lf 10671480967) (lf 10671480967)) (node (lf 1466539) (lf 17181818907) (lf 1466539) (lf 1466539)) (lf 1153045214430691536) (lf 3441021)) (node (node (lf 31337759301653) (lf 98959536537644) (lf 31337759301653) (lf 31337759301653)) (node (lf 963880284776317062) (lf 9076626827968315326484) (lf 963880284776317062) (lf 963880284776317062)) (lf 138554371817676) (lf 878300893987373086)) (node (node (lf 53328528793625) (lf 918833285130879028) (lf 53328528793625) (lf 53328528793625)) (node (lf 794705) (lf 7969885260326791331908) (lf 794705) (lf 794705)) (lf 25636552766) (lf 109955995140131))) (node (node (node (lf 1122313) (lf 7527082313574408159256) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 15973179424) (lf 31339772698647) (lf 31339772698647)) (lf 1810587) (lf 3227973)) (node (node (lf 1220629) (lf 900805692213428252) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 972852292208558088) (lf 16980091061) (lf 16980091061)) (lf 8929278100447367282850) (lf 878288798956634136)) (node (node (lf 84628054252200188107210772) (lf 1008906378532012076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729796874309) (lf 972885277557686304) (lf 57729796874309) (lf 57729796874309)) (lf 2007157) (lf 1135014319085289502)) (node (node (lf 1351717) (lf 7527172402059630149686) (lf 1351717) (lf 1351717)) (node (lf 14832836757) (lf 1071971073811677254) (lf 14832836757) (lf 14832836757)) (lf 3416479) (lf 918844280247222339)))) (node (node (node (node (lf 1204357) (lf 1135030262339436640) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 8265060189303468556360) (lf 15637880969) (lf 15637880969)) (node (lf 12618104419007622332438) (lf 140753461968976) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391773)) (node (node (lf 5033271307) (lf 9298077831044803428376) (lf 5033271307) (lf 5033271307)) (node (lf 35737953542169) (lf 1130538758749208632) (lf 35737953542169) (lf 35737953542169)) (lf 1810637) (lf 3539291)) (node (node (lf 10537312389) (lf 1008893184392396830) (lf 10537312389) (lf 10537312389)) (node (lf 1441187619047702560) (lf 8560226073697495678984) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7047274535) (lf 1134996726496591896)) (node (node (lf 1269907) (lf 1135006070465789998) (lf 1269907) (lf 1269907)) (node (lf 13758980235) (lf 130857722282016) (lf 13758980235) (lf 13758980235)) (lf 135805122822326) (lf 123151745310766))) (node (node (node (lf 1409392645) (lf 6641539518842936737816) (lf 1409392645) (lf 1409392645)) (node (lf 1360121175480811558) (lf 140747891343368) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 5973401673) (lf 3260711)) (node (node (lf 13758472325) (lf 819740897712635932) (lf 13758472325) (lf 13758472325)) (node (lf 417835) (lf 140754334302278) (lf 417835) (lf 417835)) (lf 1585320401054597152) (lf 3506545)) (node (node (lf 118207768879239) (lf 918821190502973470) (lf 118207768879239) (lf 118207768879239)) (node (lf 112713432342661) (lf 1071971069919363084) (lf 112713432342661) (lf 112713432342661)) (lf 1941613) (lf 900827138327379996)) (node (node (lf 10551816850933027127310) (lf 1008918473160097838) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8707854109071898083468) (lf 8707836081472738623544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056435) (lf 1135014320561684532))) (node (node (node (lf 1543626759) (lf 1134990677302935576) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864357) (lf 1130537656955863062) (lf 64325255864357) (lf 64325255864357)) (lf 14564270233) (lf 3391803)) (node (node (lf 1171593) (lf 810733699129049116) (lf 1171593) (lf 1171593)) (node (lf 1548349) (lf 140754334695542) (lf 1548349) (lf 1548349)) (lf 1990885) (lf 3359103)) (node (node (lf 31337759301641) (lf 117653515911212) (lf 31337759301641) (lf 31337759301641)) (node (lf 1646665) (lf 130851950297110) (lf 1646665) (lf 1646665)) (lf 1958122) (lf 107212987432990)) (node (node (lf 53330676293661) (lf 8265042163909842763828) (lf 53330676293661) (lf 53330676293661)) (node (lf 6510223433) (lf 8560226106682844512324) (lf 6510223433) (lf 6510223433)) (lf 17249042656) (lf 112161125400640))) (node (node (node (lf 9740205143286557491204) (lf 819738699360550936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424633258023) (lf 1130504672680280102) (lf 65424633258023) (lf 65424633258023)) (lf 1826971) (lf 3293511)) (node (node (lf 10182836931263069331474) (lf 1134992876326354972) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4362592303) (lf 7305658325498614562824) (lf 4362592303) (lf 4362592303)) (lf 7315693637) (lf 878300893584719896)) (node (node (lf 119307280507029) (lf 123151745286188) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259970569) (lf 936857579513495584) (lf 57729259970569) (lf 57729259970569)) (lf 13724936101522781798452) (lf 100066497314860)) (node (node (lf 10773348927598900822020) (lf 7896125297933001785398) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16443285653) (lf 9076770970644182138950) (lf 16443285653) (lf 16443285653)) (lf 3547567) (lf 1008916274136809539)))) (node (node (node (node (lf 1335431) (lf 702645107706527768) (lf 1335431) (lf 1335431)) (node (lf 7181017131) (lf 9298167937122211463254) (lf 7181017131) (lf 7181017131)) (node (lf 135804116164759) (lf 1153051261475323992) (lf 135804116164759) (lf 135804116164759)) (lf 3359007)) (node (node (lf 13624270987) (lf 711654505984540700) (lf 13624270987) (lf 13624270987)) (node (lf 12416639157) (lf 972885277557686299) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3473761)) (node (node (lf 47830836387863) (lf 86865713938462) (lf 47830836387863) (lf 47830836387863)) (node (lf 565315) (lf 8707836055084459556872) (lf 565315) (lf 565315)) (lf 15638257863) (lf 711654507528044572)) (node (node (lf 85835946946058649289785356) (lf 963870381587218478) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 59928820162573) (lf 17181818912) (lf 59928820162573) (lf 59928820162573)) (lf 7986913337) (lf 98966985769012))) (node (node (node (lf 9463472261) (lf 7526983234382605828120) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 1130504671472320532) (lf 1466419) (lf 1466419)) (lf 53332287234073) (lf 3440941)) (node (node (lf 1171471) (lf 963856087935975452) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 1130537662458789992) (lf 1548467) (lf 1548467)) (lf 123709890961617) (lf 3408249)) (node (node (lf 100615985488007) (lf 7527172388865490616350) (lf 100615985488007) (lf 100615985488007)) (node (lf 1630279) (lf 140753461411852) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 963877533110681628)) (node (node (lf 999886538786652302) (lf 1135030259721961518) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 183623811121166) (lf 1071986466035171384) (lf 183623811121166) (lf 183623811121166)) (lf 1711436585662906428) (lf 900819985864613942))) (node (node (node (lf 4765048839) (lf 900803493190025240) (lf 4765048839) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 108862053597216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 761931) (lf 3408193)) (node (node (lf 1712265) (lf 8264952078723155656732) (lf 1712265) (lf 1712265)) (node (lf 8389140541) (lf 7969660047360073564168) (lf 8389140541) (lf 8389140541)) (lf 1990887) (lf 3473791)) (node (node (lf 48930482233365) (lf 900818886352863276) (lf 48930482233365) (lf 48930482233365)) (node (lf 40136939708425) (lf 1108016360284143638) (lf 40136939708425) (lf 40136939708425)) (lf 202317388120144) (lf 963859941058854942)) (node (node (lf 303139) (lf 8265105214304626065460) (lf 303139) (lf 303139)) (node (lf 15101206729) (lf 1071975471724036164) (lf 15101206729) (lf 15101206729)) (lf 2105568) (lf 117658683621440))) (node (node (node (lf 1122439) (lf 8264961083723387158552) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925158) (lf 1130531060959739942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956932425629850) (lf 3490125)) (node (node (lf 99516071190675) (lf 8265060165114212745244) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228309023) (lf 7674728314962298044424) (lf 4228309023) (lf 4228309023)) (lf 15906709733) (lf 83567380529176)) (node (node (lf 119307280490633) (lf 963882476215304236) (lf 119307280490633) (lf 119307280490633)) (node (lf 57730333745161) (lf 140750776483872) (lf 57730333745161) (lf 57730333745161)) (lf 16980549813) (lf 109964249595948)) (node (node (lf 1368103) (lf 9298122883533751631926) (lf 1368103) (lf 1368103)) (node (lf 1098997070428668052) (lf 9076843028238220197958) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3227913) (lf 963882476215304259)))) (node (node (node (node (lf 1597579) (lf 702645109048705048) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 1130504670667014152) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798002144061571222) (lf 1153056759033544792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244321)) (node (node (lf 42333143932939) (lf 711654507326717980) (lf 42333143932939) (lf 42333143932939)) (node (lf 101717040857240) (lf 1130538759554515012) (lf 101717040857240) (lf 101717040857240)) (lf 14967038111) (lf 3162467)) (node (node (lf 84023517546404981246148614) (lf 6715425577628246376478) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1614019) (lf 1071984263790657544) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 89620667023388)) (node (node (lf 846763051944411276) (lf 112155286831150) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 100344827939107644646129676) (lf 1071984265669705764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7852597337) (lf 900827139937992756))) (node (node (node (lf 13221601413) (lf 83565971079192) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 1130538756333289492) (lf 12282405043) (lf 12282405043)) (lf 15101272279) (lf 3408175)) (node (node (lf 2080497671) (lf 819740897712652316) (lf 2080497671) (lf 2080497671)) (node (lf 1564851) (lf 140753326931995) (lf 1564851) (lf 1564851)) (lf 1013431976714764496) (lf 3219847)) (node (node (lf 7896026202252887867526) (lf 8265060166213724373022) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217821732469624815622) (lf 1108016359747272718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104127639757) (lf 1134996726765027356)) (node (node (lf 18144022470681) (lf 7896026217641687826484) (lf 18144022470681) (lf 18144022470681)) (node (lf 6510223437) (lf 9076897063737167347768) (lf 6510223437) (lf 6510223437)) (lf 9445872513900345000124) (lf 1008906378532118582))) (node (node (node (lf 10134610055) (lf 1134990677302951960) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 118757658394656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 3522881)) (node (node (lf 10134659219) (lf 7527091322972686172188) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 1071939183813246984) (lf 4094009373) (lf 4094009373)) (lf 1925315) (lf 734172511369134104)) (node (node (lf 31338296188937) (lf 1135006070465789996) (lf 31338296188937) (lf 31338296188937)) (node (lf 57730333745223) (lf 130854232195104) (lf 57730333745223) (lf 57730333745223)) (lf 202317388120144) (lf 1008893184392585246)) (node (node (lf 1351843) (lf 918834384642506806) (lf 1351843) (lf 1351843)) (node (lf 1728659) (lf 140753461870660) (lf 1728659) (lf 1728659)) (lf 3195139) (lf 123151745310784))) (node (node (node (lf 1122437) (lf 963853888912883736) (lf 1122437) (lf 1122437)) (node (lf 9076653868811560468630) (lf 1130512370469748792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321693) (lf 3539279)) (node (node (lf 12147925139) (lf 9298167905236374257692) (lf 12147925139) (lf 12147925139)) (node (lf 516127) (lf 1071964472581062664) (lf 516127) (lf 516127)) (lf 16443613413) (lf 918817891968114712)) (node (node (lf 972878684850667668) (lf 1135024762163740716) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 128107668971721) (lf 130855843004448) (lf 128107668971721) (lf 128107668971721)) (lf 974903) (lf 123151745122339)) (node (node (lf 1035927981061849222) (lf 1008916274136809536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106587207) (lf 8560262142076933308496) (lf 48934106587207) (lf 48934106587207)) (lf 3244301) (lf 1008918479804039244))))) (node (node (node (node (node (lf 155653) (lf 1135024764781297750) (lf 155653) (lf 155653)) (node (lf 1515657) (lf 1008923970718318656) (lf 1515657) (lf 1515657)) (node (lf 12617969311018801217558) (lf 1153049061915164752) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3277079)) (node (node (lf 13490135177) (lf 9298059816646293913624) (lf 13490135177) (lf 13490135177)) (node (lf 35737953558553) (lf 138004682702904) (lf 35737953558553) (lf 35737953558553)) (lf 15101305037) (lf 3359067)) (node (node (lf 10268876933) (lf 900806791724892190) (lf 10268876933) (lf 10268876933)) (node (lf 11806208975238779568160) (lf 1071965572092706824) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15369543845) (lf 1008895936929988632)) (node (node (lf 221203) (lf 918833285130780718) (lf 221203) (lf 221203)) (node (lf 8560262142083443769480) (lf 140751984590880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 135805928259766) (lf 138546787147820))) (node (node (node (lf 1409359877) (lf 9297861658262689251352) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 138004682309640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332287348809) (lf 140753864867956) (lf 53332287348809) (lf 53332287348809)) (lf 3309861)) (node (node (lf 13758472331) (lf 9297870667660967264284) (lf 13758472331) (lf 13758472331)) (node (lf 516147) (lf 138004682817606) (lf 516147) (lf 516147)) (lf 12986944727638820388896) (lf 3408241)) (node (node (lf 100615985504407) (lf 8264952079822667284510) (lf 100615985504407) (lf 100615985504407)) (node (lf 97926681079912863791333380) (lf 1108016359344619528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541542600) (lf 85766403784732)) (node (node (lf 1302559) (lf 963880277192015918) (lf 1302559) (lf 1302559)) (node (lf 8707800064226900869260) (lf 1153030368606601272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1693418338862694456) (lf 1008905279020490804))) (node (node (node (lf 1543577607) (lf 918817891967926296) (lf 1543577607) (lf 1543577607)) (node (lf 31339638579221) (lf 1130511268676403222) (lf 31339638579221) (lf 31339638579221)) (lf 119311441666201) (lf 3424565)) (node (node (lf 86871016292486) (lf 1008892084880785436) (lf 86871016292486) (lf 86871016292486)) (node (lf 2056371) (lf 17181819035) (lf 2056371) (lf 2056371)) (lf 106994141370981130044981282) (lf 3473789)) (node (node (lf 48929945346069) (lf 4295344172) (lf 48929945346069) (lf 48929945346069)) (node (lf 1035937878814244998) (lf 1071975468502810644) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 138554371768524) (lf 86865713848350)) (node (node (lf 53330676293663) (lf 963869282075672628) (lf 53330676293663) (lf 53330676293663)) (node (lf 53331750395977) (lf 8560181070686570725444) (lf 53331750395977) (lf 53331750395977)) (lf 25636552766) (lf 109962102112320))) (node (node (node (lf 1188963496369373188) (lf 7896017195049270280216) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 65424767508519) (lf 16846274592) (lf 65424767508519) (lf 65424767508519)) (lf 1827027) (lf 3342661)) (node (node (lf 15944596496403) (lf 918820090991345692) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980091037) (lf 1044909887320227848) (lf 16980091037) (lf 16980091037)) (lf 7315726437) (lf 89620398571544)) (node (node (lf 84628054252196339615170568) (lf 109955995140140) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 44535120437257) (lf 1044942872669356064) (lf 44535120437257) (lf 44535120437257)) (lf 8389566579) (lf 3087368227)) (node (node (lf 29140078338053) (lf 7896107283534492270646) (lf 29140078338053) (lf 29140078338053)) (node (lf 16443449541) (lf 1153035867104346182) (lf 16443449541) (lf 16443449541)) (lf 3449251) (lf 918844288233209928)))) (node (node (node (node (lf 1335429) (lf 1135030259721961539) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 9298167929425630068808) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 135804250415303) (lf 8707908156658962727000) (lf 135804250415303) (lf 135804250415303)) (lf 3473693)) (node (node (lf 9597722763) (lf 8265105198911463276568) (lf 9597722763) (lf 9597722763)) (node (lf 4362543157) (lf 140749836845083) (lf 4362543157) (lf 4362543157)) (lf 2072797) (lf 3318163)) (node (node (lf 12147990677) (lf 1134993975837818910) (lf 12147990677) (lf 12147990677)) (node (lf 1441187619047669792) (lf 1071971069650927624) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 7986798663) (lf 1134990677303123992)) (node (node (lf 1269899) (lf 100059853537326) (lf 1269899) (lf 1269899)) (node (lf 1053954476615417994) (lf 140753326932000) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1112522164304265398) (lf 123158389325870))) (node (node (node (lf 2483134469) (lf 6715326495137909162008) (lf 2483134469) (lf 2483134469)) (node (lf 1360112928808026126) (lf 140754333794312) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 48934106505241) (lf 3309863)) (node (node (lf 13758603405) (lf 85766202294300) (lf 13758603405) (lf 13758603405)) (node (lf 417819) (lf 1130531064315183192) (lf 417819) (lf 417819)) (lf 123710025179345) (lf 3277173)) (node (node (lf 118209782161559) (lf 963857187447767070) (lf 118209782161559) (lf 118209782161559)) (node (lf 13490495621) (lf 1071975467965939724) (lf 13490495621) (lf 13490495621)) (lf 7315742765) (lf 918841536836894748)) (node (node (lf 10551816850382935736334) (lf 1135019264605519918) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5436399631) (lf 1071975470918729784) (lf 5436399631) (lf 5436399631)) (lf 2056427) (lf 100059853537315))) (node (node (node (lf 2617368583) (lf 810731499300438040) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 1130538756467507222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123709622395033) (lf 3522875)) (node (node (lf 1712271) (lf 7379508363183486566428) (lf 1712271) (lf 1712271)) (node (lf 4362575925) (lf 1071933686255026184) (lf 4362575925) (lf 4362575925)) (lf 1876163) (lf 3383707)) (node (node (lf 48932092846103) (lf 123151745138732) (lf 48932092846103) (lf 48932092846103)) (node (lf 44535120453701) (lf 7305658333195195957270) (lf 44535120453701) (lf 44535120453701)) (lf 1958118) (lf 900806791725080606)) (node (node (lf 53330676293657) (lf 7896125296833490157620) (lf 53330676293657) (lf 53330676293657)) (node (lf 123709085556937) (lf 1153035866970128452) (lf 123709085556937) (lf 123709085556937)) (lf 2105596) (lf 112155286855744))) (node (node (node (lf 1188989885655097350) (lf 7379517368183718068248) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 65424633159703) (lf 1130511269750145062) (lf 65424633159703) (lf 65424633159703)) (lf 1728715) (lf 3375437)) (node (node (lf 10182836929063844724740) (lf 8265042150715703230492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362592287) (lf 7969822176946659196936) (lf 4362592287) (lf 4362592287)) (lf 7315693605) (lf 819744752580083736)) (node (node (lf 119307280507017) (lf 138546787123244) (lf 119307280507017) (lf 119307280507017)) (node (lf 57730333810761) (lf 972886377069330464) (lf 57730333810761) (lf 57730333810761)) (lf 16980549875) (lf 10939269164)) (node (node (lf 12148056197) (lf 8265060179407863906358) (lf 12148056197) (lf 12148056197)) (node (lf 1098999269854691524) (lf 1153040265150922822) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3383707) (lf 1008916280780783688)))) (node (node (node (node (lf 1597575) (lf 702645107840745496) (lf 1597575) (lf 1597575)) (node (lf 128654337392778) (lf 1130484879457419272) (lf 128654337392778) (lf 128654337392778)) (node (lf 135804116066455) (lf 1099009165458571352) (lf 135804116066455) (lf 135804116066455)) (lf 3440927)) (node (node (lf 7453250302387237781643) (lf 711654506118758428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107974297) (lf 1130522266879852612) (lf 101717107974297) (lf 101717107974297)) (lf 16980353181) (lf 3490145)) (node (node (lf 47830433718279) (lf 963857187447619614) (lf 47830433718279) (lf 47830433718279)) (node (lf 581699) (lf 1071975467697504264) (lf 581699) (lf 581699)) (lf 16577847527) (lf 878288799225069596)) (node (node (lf 85837127663781805736280084) (lf 1008906378532012078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59928551661581) (lf 1071965573971755044) (lf 59928551661581) (lf 59928551661581)) (lf 7986815065) (lf 98960543318068))) (node (node (node (lf 10000343173) (lf 7895918115857467949080) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 1130512368053829652) (lf 3691421747) (lf 3691421747)) (lf 6510288921) (lf 3457325)) (node (node (lf 25840603750411) (lf 1008892084880769052) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548459) (lf 1130538761970434152) (lf 1548459) (lf 1548459)) (lf 141302345474265) (lf 3424633)) (node (node (lf 118208171532423) (lf 8265042151815214858270) (lf 118208171532423) (lf 118208171532423)) (node (lf 5839069255) (lf 130851413426190) (lf 5839069255) (lf 5839069255)) (lf 8389500973) (lf 1008895937198424092)) (node (node (lf 999903581552459926) (lf 819754092523339828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 183623408467982) (lf 1153051259327840312) (lf 183623408467982) (lf 183623408467982)) (lf 1711436585126035516) (lf 900827140072210486))) (node (node (node (lf 9597689991) (lf 918817891967942680) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759972) (lf 138001997414432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 761883) (lf 3440961)) (node (node (lf 114358739894408) (lf 9297969746852769595420) (lf 114358739894408) (lf 114358739894408)) (node (lf 4094074925) (lf 1071938084301602824) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 3506559)) (node (node (lf 31337759285257) (lf 918833285130780716) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933703852103) (lf 130852889853984) (lf 48933703852103) (lf 48933703852103)) (lf 24696946792) (lf 963857187447791646)) (node (node (lf 319523) (lf 9298122882434240004148) (lf 319523) (lf 319523)) (node (lf 123159329734856) (lf 8707908145663846449220) (lf 123159329734856) (lf 123159329734856)) (lf 17249042656) (lf 117653516083264))) (node (node (node (lf 13490004103) (lf 9297978751853001097240) (lf 13490004103) (lf 13490004103)) (node (lf 9076653869361651925142) (lf 1130537658029604902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810525) (lf 3539277)) (node (node (lf 10268876947) (lf 9298077833243826683932) (lf 10268876947) (lf 10268876947)) (node (lf 516151) (lf 7969876220142187741192) (lf 516151) (lf 516151)) (lf 16443580645) (lf 107212584779800)) (node (node (lf 119309428007061) (lf 1008918473160097836) (lf 119309428007061) (lf 119309428007061)) (node (lf 114912455614661) (lf 972891874627551264) (lf 114912455614661) (lf 114912455614661)) (lf 1135041812513980596) (lf 112161125400620)) (node (node (lf 10847144907794593103878) (lf 9298167919530025418806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1098999269451923604) (lf 1108016363505369158) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3293449) (lf 963882483530252364)))) (node (node (node (node (lf 1335443) (lf 7379400274593406222360) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1130511267736879112) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076770979996205891734) (lf 1071986469256396904) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178789)) (node (node (lf 24740957888517) (lf 7379409283991684235292) (lf 24740957888517) (lf 24740957888517)) (node (lf 516157) (lf 140750642962500) (lf 516157) (lf 516157)) (lf 1843297) (lf 3195235)) (node (node (lf 87421443301523) (lf 810734798640676894) (lf 87421443301523) (lf 87421443301523)) (node (lf 1630403) (lf 9076842994153359736840) (lf 1630403) (lf 1630403)) (lf 9076870068535266164902) (lf 810737553593761820)) (node (node (lf 990878240020267148) (lf 117653516058670) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130305886871693) (lf 140753461608484) (lf 130305886871693) (lf 130305886871693)) (lf 7852597305) (lf 918833285130903604))) (node (node (node (lf 11074183301) (lf 810731499300421656) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 140754333892628) (lf 12148170899) (lf 12148170899)) (lf 14564384969) (lf 3457327)) (node (node (lf 3154239495) (lf 85766202310684) (lf 3154239495) (lf 3154239495)) (node (lf 1564843) (lf 138005085798516) (lf 1564843) (lf 1564843)) (lf 1153045214564942040) (lf 3375485)) (node (node (lf 7896026205551422750854) (lf 9298077834343338311710) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 127008023060679) (lf 828743699054985236) (lf 127008023060679) (lf 127008023060679)) (lf 1135037413930598604) (lf 1135014318951071772)) (node (node (lf 35736342749213) (lf 8264961099116549947444) (lf 35736342749213) (lf 35736342749213)) (node (lf 663629) (lf 1153055657374416952) (lf 663629) (lf 663629)) (lf 9445872513899808129212) (lf 1008913531129298998))) (node (node (node (lf 13355835527) (lf 6715425574329711493144) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 127553751547936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810643) (lf 3547567)) (node (node (lf 14161191059) (lf 7896026204447548293148) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 828737101985218568) (lf 8389107757) (lf 8389107757)) (lf 1925283) (lf 878287699444989976)) (node (node (lf 48930482233353) (lf 100059853537324) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166964745) (lf 140749836845088) (lf 48933166964745) (lf 48933166964745)) (lf 7852679219) (lf 1008913529518686238)) (node (node (lf 1368227) (lf 963870381587300406) (lf 1368227) (lf 1368227)) (node (lf 14430134419) (lf 1153055658179723332) (lf 14430134419) (lf 14430134419)) (lf 3219847) (lf 123158389325888))) (node (node (node (lf 13490004101) (lf 1008889885857677336) (lf 13490004101) (lf 13490004101)) (node (lf 1515577) (lf 1130517868027969592) (lf 1515577) (lf 1515577)) (lf 8389369933) (lf 3359063)) (node (node (lf 86321931657349) (lf 86864505962526) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819292319) (lf 9076680864566774104072) (lf 12819292319) (lf 12819292319)) (lf 15906676933) (lf 918841536568459288)) (node (node (lf 972878684850667656) (lf 1135030259721961516) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8560262142083443769540) (lf 140751447654432) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7986798679) (lf 123156241842220)) (node (node (lf 1368229) (lf 1135017065582231616) (lf 1368229) (lf 1368229)) (node (lf 65426915254343) (lf 1071975472529342544) (lf 65426915254343) (lf 65426915254343)) (lf 3391763) (lf 1135019267223158860))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135024762163740739) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908921) (lf 1135024762163740736) (lf 1908921) (lf 1908921)) (node (lf 12618104419557713788950) (lf 1153051260938453072) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3424537)) (node (node (lf 1006739467) (lf 7896125281440327368728) (lf 1006739467) (lf 1006739467)) (node (lf 4362543159) (lf 1130537659237564472) (lf 4362543159) (lf 4362543159)) (lf 16980386013) (lf 3391835)) (node (node (lf 12147957909) (lf 918821190502809630) (lf 12147957909) (lf 12147957909)) (node (lf 1441187619047702584) (lf 1153030365385375752) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892455) (lf 1008889885857701912)) (node (node (lf 1286299) (lf 963869282075574318) (lf 1286299) (lf 1286299)) (node (lf 8560262142083443753096) (lf 130857453813792) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 135805928128694) (lf 10939269166))) (node (node (node (lf 2483101701) (lf 711652306961285144) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856010252) (lf 1130537656016338952) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510288983) (lf 140753999085686) (lf 6510288983) (lf 6510288983)) (lf 3162407)) (node (node (lf 112710479093899) (lf 85764994334748) (lf 112710479093899) (lf 112710479093899)) (node (lf 516139) (lf 1130538759688732742) (lf 516139) (lf 516139)) (lf 1585320401323098144) (lf 3457393)) (node (node (lf 118208171548823) (lf 819741997895434270) (lf 118208171548823) (lf 118208171548823)) (node (lf 11953940559313576148996) (lf 140753461379080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906726091) (lf 107212853215260)) (node (node (lf 18144022421519) (lf 1008916274136809518) (lf 18144022421519) (lf 18144022421519)) (node (lf 8707854109071898132620) (lf 1071971072872153144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693418338057388088) (lf 1008913530995081268))) (node (node (node (lf 2617319431) (lf 963853888912719896) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 1130512368188047382) (lf 64325255864371) (lf 64325255864371)) (lf 15101272265) (lf 3424567)) (node (node (lf 1171597) (lf 1134992876326207516) (lf 1171597) (lf 1171597)) (node (lf 2056347) (lf 17181925614) (lf 2056347) (lf 2056347)) (lf 1892581) (lf 3506557)) (node (node (lf 18143619768329) (lf 109955994992684) (lf 18143619768329) (lf 18143619768329)) (node (lf 8486466154191170060422) (lf 140753461477396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040935654) (lf 89620801388574)) (node (node (lf 35736342732825) (lf 1008905279020466228) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436448841) (lf 1071965576119238724) (lf 5436448841) (lf 5436448841)) (lf 3129406) (lf 109955995164736))) (node (node (node (lf 9740205143286557491204) (lf 8264952076524132401176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424767508503) (lf 17181138976) (lf 65424767508503) (lf 65424767508503)) (lf 1827019) (lf 3162439)) (node (node (lf 29138736029715) (lf 963856087936139292) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564735) (lf 130851010773000) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 83567380365336)) (node (node (lf 84122774184073) (lf 112155286831148) (lf 84122774184073) (lf 84122774184073)) (node (lf 57730333745221) (lf 130855037599776) (lf 57730333745221) (lf 57730333745221)) (lf 7852679221) (lf 10939121708)) (node (node (lf 55528894341157) (lf 8265042165009354391606) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564237461) (lf 8560262136579375169606) (lf 14564237461) (lf 14564237461)) (lf 3482023) (lf 963880277192015939)))) (node (node (node (node (lf 1597573) (lf 1135030264486920288) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 9298122895628379537484) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 1071984269159366744) (lf 119311441649815) (lf 119311441649815)) (lf 3490077)) (node (node (lf 13624254603) (lf 9298122867041077215256) (lf 13624254603) (lf 13624254603)) (node (lf 3825639449) (lf 140754334187576) (lf 3825639449) (lf 3825639449)) (lf 1810589) (lf 3375457)) (node (node (lf 1237015) (lf 810734797835321374) (lf 1237015) (lf 1237015)) (node (lf 1441187618913452064) (lf 1153035862943596552) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 6912794663) (lf 1135014318682636312)) (node (node (lf 1286173) (lf 900819985864507438) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 134156391448608) (lf 1679437) (lf 1679437)) (lf 7986913385) (lf 819754099167117364))) (node (node (node (lf 4630618117) (lf 711652308303462424) (lf 4630618117) (lf 4630618117)) (node (lf 1360121175480811534) (lf 130852286742542) (lf 1360121175480811534) (lf 1360121175480811534)) (lf 5973401625) (lf 3375405)) (node (node (lf 112710479093893) (lf 900805692213264412) (lf 112710479093893) (lf 112710479093893)) (node (lf 11584834534455200006170) (lf 1130537661385048152) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 141302345490649) (lf 3252619)) (node (node (lf 100615985488019) (lf 1008893184392560670) (lf 100615985488019) (lf 100615985488019)) (node (lf 13758931077) (lf 1071984264059093004) (lf 13758931077) (lf 13758931077)) (lf 68726792478765) (lf 963859940924637212)) (node (node (lf 105014031999119) (lf 1008923970718318638) (lf 105014031999119) (lf 105014031999119)) (node (lf 183623811153990) (lf 9002983986652628320312) (lf 183623811153990) (lf 183623811153990)) (lf 2072701) (lf 100066497396790))) (node (node (node (lf 2617434119) (lf 819738698689396760) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 107762541953056) (lf 134702591025301) (lf 134702591025301)) (lf 1008925627905540248) (lf 3350935)) (node (node (lf 1155209) (lf 7527082315773431414812) (lf 1155209) (lf 1155209)) (node (lf 4362575917) (lf 666607513789169672) (lf 4362575917) (lf 4362575917)) (lf 1876131) (lf 3408255)) (node (node (lf 18143619751945) (lf 819754091852234796) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933166964805) (lf 1071957876450721814) (lf 48933166964805) (lf 48933166964805)) (lf 16040935654) (lf 900827138461597726)) (node (node (lf 10625756950164884652056) (lf 8265060178308352278580) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14027432137) (lf 8560262135479863541828) (lf 14027432137) (lf 14027432137)) (lf 17249042656) (lf 112163272884288))) (node (node (node (lf 1188989885655097348) (lf 7527091320773662916632) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 93696104730989123407855638) (lf 1130512369261789222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056403) (lf 3391821)) (node (node (lf 10182836931263069331460) (lf 9298059818845317169180) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 532543) (lf 1071957875511197704) (lf 532543) (lf 532543)) (lf 7852564549) (lf 83567178965016)) (node (node (lf 119309428007063) (lf 1008916274136809516) (lf 119309428007063) (lf 119309428007063)) (node (lf 48933703852041) (lf 1044943972181000224) (lf 48933703852041) (lf 48933703852041)) (lf 139104664576181) (lf 4496818220)) (node (node (lf 15369412773) (lf 9298077847537477845046) (lf 15369412773) (lf 15369412773)) (node (lf 990910679371776148) (lf 8707908146763358076998) (lf 990910679371776148) (lf 990910679371776148)) (lf 3178761) (lf 1135017065582231619)))) (node (node (node (node (lf 1204363) (lf 6641530511643681980440) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1130485978969063432) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 1108016364713328728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473695)) (node (node (lf 1155085) (lf 6641539521041959993372) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 1130531062973005892) (lf 12416639129) (lf 12416639129)) (lf 15101321431) (lf 3514795)) (node (node (lf 47832447000599) (lf 1008893184392413214) (lf 47832447000599) (lf 47832447000599)) (node (lf 614467) (lf 1153040260990173192) (lf 614467) (lf 614467)) (lf 16040911047) (lf 89620667007004)) (node (node (lf 85837127663781805736280076) (lf 1135007169977434158) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100344827939109294114947140) (lf 1071971071529975844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986815033) (lf 107214463828020))) (node (node (node (lf 13221568645) (lf 8264852997332330070040) (lf 13221568645) (lf 13221568645)) (node (lf 3557187603) (lf 1130522263658627092) (lf 3557187603) (lf 3557187603)) (lf 5973286937) (lf 3506477)) (node (node (lf 2080497675) (lf 1134992876326191132) (lf 2080497675) (lf 2080497675)) (node (lf 1548443) (lf 140753058881640) (lf 1548443) (lf 1548443)) (lf 141302345474257) (lf 3449251)) (node (node (lf 118209782210711) (lf 9298059819944828796958) (lf 118209782210711) (lf 118209782210711)) (node (lf 6912925767) (lf 1071975468100157454) (lf 6912925767) (lf 6912925767)) (lf 7315497005) (lf 1008892084880957468)) (node (node (lf 999903581552459918) (lf 7379517383576880857140) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1712209) (lf 1108016362565845048) (lf 1712209) (lf 1712209)) (lf 14020088509751603462204) (lf 963870386754863158))) (node (node (node (lf 10134560903) (lf 963853888912736280) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 114359611818016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 680011) (lf 3473729)) (node (node (lf 1543675923) (lf 819740898383806492) (lf 1543675923) (lf 1543675923)) (node (lf 4094074909) (lf 6124994647185017716744) (lf 4094074909) (lf 4094074909)) (lf 1892515) (lf 3539327)) (node (node (lf 48929945329673) (lf 963869282075574316) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874311) (lf 130853024088096) (lf 57729796874311) (lf 57729796874311)) (lf 24696946768) (lf 963877533244899358)) (node (node (lf 352291) (lf 9298167918430513791028) (lf 352291) (lf 352291)) (node (lf 5839151123) (lf 1071984267817189444) (lf 5839151123) (lf 5839151123)) (lf 3162371) (lf 117660831105088))) (node (node (node (lf 10268778631) (lf 900803493190172696) (lf 10268778631) (lf 10268778631)) (node (lf 9076626847213796245654) (lf 1130538757541249062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321741) (lf 3359055)) (node (node (lf 99516339626131) (lf 8265105201110486532124) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243487) (lf 8560172030501967134728) (lf 4228243487) (lf 4228243487)) (lf 15638241477) (lf 900803493190197272)) (node (node (lf 828746454143238280) (lf 1135019264605519916) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 128106595147973) (lf 1044949469739221024) (lf 128106595147973) (lf 128106595147973)) (lf 2023543) (lf 117653516083244)) (node (node (lf 10847144912192639614982) (lf 918844280247222336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1098999269854576788) (lf 140753461887046) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3326217) (lf 1008918477656555596)))) (node (node (node (node (lf 1597587) (lf 7526974227183351070744) (lf 1597587) (lf 1597587)) (node (lf 11068316684945203691532) (lf 1130512367248523272) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798002144061472918) (lf 140753462165608) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195173)) (node (node (lf 42334217805837) (lf 7526983236581629083676) (lf 42334217805837) (lf 42334217805837)) (node (lf 499763) (lf 140754334285892) (lf 499763) (lf 499763)) (lf 53332555800657) (lf 3309923)) (node (node (lf 100615582834835) (lf 7379508364282998194206) (lf 100615582834835) (lf 100615582834835)) (node (lf 1663171) (lf 1071986462813945864) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 878300893853155356)) (node (node (lf 990895282651873428) (lf 123151745286190) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 130305886822541) (lf 1108016361357885478) (lf 130305886822541) (lf 130305886822541)) (lf 7852466233) (lf 963869287243235380))) (node (node (node (lf 13221666949) (lf 819738698689380376) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 85222217744406) (lf 12282388627) (lf 12282388627)) (lf 14564384921) (lf 3506479)) (node (node (lf 3154370575) (lf 900805692213280796) (lf 3154370575) (lf 3154370575)) (node (lf 1564827) (lf 135255903092763) (lf 1564827) (lf 1564827)) (lf 1153045214564942032) (lf 3391869)) (node (node (lf 1253401) (lf 9298122870339612098590) (lf 1253401) (lf 1253401)) (node (lf 118210990497927) (lf 972858889278324756) (lf 118210990497927) (lf 118210990497927)) (lf 138554371817700) (lf 86865915248670)) (node (node (lf 53328528793629) (lf 9297978767246163886132) (lf 53328528793629) (lf 53328528793629)) (node (lf 6510223433) (lf 1153056756886061112) (lf 6510223433) (lf 6510223433)) (lf 9335178535360133824700) (lf 1135007172595253302))) (node (node (node (lf 13355901063) (lf 810731500105793560) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 138004279394336) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 3178821)) (node (node (lf 14161207443) (lf 8264961085922410414108) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 882780298318970888) (lf 8389107741) (lf 8389107741)) (lf 1990851) (lf 734173610880778264)) (node (node (lf 48932092911641) (lf 918834384642424876) (lf 48932092911641) (lf 48932092911641)) (node (lf 57729259986953) (lf 891820483057057824) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691) (lf 1134996726899245086)) (node (node (lf 1400995) (lf 1008906378532094006) (lf 1400995) (lf 1400995)) (node (lf 16309182611) (lf 7969930297422576746566) (lf 16309182611) (lf 16309182611)) (lf 3260675) (lf 138549404860480))) (node (node (node (lf 1253513) (lf 1134990677303099416) (lf 1253513) (lf 1253513)) (node (lf 35737953558581) (lf 1130522266074546232) (lf 35737953558581) (lf 35737953558581)) (lf 6241755165) (lf 3424599)) (node (node (lf 99516339658901) (lf 810734797835304990) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819284126) (lf 7674737322161552801800) (lf 12819284126) (lf 12819284126)) (lf 15906676901) (lf 963859940656201752)) (node (node (lf 972878684850651272) (lf 819754091852234798) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7969930299079227113608) (lf 1044953867785797664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986667575) (lf 123151745310764)) (node (node (lf 1515685) (lf 963882476215304256) (lf 1515685) (lf 1515685)) (node (lf 65426781003847) (lf 9076770976141740277840) (lf 65426781003847) (lf 65426781003847)) (lf 3178773) (lf 1135019264605519939))))) (node (node (node (node (node (lf 1106053) (lf 1135024766928781398) (lf 1106053) (lf 1106053)) (node (lf 1908873) (lf 1135030259721961536) (lf 1908873) (lf 1908873)) (node (lf 12618104419557713690646) (lf 1108016364176457808) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3375389)) (node (node (lf 2885787659) (lf 8265060162915189489688) (lf 2885787659) (lf 2885787659)) (node (lf 3825655833) (lf 1107986673805738040) (lf 3825655833) (lf 3825655833)) (lf 15101304989) (lf 3490139)) (node (node (lf 99516339626117) (lf 963857187447603230) (lf 99516339626117) (lf 99516339626117)) (node (lf 11806208975238779568160) (lf 7969930263337716285448) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7047274567) (lf 1008913529116033048)) (node (node (lf 1302683) (lf 1008905279020367918) (lf 1302683) (lf 1302683)) (node (lf 630859) (lf 140753058463776) (lf 630859) (lf 630859)) (lf 1112522164304265398) (lf 4496818222))) (node (node (node (lf 4630585349) (lf 711652307095502872) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 1130538755527983112) (lf 25841409253391) (lf 25841409253391)) (lf 53332287348761) (lf 3211559)) (node (node (lf 10537246853) (lf 810733698323677212) (lf 10537246853) (lf 10537246853)) (node (lf 516123) (lf 140750777180230) (lf 516123) (lf 516123)) (lf 1585320401323032608) (lf 3482023)) (node (node (lf 100615582834823) (lf 900806791725056030) (lf 100615582834823) (lf 100615582834823)) (node (lf 13758963909) (lf 130851279208460) (lf 13758963909) (lf 13758963909)) (lf 15906726059) (lf 900805692213452828)) (node (node (lf 10551816850933027127318) (lf 1135017065582231598) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8707854107422429315212) (lf 1153035866164822072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072827) (lf 1135006070465912884))) (node (node (node (lf 4764803079) (lf 1008889885857513496) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412517) (lf 1130531059885998102) (lf 64324987412517) (lf 64324987412517)) (lf 15101272217) (lf 3359035)) (node (node (lf 14026924173) (lf 6715425576528734748700) (lf 14026924173) (lf 14026924173)) (node (lf 9224227824150015983770) (lf 1130538762775740532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925349) (lf 3539325)) (node (node (lf 31338296188951) (lf 112155286683692) (lf 31338296188951) (lf 31338296188951)) (node (lf 1035945575395639430) (lf 1153056754470141972) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040935654) (lf 86865915412510)) (node (node (lf 53328528777241) (lf 1135006070465888308) (lf 53328528777241) (lf 53328528777241)) (node (lf 6510223437) (lf 7969930296323065118788) (lf 6510223437) (lf 6510223437)) (lf 25636552766) (lf 109964249595968))) (node (node (node (lf 1188989884648439812) (lf 9297969744653746339864) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 30239992635415) (lf 17181925408) (lf 30239992635415) (lf 30239992635415)) (lf 2056415) (lf 3211591)) (node (node (lf 29139004497941) (lf 1008892084880932892) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592311) (lf 1071946880394756104) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 83565971005464)) (node (node (lf 101715094462613) (lf 117653516058668) (lf 101715094462613) (lf 101715094462613)) (node (lf 48933166948361) (lf 140750642249760) (lf 48933166948361) (lf 48933166948361)) (lf 8389566517) (lf 98966985670700)) (node (node (lf 10773348923200854310916) (lf 9298059833138968330294) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16443449493) (lf 8707836089169320017990) (lf 16443449493) (lf 16443449493)) (lf 3514795) (lf 963880284506996808)))) (node (node (node (node (lf 1138823) (lf 5829873772398985314328) (lf 1138823) (lf 1138823)) (node (lf 3020251147) (lf 9298167931624653324364) (lf 3020251147) (lf 3020251147)) (node (lf 135804250415255) (lf 1071986468182655064) (lf 135804250415255) (lf 135804250415255)) (lf 3522845)) (node (node (lf 11476787339) (lf 9298167903037351002136) (lf 11476787339) (lf 11476787339)) (node (lf 4362543129) (lf 1130512371275055172) (lf 4362543129) (lf 4362543129)) (lf 16980353229) (lf 3408225)) (node (node (lf 47830433718291) (lf 819741997224280094) (lf 47830433718291) (lf 47830433718291)) (node (lf 1597507) (lf 8560262102494514708488) (lf 1597507) (lf 1597507)) (lf 16577798375) (lf 734173611149213724)) (node (node (lf 18143888187405) (lf 918834384642424878) (lf 18143888187405) (lf 18143888187405)) (node (lf 59928820162629) (lf 135255903092768) (lf 59928820162629) (lf 59928820162629)) (lf 7986913369) (lf 878301994975412276))) (node (node (node (lf 4630683653) (lf 7379409281792660979736) (lf 4630683653) (lf 4630683653)) (node (lf 1360121175480778766) (lf 1130494775867523092) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 6510288969) (lf 3391789)) (node (node (lf 918820095354028164) (lf 918820090991181852) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564861) (lf 1130538760896692312) (lf 1564861) (lf 1564861)) (lf 141302345490641) (lf 3375481)) (node (node (lf 118208171532435) (lf 1134993975837982750) (lf 118208171532435) (lf 118208171532435)) (node (lf 8412634141899923931268) (lf 1108016359613054988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693613) (lf 963856087936163868)) (node (node (lf 855771350710796430) (lf 1135024762163740718) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 183623811153934) (lf 9076770962947600744504) (lf 183623811153934) (lf 183623811153934)) (lf 1711436585663037500) (lf 100060054945846))) (node (node (node (lf 4764917767) (lf 83567179055128) (lf 4764917767) (lf 4764917767)) (node (lf 134702322458773) (lf 138001863180320) (lf 134702322458773) (lf 134702322458773)) (lf 761939) (lf 3375425)) (node (node (lf 1712269) (lf 7896017197248293535772) (lf 1712269) (lf 1712269)) (node (lf 4362575901) (lf 6789068426640514777096) (lf 4362575901) (lf 4362575901)) (lf 1925351) (lf 3441023)) (node (node (lf 31338296188949) (lf 98960341893164) (lf 31338296188949) (lf 31338296188949)) (node (lf 57729259987013) (lf 1071971070590451734) (lf 57729259987013) (lf 57729259987013)) (lf 7315726417) (lf 918821190502998046)) (node (node (lf 10625756967207516225560) (lf 9298077846437966217268) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15101206733) (lf 8707836088069808390212) (lf 15101206733) (lf 15101206733)) (lf 17249042656) (lf 117653516058659))) (node (node (node (lf 10268778631) (lf 7896026202248525037592) (lf 10268778631) (lf 10268778631)) (node (lf 7010591510958326464662) (lf 1130522264866586662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056395) (lf 3457357)) (node (node (lf 86321931657363) (lf 7896125283639350624284) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228309039) (lf 7305793433487435923464) (lf 4228309039) (lf 4228309039)) (lf 7852564517) (lf 89620398735384)) (node (node (lf 101715094446217) (lf 1135017065582231596) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729796874249) (lf 130855171833888) (lf 57729796874249) (lf 57729796874249)) (lf 139104664461493) (lf 13086752812)) (node (node (lf 1026919682161262724) (lf 8265105215404137693238) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1098999269854691476) (lf 1071984267951407174) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3211529) (lf 1135017070347386952)))) (node (node (node (node (lf 1335435) (lf 6715317487938654404632) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1130494775062216712) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191327264458147414166) (lf 140753462034520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490079)) (node (node (lf 24740957888523) (lf 6715326497336932417564) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416622745) (lf 1130533261996294212) (lf 12416622745) (lf 12416622745)) (lf 15101321375) (lf 3539297)) (node (node (lf 47832447049751) (lf 1134993975837835294) (lf 47832447049751) (lf 47832447049751)) (node (lf 680003) (lf 8707908112678497615880) (lf 680003) (lf 680003)) (lf 16577781959) (lf 85766403620892)) (node (node (lf 85837127663780156267462668) (lf 109955995140142) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 100344827939109294114947084) (lf 1071975469576552484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986683961) (lf 900818886352986164))) (node (node (node (lf 10000375941) (lf 9297870665461944008728) (lf 10000375941) (lf 10000375941)) (node (lf 7717953587) (lf 1130531059751780372) (lf 7717953587) (lf 7717953587)) (lf 12691792317210438467608) (lf 3359023)) (node (node (lf 3154239499) (lf 810733698323693596) (lf 3154239499) (lf 3154239499)) (node (lf 2056381) (lf 140754334580840) (lf 2056381) (lf 2056381)) (lf 141302345441489) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 7896125284738862252062) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5839052807) (lf 1071984264193310734) (lf 5839052807) (lf 5839052807)) (lf 68726792233005) (lf 1008913529384468508)) (node (node (lf 8191210140077751713934) (lf 7527091336166825705524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436448841) (lf 140753461772344) (lf 5436448841) (lf 5436448841)) (lf 141304224719085) (lf 1008906383028650038))) (node (node (node (lf 13355786375) (lf 1008889885857529880) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 138002668584992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1558296054108602394) (lf 3506497)) (node (node (lf 82814444134824463330082835) (lf 7379517370382741323804) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389107765) (lf 7305586267904576503816) (lf 8389107765) (lf 8389107765)) (lf 1990891) (lf 112163272884259)) (node (node (lf 48932092846101) (lf 1008905279020367916) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535120453641) (lf 972878680487821344) (lf 44535120453641) (lf 44535120453641)) (lf 24696914000) (lf 1008895937332641822)) (node (node (lf 417827) (lf 900819985864589366) (lf 417827) (lf 417827)) (node (lf 1761491) (lf 1108016363371151428) (lf 1761491) (lf 1761491)) (lf 3187075) (lf 123156241842240))) (node (node (node (lf 10268778629) (lf 918817891968090136) (lf 10268778629) (lf 10268778629)) (node (lf 9076653869361651826838) (lf 1130511270958104632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389402717) (lf 3457359)) (node (node (lf 10537312403) (lf 9298122869240100470812) (lf 10537312403) (lf 10537312403)) (node (lf 516143) (lf 8707745983091911983112) (lf 516143) (lf 516143)) (lf 15638241445) (lf 900827138058944536)) (node (node (lf 972861642219094152) (lf 1008923970718318636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 110514274869385) (lf 1062963868517138464) (lf 110514274869385) (lf 110514274869385)) (lf 974935) (lf 117660831105068)) (node (node (lf 15503646887) (lf 963880277192015936) (lf 15503646887) (lf 15503646887)) (node (lf 1761367) (lf 1153056757825585222) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 1008918473160097859)))) (node (node (node (node (lf 7158066364012550996100) (lf 7895909108658213191704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 1130522262853320712) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 9076798001593970114710) (lf 1108016366055506028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227941)) (node (node (lf 9887797121270128132100) (lf 7895918118056491204636) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 499755) (lf 1130522267014070342) (lf 499755) (lf 499755)) (lf 53332287299617) (lf 3285391)) (node (node (lf 118207768879251) (lf 7527082316872943042590) (lf 118207768879251) (lf 118207768879251)) (node (lf 1728707) (lf 1153051256106614792) (lf 1728707) (lf 1728707)) (lf 860263) (lf 819744752848519196)) (node (node (lf 990895282651873420) (lf 138546787123246) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8707854109071898132676) (lf 1071965575313932344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7047159865) (lf 963869282075697204))) (node (node (node (lf 13221798021) (lf 83567179038744) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 1130494776001740822) (lf 1482805) (lf 1482805)) (lf 123709622509769) (lf 3522863)) (node (node (lf 10671480971) (lf 918820090991198236) (lf 10671480971) (lf 10671480971)) (node (lf 2056383) (lf 138005220016246) (lf 2056383) (lf 2056383)) (lf 1153045214564909264) (lf 3416479)) (node (node (lf 13745439023113) (lf 9298167906335885885470) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035945575462789314) (lf 7969822183543728963604) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 130307833233612) (lf 810737553727979550)) (node (node (lf 35736342749209) (lf 900818886352961588) (lf 35736342749209) (lf 35736342749209)) (node (lf 663625) (lf 7674737355146901635140) (lf 663625) (lf 663625)) (lf 3129462) (lf 1135014320695902262))) (node (node (node (lf 13356032135) (lf 7379508360984463310872) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 15972171803) (lf 31339772796967) (lf 31339772796967)) (lf 2056413) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 9297978754052024352796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058205) (lf 891787497707929608) (lf 12685058205) (lf 12685058205)) (lf 1990819) (lf 711652308504789016)) (node (node (lf 48932092846089) (lf 963870381587218476) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933703852101) (lf 936856480001851424) (lf 48933703852101) (lf 48933703852101)) (lf 16577880275) (lf 1134993975838007326)) (node (node (lf 1466531) (lf 1135007169977516086) (lf 1466531) (lf 1466531)) (node (lf 14564352149) (lf 8560226107782356140102) (lf 14564352149) (lf 14564352149)) (lf 3293443) (lf 138546787147840))) (node (node (node (lf 13490135177) (lf 7527172385566955733016) (lf 13490135177) (lf 13490135177)) (node (lf 31339772813337) (lf 1130531062167699512) (lf 31339772813337) (lf 31339772813337)) (lf 8389369885) (lf 3490135)) (node (node (lf 10537345173) (lf 819741997224263710) (lf 10537345173) (lf 10537345173)) (node (lf 35738356228129) (lf 7969885227341442498568) (lf 35738356228129) (lf 35738356228129)) (lf 16443547845) (lf 963853888912908312)) (node (node (lf 237595) (lf 98960341893166) (lf 237595) (lf 237595)) (node (lf 8560226109437932765320) (lf 1062968266563715104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986667575) (lf 123158389325868)) (node (node (lf 1351817) (lf 1008918473160097856) (lf 1351817) (lf 1351817)) (node (lf 65426780905495) (lf 1153040265822011472) (lf 65426780905495) (lf 65426780905495)) (lf 3195157) (lf 1008923970718318659))))))
set_option maxRecDepth 524288 in
private def p21507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35e35f80d68cdb1afc33646498d96192230cc6ad0c31175635b85d489871a7426144578d12115a324c68308ad17ee34384568bbb1a1422b42ad8c920ab206bc5fb01ad00162ee80048bab175400245df8bbe0012691c1851a45345628a833e9a0f121c67f450d8872345212dc0510a19084e18d825a83cf0764683418989d6079a06fc18901bd07760ee821287170c741c54c29838630a20ccc1850331066e0c2819a834306140d041ef83b207ba2dcc5a70b710d1618d83448363061c0d841b7830e06da0d7c187035d16f62d385bc98c30b74630432f86320cba0fcc5171a4d017e02f81f89a330f5c20a46b98236007a1bbc37719810dd627d83748ccb144c2c0465f84ba3462192c02f0626189c35c865f0649019633286b70bda0192697cc7d0605146602f85189a5b0c441924d1d8622139468e41f583a607d234dc1d30a121a6a695c08d08e134a61a48cc087bf0f7c2384d278636017420983448c07013430146478d96191c156406d8a2201b2692c2610a190fd62ae858287e30fc422d83f49a4712340cd4d218256160234dc26103e90dd618c8039073a0cba036c4f506e901ae35c869b09850006035800100d90dd61ba85229a3f0c4468ec027064933f667e865e883b009c20e450d83a614340fa4d1b8626346419c4b958a922e5268cc3f70b09345e6598666883b0c4427683248837106c231841c8d3f10f42f9c3d70831142e0218119000601a2135c26b0d3d0ffe28583ff067109de34585f284eb09d415c82768d3f074c284804d03e90cfe18d833e8c07074c06a814104c207d408c862906871a7c301425b80b60d0a12bc25b0562095a68ac4811a27125425c4d11824a126420c4d0f81fe12341f74d0d8796150259ecb3b138e0b6c4a74b3b85a20b2c166895882ab150c59d815516ad150e0a9815f1679150624084450971131e2a184c70a81342e36186338d4e18ca684c5cb097d341e28181ee8d7b08b435e86bf0c710ad62ae84ff0ae506d615a82af092e06d2680c4850b9518be2998c448b13340431741e783a200ac10d81e68b0b161426885889a031afc36640dd830e037423844c181ee340225fc4c108b212fa682c6d50c970ab432d864a9a071b3c322c6b50c890f761ee848d01ee0fba680c48d0615067e0c2819e99ff125c25c46ab8d3e1aaa30ec61d19fb1ae42f7455f89c216a42af847099f70a1c14789d699f30ba418245e18d7a178434784a499ef0b3c1834cf58d821ace2d185e38bc61aca679c2d10b5d0c8e188832299e31adc3324cef83a2079a40dc8e1113606fc40d461f8bf2187a676c5710b71317617d8c5c99c333842524ceb89120c9c1d04ce983020bd405e81a8999f0ba46674ce78aee16fa672c2db0a6e16ca671c4a719c30c2466fc6930d2a195a0d9c1870365337623d85311889336e2028cd98cfa184a2edc3c1181116ee2d385b90b76157427c84e08bb300142ed85d8868f01741a34cd7894e33562e28cd3986e1a32302c6b50c090d1e18d84130a2e0d1a668c4e703cd333e168830886e70dcc6604ccd87ae11c22ffc6b90bfd332e35c861c999314446604cc78816161a0c5c01f0127062c049434186360d02660c31b068518466608610998b179430a4c538d1a129a33bcc530ced330e1e584b899831b2c3464cbf821203dc00f4cbd81e6040c00f419d891a067265dc48907d932e618d8346996f32b42534519863614641a341f983b614640fc45f98d5a17e233ac6cb0ce9180634f8600996b169c2dd4cb38d72197a33dc6cb0cf532c6304868e8bcb179433b4caf8d7e18ba656cc410d1d19fe34a867e8cfb178c33e4cab830a124c171819e9953159c16b85b0994f30dc2e14ca58d921552287c50f0a45328e262858289af134426b85449943179c3624c9f8a26160a64ec5bf1937155c364c6c90d961a822f5c5eb0d92171264ccc6f0a661b0c2aa86a58bca1a92637c2d918dd325e2e18c95986e1aea649c6cd1882320616a8c8099230c1414e826c991f0a2c1824c8d85da0b341458c8b8cb21712644c2cd1869321e0ee81df058d320e1768c83060d32160958176990730bc2e24c8188fe159c2d84c7f98d20c1a63ec6510c131afc3044c7b98d20c1263cc2d1059a25ba06ec0dd0365190635f864098ef0c7418f847098eb0b441758c738a6631aa638c533044531be23f85330b6531b60bf847f032531ae1458567060a16bc634cc410ca1114616d85330aaa1a8435185eb0bc219d435e845098cf226c417891d18cb0b7c07e830a98c70a540bd4c6188fe16c262fc10502f931760c38123036513ce27985228c4b1adc312454b985e0a6a2a4c549099e152a62dc64f0609196636a83050bd317a432c463f8bd218fa62cc64f18af17ac364869898ab15e42e046998af216fa2ebc5d70d32130a629c6a70da1314614a807580ea049c0bd4c4f8b8a31361168c4b8da218ee353863a8c6f1b2c31b4c49830e06d2623c3d707dd31162aa85b318871a8c620c6bf0d7930fe3278c3d8d96184261dc18105f217140d48c398da6185e34a8616986f1b2c36444518b6611441d74c3585da30ce2e28c31861230be36486cb0c9d183615282228bcf179c3064c2d8782129a186c2e3092606760c280ff03390c2e0c2819c85370c3414d830a985705fc23c82cf0392064a614c18105d6069a613c08302f9) (ReplayFast.packedGroup 6 0x25b46b68e0f1c1a32ac63a8a0a9c1f383c4b680ab141214d404a82cd08f616cc3618633134a38461668dc89c1f0c345054e0d8ce627221cbcd6d072e27d4476c0ab1b3d0e5e6b68963072e14dc4764de58a0207ba6c7c4931b1d0e5e6b6839711db0c344fd439793f2258c6b68387077223b423a86c30cde0e5c04a8d9f81fe348a476c47519c919ce16f8de4832f11d46b98ce4806318344768031090206ec4b18d9f088e0e1c04e847d05b214d41dd83970ce6183c0cb80e11c19367e0dd89f5079e37dc4fb84471b561b4c30b81bb05f2367c08681ab017a265a706c07d02f9367e03e817a8063183447680311b3d382e1458285136918c62b086309c1303fc1f64e07835602c40694e058a6a31ce1dd8dc2806323b4243819d01fe111c171817d033631cc01880ab08c6343c6c983ec9b3f238445684471b3d115e2f484569b3f0b341758da30daa17a4182828b1b3e232a701c48718c923b614b88ec9b1f03f470048ed8c1a363c4764d95815632aa6c7cd9504f60c340dd88ad11960b4c6c74e0185c60c2a6cac30d12c623846ca83b5079e27d429a847d013a0e1c335c3971b4a19aa6cac9bf04f6365414a89d69b2b08cc6ca48ed852a23b26ffc3051bfb30bc2e14dfb888e3422476c60d11da121c2238d0901fe033c0cd4df98156066a639c5cb097523b647689bf13f6275c470847f0cf123b60dd82eb167622b44658c7311d937de24a84410971313662685c69beb11dc6544df38ce237c61e084a09baf0be42bf8dd69bdf111c62f4ded841a14d404e82229bd70bd46ef4ddd9bba17126f4c0bd0459379e17a85c49bcb03f40cc4de3878e329231fc0bd045a18fc1d74da79b4e16ca6f0c47b0b65359e2bc8d669bbf17141068ddd817a31326edc42d0aee10126ecc5a31a96170a6ebc1170b8e375661c81aa8c7b18f41164dd387a6301231ec6170c79373e2408d3e8c1b18344934dc9841a088a6e2c53708f616d2633c2e3196924d62998dc2926311ec6724631859a24c43288305054a0a8c111824b0c8618c2498ccaf0c823712306cdcf1266072444d8dc9027a240c24680ff033a319c0cd82e3012a02ac49a893108ee32a429b86c30c660b343068c6a9ba30a8c1254dcf9b92240c17682cd0b8a1b542f48305088e09ec1458d9f1239373629a8dc29b970b3429b8c6a9b9320bc14789031b8f0b346db4dc584460aa41254dc385da32926e0cc9719c936fe1828dbd8c9e36ee61b8d869b7317ac35d4db785da322a6dac2e9191536ce17683049b6315dc6d7c2ed0b8536b633f84049b570be46c34da9879e120c25c4da78d76369661b8da385f217126d0c2f91949367e03e8c5e9b3b19441824c7b85a231ec2d84d9b860a366663485b29b2f2b5c1ca4d9585e214344fb81171a0715fc1368d030b85360e16b8d829b2713fc1974d918d7619d41d74d8f85d6322a6c6c3bb0aad362e2f586a09b130f6406f4d878aee170a6b6cd6d11c2070c4754d85817a06aa6c1c24b0c861b042d84d8181fa09526bfc3d7082d35f624a8d7b888212ea6bcc387075d35de35b83a49aeb041412a4d738d8a35c633884a0994b32942e2481b903635c40e281bb105d35c643a81b9124d35be24b8c5c9adb06f40dd89f89ad7342c10f4d698afe359e11983e09acb10942544d6385f2170c61c81a89ac3145c19f4d5f8cee0eb26aec3871aa9325e2bb8c969ab7039c0c94d59899e148a6abcc41195135562e28677075d354e1c383969aa3042c1854d4f8af230926a6cc950b61352e2f186ce9a9317ec3694be988522fa26a3c333080d35162bf85c29a8715e408a826c9a7f125469f4d41888e120425d4b4b872e2d2c0cb4d3f887212ea33cc2f30af2325c654463f8c7e19e25a5c66f0c1519fe33f86d295d315d42e14ad78c9a1b1256ac3ef07d600f427d4051890e067a027c05d068101365a5804d00a2013c56a404d96962ba40268ad69697010c02280471695187630e80008d07139c01285ef0bda332c312868303d207cc169820d0a1201140f981f504660bbc31cc2ad0c7208b2192c25d064a07d234ec69d00d134f6323862d044534ee30e81e89a73009c0344c1f8a92307a69bc0210082019a09fc13f00d1332602e8cc884e708e41394d358cc617d40334d338042018a34ec69d0bdd17de2ea85f7013d34c60828c469a4f047c06f4d2588c612e21f0cd050b810ea607e82df09220c2a0f9c50903e50e8e1d1845d07510f7e1f083de9a2f12942ee868e99db18246154cd18566067a34dc04d0d3503e607c80de8abb15743324c7189ea0cba41ac23b01bd1b2e68b83388d7f0fb423583a08d6f119425c418b8362118c0c546b5892e06c2356c0570681062e0d781b105720aec23280df03151a9e1c480928d3b32cc69644fb89f60cba34ac0a1003d135e26b86648d27125c624468b890e066a300c60100091a2643d8835037620821a2c51106891a1e16d8c7087ff0c4c1ff468580a23492341c1d119a1150e0ac85428cb7169c676419382fe064a0d4c181035107a60e881e8832b05fc0ca419782fe065a0c8c17f03210c861888320835706040d541a78302069a19cc313067107ce0e981f28c1f196c30745fb8d2a17ea338c6950d25193634a86708beb19342fa45df8d16177a334c68b0cd119be353866e8c871ad432145dd8d7e1772156c6bf0559)) (q (ReplayFast.packedGroup 6 0x3b4616683088feb1fd43fc801e9d9f0bec1384ecd80ba04e2163c239058d3b2e106863c9d931b4c30b8e3e9d8f30dc7244e9182023a42762c2ed06113b0e61b8d809d8331a46304ebf85ee08b21cfc489073d06de24c8135036d183e28b85828b6b183c2da4ebd88da117c1f64ebb851e1c1a75cc24d18e93ade2e8865a9d6b174465a4eb3892631d412685bc9d6301140fa4eaf85de3152756c4d309b21512636c2dd18d93a3617c8e8d1b4527be2bb89ee9d570d3c57e4ea9847209ba745c2dd08fe3a2a751c0951d4516d636385b49d4f06cc02c8c4884c7097c1314ea58b9a2e0a1f0c2f71b0d098e1778263044e0f82751c5e71ba9015602a81389d430a1c43d4259846209620d0c48d03413a7e23d83910b653a7609981b09d3708ec06c82509d330b442d84e97859e0b344594e958a922e42076c2ed050a03b2749c529044516ee63b85ba9d2307ac12b4e8f8a5216dc10f81e104a5399e2b88e6698b3040412840ed98b20c1a029c05300b205da074c5210ab1000e076800301d13a3661c81a69d1716cc6508dd49d13193c18446b982421ae2743c11b1b113a1621e83d71a1d3a0623f82dd1d02064a741c44302f53a066508c608c6718cc3054e7f850a23726dcc3271b7139f6147828510e1077624481dc9cf70bac1478e1b1c7d39e617482eb122939de61e8ce89ceb03c400f4e738ef61dfc2704e718a6625ca737c47b08fe23c272dc489064e396c1f5463d99d20bd431e4e6d820a399a734c2e91cd139ae63e829a9cd30b9c4c94015802a04e20eec327073d023e04781dc9ccf0c9c22483f08343042c0d04e4d891a39325adc28f16b531fe1738c7e9ccb17a41834e6381c215841f84e0988923822730c2eb03510b1e17d82c69cbf18cc7084d5185be354272ec117034d396e235839e9bc314c46f04e5985be0c2a71cc2f719491b2e1a786ca812306140484d8185ee1712306c3d70c1915be1dc856e9ab70b7c6c0418385aa356a06bc18301ad381e16c8e069a8b0bcc6a24dd585ba38e220ec3670839371616d8dc49aa312346a84c6b85a231aa0f3c4931ba900fe01f81e69caf0be461e8c371c92069c2ba810d0831395623a83c7094d381e23e8e069ca7125c22384ba9ca311f41838c7d1c0d393e1e08ca49c0311e416a8433038e12946588e009c9b0c2c0cf808b197d392e2f48cce9c930be42e14e4785da15dc6fe8e429c8b11e42524e43851e0a6a66dccdb034d390616f819c8c03021401486009c7f04440d34e3d894a334c2e14e3b82460bec1374e3988fe0652696c491033d1b2e01384e50d3a141c01384e5085a1b2c69641f3808a07ca0b2c05501b2059409c4e37896e172271ac1bb13fd29665268a59069a2942717c185030e00c41e88e2e9c6707240e1880e9c6306f440c4cb7996e16ca717ce291c5b38b40dd81c30e6d38b639281bd0fb538ae0e081bf0fb538a60c281871c4f1d2438981c90eb51a0e34180669c4b02c4711c095076a034a710c1bd1251387e23f82dd0b6538766748e1b987e0c1a70cc6ef03721d1232fc6330ca9096e3128cf104b6197c19c46018c0203aa52dca5b1499385e26c84cb079a14fa67ec7070e6e06e43ad432199fa0c8270ac969115606f44804e13985a35666d2868c89e313c46ac853e8c3f187c04f4d6d807635b2031c5ef00c50ffe18c831b0701019603283fe8eaf1d5c0dd87d68c3b18740c44a5b94a20d3c52d4e0f84ee000269acd350645383617583068cb7122c170865a9c0f02740ca4091891a02440458471056e067a700c4791ab53796655803718e9376e0978133003d37060bf84790bb936e61eb843b07d935b61278de49a7f0c6418e839e8adf11d46a9456d8ada15bc2704ce585f6126409a81b2989f0e141be85111971220e17d8123035d21fe24c81250361217e24c81250365206e17b8c4e8d170bec09881ae8cd7184425446438352089630884a48443089414f82208c1b10f470445eb97922c241a88bde872f070c37040318c1a17ac0df8031103635b41cb82eb108219ac321887e8cd70b3424383cf015632ac028868b11060b7c42f8c6b0a520e8c1d283e50d6d190e3218c730bd5190e018860d0bd606fc29a88408bd700c440d860d1ada0e5c4b185eb13ea121c1e780ab0d1619ac43a805105be26fc1468cab0a1a27dc0888d09079e02ac345810901ee014416f89bf195627ec2b380e1056e0b243e387c3030a12b41ef8533071216bc00f86bb0d8230f4321824b00e20a8c703466b897a12fc23283e5074117ae2f5860d0062258c40d8d6d072e121c17c866b1baa27ec23d8d3f1b8227da335c60d05f217ac018887512c6206c6b68397090e33941718cab0b7a02541ba8db9070e0eec33585c5089e1b3c368867d0bca0fac1d783d7034a376c4fb4db98062206c3068d6d072e121c4b18ce5195602842f582e30b7a31d42d3838d030a12b41ef85250715339617c89fb08f636e46724dd585c616e22f5c60d0062206c6b683970bd60b7c2438d508cd70e1c30683bb0a6a19aa6c8c2f91ba917ae4b189bf05a615843068031103635b41cb89970bd632ac34589fb1b220f9c68445eb85ea025405589f50a6a37242f5862c9b230ed41e789f51b8a0e1c05e8d909adb07040e18874872f27e40df888080631834018839698cf124c6334c75892638021cbc3970386) (q (ReplayFast.packedGroup 6 0x16a47e0433983fe013410082c3057e09bc282833914e2285c51f8a6d14ea0d7428d85ed19e2346a28dc14906ba000219cc1ff04020ce42898ab3144e292c552835d0d360524707862a867307fc026820105860afc137851b0c06098450a8a470b0a29141ae850508ce11b41fb84170672199c659859b14920f8c68e8a428c07141410081ff08ce11b40fa86290c560d0c13b86690b0a0fdc20b8a1b1542291450e8603029228cc285836907ca2a3a50dc1ff0672284c1ae8a471f6e180c1f28a36942707fc5108a15069e180c50d83e514253f3e2bb899094572a741a88a2a9f9b289c552835115313f2e50b8a6d06a229aa54fcfcb143e2a7c1a88a929f973f2c50d835b151d3f2e1a6836714393f262cd8ac68d1338c43448fc79f8e06fc0dc88e69f8f24b40e288a09f8b2a342ca8ac8881b10340274fc3879e0cba7e0c58314e93efe2ca8aa49f7b16542c98a7c9f7716ac2d481d90632140c2704abf8b2a2afa7dcc5070a1229b27dbcaa1152a0d445104cb7878e14c465b459185da11dc2c84ecb85d20c2414f822c97ff02f47654beb85b614cc65b4b15836600c2586c2851dbd2c165828b0d17d60d5c5ff4b0d86b60db45f14b05962a2c341a98b049f6b02ac1d14dfd85da37f47624f479e8e36ba7d9cc951b5d3ec624083ea88d711ac22e83ea9f5f10cc2544c47890210e46234fad88fe12846568c609df71a3c3048c411baa387c04a8efa9e0b08cc782459185a2129471e868f0d2e31042f48e990b220c1a6bac239052635d27d5ccf51d313ea616885331b323b427d3c5551f4b1a943484fa3860e337c2544fa184fa0c127cfc49b0ba11446288833e9f3b12a466f8d689f37334c2544ca78aee0b2c6538d689f330b2c1458dbe9f2f10942d24d05841a34146c04f95884a129231ec0bd0c793e4e16a81929f230be40d54f8f8aee101a7c6c2f71c79399e0828e669c13123470446cb808e1b2a7bfc1bf1efd3a4614b8e909d0f03cc7434e6f88ee39ba729c4811ca5359e1798d66996f11dc65b4f8b85e6262a7c4cf890e26071c3704f89837a070436d4cd599aa12927c3c1c10e913e165798361161d3d5e16c81949eab3d547ab4f83801e001c0574f818b0209d2693c0f11a4d09561f18254994332844984f7f85d638fa67bc2eb19ed3da67b38af31ed22c3a7bec2e10b793d1e7a386d29ef70ae415782529ef30bb46714f778952337c14d4f75892616f27b9c44907053dc61768cd683430b7c0d040f987b203e27b7c369178d0b1e0c382c6883f0c7c26e84d30b06107a7b6c2cf03293d9e7b38bcd06a22f927b5cf6715e63da61a78afe9ecf0d741b48bc09d8b0b447624d2787b6349a7b2c42f0e513d8e21788bc9d670b847594f61987e3b427afc57911b5394616c8e509ebb07640ed820a9eb70414788423b885e27da054c0a9003d03e611d80f89a4f08ec6934f419e8206f40e1842511c93d067a081c9084a227a7acc47708f211d44794f578e8a06f43904f55838607243874e75806e39d27a9c6091c0d38ce5ee8bf906ba2c1a710ce331c42238a719c1c303922272718ce331c6238cc41681c7113138ce0e58e329c6307047184f51859e0b3416888b4844b08940d34f4f824a110c20b4f4d88ee11d449d4f4b859a0b443c04f4988ee11d45004f478ce2129a7a2cc69053534b60558d2c8c230bac253861103513d0e1748ccf1da2242a7a0c42512553cfe1758642802b003c00a4f3d878a03a263ece0718fa3b426dfc2ed1b7d16266e485891b013b867708ca89db33b643684f3b9b0232546f04ef58ace3bd278ac2331e293ce628085728c1b12343064f37898e301279ac48d07d93cce2458cb49e63122c1f54f2f85961962796c2cd19153c7e24880fb1e3d3cae32c8d449e5331a467c4c4b9a961692115cc4b04553c9e2ca85529927324c6c04f25859630d2791c4990be508be16982150492090411745af8a6616ba790c2cb049531ae2998c6a9e3f02b40cd4f1d930e09f44c94f1b85960c2278cc2d10b65157e28b855e9e2f15dc60c4f15841a0b4c15645af8ace16ba764c2f91d92361a789cc410b5e087e65782ad048e087a507ce71141e14d44bd4e718a6239c2735c2891cd6060a788c449184d3c3e13f826c9e1b31f46b44efd9e1a3bf44e24f0d85160a044ee4f0b89aa136c2a24f09859e0c22653cca70c9d3c1e16b8de09a5f0a2469781829a070aa41188d029e0b04543254d6985da35a2781c4990d3d3c0628884e09dff0c9c22483849dfb0a144dd41b785f606da0fbc1f7041535a614583068d830bbc6b446b38d820a343594d0384e207c4114421d8552090410e464b85e6340a117c64b0d8e16ba115c22f054a08aa64bcc9719013bee29483a29df332ec2358cea9cbb0bc472e4ef7898a15ca77ac47f1b0516d623f82dd0b6a3752779c46507413bc618f831907d527be2bc89ee9ddf15dc776cc370b7d3b1e763864e9dd70bb42e24ee9859a087a773c2cd044531662c28bbc83d707ac62c4ee585f2069a771c2e10ae2122c2de4ea189120e9c23583f2994f0bb46534e7d9dc639f47504ee39cfa2772770c44f08093b7e17383029dbb0b4461a4edb88760f5c65dc32719753b66352855289fb13f429e4ed787ae10ec244832707d504c6098812d003d33362448ccc9d733ae40f34ed58cfe1002769cec30c9d) (ReplayFast.packedGroup 6 0x2e42162c4d909a615145314255830a1ca41e884690a81075e18d8319058a09540eb8a5914a20d2c04b42558636294c1a781d514b9075e0eb831d063e0c8c12a84ad096611c212ac31b03aa0952191c31d063e12bc25a847083af0b1418d8b7103ae0d3404b8b82858b107418d8319149e2d9c5ae8a4d06a6101c5b0408986460c6418d8b5d01120b140ea8b6306ba2b740688b5e8647022416281d506460d3c1a88ae301a22dd2191c089058a075418d8b6916da0da40688ade858b0224162830f86360c641878b5d06aa2d8a187c34b06c22db2162c1d50111075e18d831916ce0d2c5b841d58692134c265852282270da475540e39942381a04fc1d503ae0ab204bc46714aa295c2038b7a81130c8c044844508dd0226016801d0026003400c809709121fd419c80890d9a00b46c0878a812f00b4191846d012e1b3421d8112812f0c6418f84e2805f004c18c8081189d00b6192847f094e00bc01683190d1e18246208c6d1baa318470f80e1012a158422f402f867200bc34780898c1231046ea83931c3d00be192847f094d00b6192847f094e1b5c19c832506460c3c18c868d0d1e19d433d8609188231b46ea8c611c3e00bc01684ed058a19743308421089210ec2fc85630df61fcc0718097013e021404483ae86730c9420e85ad0b920ce220ec41d06720c6425784b5149e293463b441d86322d7a192c32309ee0f0419283b50839101e25984ad18ed0c9627283c10876111419286cd0227339c4004097812e14b42ea85d702260cdc2bd840689ef1114272441d8ff2122420e44e985da0c1a272c3b506320c6c230c08106f90c9616e860918823a7c6ea42c58c123104162432389ca1fac230847f06461a3c25383b5064a0ee43f144e389c60faa272c46108df0c6418f848108de138e1f684cf8ac20384740446f86320c7c7d84461884211843f182dd1bc21b142f38e070ee111b618c831f0c1231046368c6101c215841f94467896e2994237446188da0ed4230846f08ce1faa237c4b7095612c45338c7688c30ed4230846f0fd612dc532446f88fe0c6418f84a51f5a1a3c2b0860918da03841f9446d88fe0c6420e84830fd63bec2524467863212a47d6868f0ac218246208c6d1baa387c070809508bf14a4750441d863a0c6469f83a10a520f8e04a8e8a86730c645b34325863a0c6418f848907d60e7c1d085610a5202542da43239882182418c82c598c2398c636426b898a133c29f406580820dbc033404380860192130c5711ae9096e16d853308ee16ca016c4e90059095612a8b7d16e60d545b5425584aa2dd41ac8b6884ab0dac1a98b6c849f120425c41fb9c5a389a016c02d064507b61f28254804707ec0fe802282a713941b48d1e8047008c1008338827f15dc564406999f621ac1428874809b382c4eb8281137d008e09f804d004607fc2ca8a270b3e166c50f8a25081e1574511402380d204fc02685a90b4e07642cf85950b3607b42808f39049e3af412d802304c20da468f865d0cc618942fa8153081e16142c0825d0a0a145c7588a6c82a729d451c804502a61072130c5ab08de0b14233845f15322a3c18d855e84b713942718261152d008e1ae8047009a01a409f859f0b2a166c0f685a90b4e3ce4127825b145e29ac01181530d39096e1ae80471d7a096c2838fc5153a28ec20783250b09096e2d385ca83db16a45568ac7081e199455d4069827e07b413583e300d2167c2cd8aac80d30fa4034859f14dd01a6236835d008e3eec282859f0b2a28d4557802300d2096c2f6446d82be054c51a43e39f7604fc236851307c6166c55d446d827e1654236426b827e09ac1f181ff0b362892135c1ff0b3e287a0f6c13f1f7607b455185131f7d07b67dd8503063216ac23782c508ce117c0ec855f0a2a2afa09fc13f040229fa09fc13f14ee3eec1308a810a9e2a0c5468a7b0a262a242d38e371f7904fe09f8a79040229fc0ff8a190d9629f42d382611502153c5468e3714f504fe2d585a903b20c6c09f8a7f09ee3c0209fc04d027e2a2418d81ed0a2a2a0a0f6c5ab0b52076427081ed09f904fe2d484130a2e1602026c2bf058609bc026813f151216a464f8a82827f07fc0268a1914d20114520820114fe0adc161826b0c5609dc09f837106d229f453b83e504aa00fa09fc58d150a35b45188023027d13f62d485a70b1a3ce4542432387260c8a026c201009a0ce62d385cb156d01362ca804c84c316ac2d384fc809b080416182bf04de07fc2d4804d04c2183c5134261863616ac23785a9058a119c22f81d904c229c451f8a750086052428b855f1f76162c2808a6b081629cc20e8a6f067217ba130c04504c2145c5598a4b0d3605243158277083a2a640008371155e11b61f18fc8883b0da469c4261808a0c6c2d585a903b23eec270850104c23f242c5840b0b52119c23685830831098613085a9148e2acc54a8ab10292162c0138069081617bc555833999661072130c5a904c22acc54a858b06ce102c55542618b520dc41b48a99198e2a4a026c20105860afc13781ff0b520ce47dd804d1f9a3f2c7db8a9f0b163ee41fb826106ba0da4547426183fe284c50e404d809a16a41308583144d098628582610a35142e2d485831495098613081490a161a1434d8aa08a1716a4314862b068609dc285806907ee009c2c58a988a37)))) (q (q (ReplayFast.packedGroup 6 0x79c1f38c74805b1ca401687ee88c3118427287128c073e9c254434f86360c645e58be3069e300a2fcc31b06322974527834f14a5020e18d831901060df22fac2d11bc117b67bf8c3f1c19179e0888806861f0c3c18d831916be2da41a78b748baf1c3404486da872f175c1cb86f28baf072c7c345b58b6a1f520eac31903aa2d9a2dac3330f8d166e1ae8af08b170ccc1d6454598ea0f9c5c1453b8516159c2ba8faa8a5b337c18345159ea61a3a281c1cb03921b6a192c3250e2513f6250841f9aae1a3a192c0890ec105ce23c84750e5503a626584dd1aa215ca006c7db0a2a1e94074800d1aa207ea006c5150f4a05cc406853b05da003407481c518c21c1c35d83a9186e166a0b9c5150f4a03a42c58737038a16a438340199a5a1512006c5150f4a140c26984dd0ac2003440682e1064a00641d485810ba220042dc857708b22d1c62e817287530c6c24c812519ca107a192c5150f4a03a40fd875b1b1e14b2006c31b0632003400c8325089201fc1c0432580321fac1d483250ff10ea62b080190efe0b4428a87a512621b1c2f484fc864b1dfc16885150f4a0ea439b847f077e18ba00cc5150f4a0c94074400d8a2a1e94074800d00320c9638381c50a75006628a87a50ac2134c2658e6d0a4500362d68325001a007400c80130fea11ec16885610a2a1e9407485b30d8e17a42c58737038a1c1c27ec4fd0f760b9c14283048b1714542c5452d9c561c1a28ac5b5101a159c28a87370b6a203423f850305163bd41518c7a8a2b172438380ff0a2a14b22e4c28905da3cbc2e245b5851616d4655809505c6124c28184d909960074009800d003202ac3bf87f50a7e14d431885bc8b6b03a47168e2903f60b2c14585b5093236fc40045b58b4e122c63b45ab8326182432884e88b530414285459b9b0e20022c5cd510f49161e145856705a232a46c186c7054639922b1c57504e503a63ed80e909b2134c26584dd059a39ca18ec3bb1aa503a63ed80e90e6e0c743d28563101a161c36385e90536390475d45879bc21fe42bdc0ab0341158e07487370926319475d829b0743117c327431d89b2134c26584dd1ce61f6c145829b0ca23104074873709b2132c2d7880d0ba2319c6ca853e81d31f6c16784d909a6132c26e831d01d239ca18ec30905d21e2a074c7db059e140c18e83190ca2195430486a5032606447038473012a1fe41d383a10a520ed470b80e90fd5157e76186ba8abb31a4706454d85c615ca29dcd510e6d140e281870701c214ec39b80e70f4a142c40680890e6e1c1c0e287da8a77038418f8319091a0fcc26584dd1aa214ea2a2c53f18cd14ee63a85728a5b0c6418f8f348a3712341f945158fb6108463a8513101a1fe423d85150f760a146a887a50ace15e47d5451598ea35443ed880d099613743d285730516159c14a85d31775144e2488df88a170c6418f857109160fca281c4dd0996134c281831b089210f43f58523100214842c0857706662fc2281c5130a16140a289c0e10a01142e07084cb09ba0c641f882970ae5141e24c8f4e8a0b0fc428085728a07075c3f580e1184d140618c831f09160fb21efc5a7030a124c63b41738b4e1eec269831d09ba0c6418f848b07d610f408283df02e620042c387a50afa0a0454344fd84720a4c6ad873706320c7c044810507e607ec22c8c5c89ef1a643df44ed8772065a272c4610e92071437041d586362dc40ea834f170d11be7038cb109510af617b8cd48413139463b8ef10412299418c8a9b06362a9c0c2818709a6132c237844500620d3c2918ab48413139463b8319063e0fcc18c8a9b06362a9c15e817102d228a4532844906a22c5209fc5a709a6137410484ed0872160409f87e684130c6c5548319153a0d3c5158209156d13b637b87ef0e521fac0e3808889cb1364269854d1589138e0868575083512ce66984a088c3118437981b90e4911860df81bb0db50c8e19184d309960c6c18c84610a450dee24285a7063a0c7c1bd44af837e391a256c3d10a4511861e8846088db0b446f084678d76117e61b8eea86f7061c256432386360c6419183d106f50c8e0eb84d909a60c7418f845f0b4e12142a28467064600c471784ac86472e44530832288cf075c26c84d30a8a33fc018839306722de222fc1d70f8e1fbc63c85cb097e0ed41e78cdd0fc5075e23384af03ae117c103846c895f117c1af8365069a075c18d820701a22f7a236c31b063211b45e1836b177d11b61ac83531791117e0eb8207063211b422f81d6895b125c238446f9f1233f2236c31b06322f041a484d30996119c5ee83610a462f92233c0d103ad117e068845f178e0d3c5fc445f86aa0d2c5e641d786320c6c0eb81d5083b3d9c1ad837106ce2f0a1d7c34d06b22bd2192c7f90a622032162c319063e3cc20ebc31906360d2426984cb03ae3dac2918b0e83af132c269834906360b141a681d6858b132c269834906322bcc18d8aef06b2148c57a425586ca2c020ebc3650a462c02017c0890b5a13642658325005e120c243853b0e5614c41dd8b76805f02240eb8255064a0b1422283250112075c12a82c50972125401742c583ae13642698729090e0e4c162854516f10e4e26c84d3063615145b742c583ae0c7418f8393058a11c21c9c49706731d341d58c3a864b075c044825509b2134c16283230a8a) (q (ReplayFast.packedGroup 6 0x3e02282c7670ace1e02281c2331e1d14061dd8d7889ef15c469844e9875e2bba272ce1b034d12c600780070961138e1998be88637125c18d44e185d231f21d8c3330761137608884270449136623a81c305d614dc1cb44d38d2e17a476844cb987e33a2258c497058203040d844ab817a190a230c4270949101e761868c87bf109c72243a985da07141478d87185e0c921cbc2d11b320c221c9c2cf0b550e2e61e8c28870306fc2f6437b8ace0a2c7d54027804e0d8c0228d3486f331241bbc2af033d0d3e02d8340867301046994323874600fc5ca432198da18046ea431f892a346218dc483079e12f218cc11d024e020a161c1c304490236292808d071500360068e748263003409842c1801a1ae215bc00d1c99075e0068dda8317003465e4173801a15b20a9c00d197d03a6006818a81bb0034270401f801a007a06dc02901aa17da02bc05706ed02a606d80dd055e0c2a051c3d708720faa044c2c105660942009c0131c2a22cc0dd89088107003405180a880cf00340538694805b009c19080668047388449c8e3511e1007629a88b28027004c0de81c31155004e44881c91201003615b800d0112008c009831b0632020c0a9802d0842075c3a680e90c0e183400e8f650a0a0384615402d858605cc00ec15301060adc006801d00260c64306843d020a075c280802c8587008c15b800d003a36bc369867104130f0425441738aea082404185790f6605cc3c742739b0230e4674420982a60c6c009812b087a106a0b9c2b7001a008c00e82cb0671054e04182b7001a022400e80230026054c3a68755085e329c2c887410b521d820a9c02305da0adc006801d02e636bc6b186cf0da619f43388153041238f4254844f07561002104c2b7084a00320a9c2b7001a008c04182ed003a1f9c21781531c7905ce04185770fce0adc006842f004600740a984a50d2e17a4307877682a70adc006801308f211d439888ed0fe5020e0a98173002608241e68082841311240094173856e00340098319063e38240b9415380460adc006801d02a60ed47b8415380460bb415b800d003a004c041842119a9022600980890cc20032044c023003a082404482cf08f20b0c00984a50d1a1a5c61b85e9064613dc0a98daf1ad20bec091827b0aea09cc3d44323804608241618479003a129434786091856038416780130a02142c224843d06461f9c3d08339877a3e72191c02304120b0c23c801d061f1294162c68d186e36c2104c2c30412061c00e80230026164439d85a7091631dc24c8731194e16a438e42c385860824009831b063e10947b285070e610b0e21081d7030e0074011818d059e022421282c30b4e122c162850118ee15c407084990f423c3461542c3803a004c18d831f100e141c01641fb894a1a5c2f48f08803b082415b801d0046004c269831b09ba00340fd81c907521ca439885d10b0215dc31442b78646111c009401d8046004c18d831f003a00340fd81c90a0e1cc400e80130892003475685d1084a305a011c013056e0b0c18d831f0046141c3ea801d001a134c26e85810ba2109478b42c38026112415b40238e9235643a482f9056e004c03f831b06320b0c221837d07020ed41e6851d0b8a1f3436886a500461542161c2b7003a1f5400682b700260c6418f84251c121c940fd8e44856f004c3e381d7056e111c00642b78f8e075c00984d30636137424d843d0faa16042bb85b50ba22fda104cd510026132c26e819d0a9a146a0eac433051e054e23c84a519be0c9209fcced0d1d025e165809681d330f461b8c2909c636ba04bc289060d011e1e4802f89663602011c5350edd004e02381d5001a004c3e386f7004600c40e2849706f61ca424380e90b960822011c323005e025c3f7837b06720e4a009c1d5001a0c8c26980470996148c18d8319002617e41878a5b096212ac63b401383aa003419180130b4e0dec2308185080e054a009c1d5001a0c8c26980470996148c2e5801309560efc1a74013864610e40098481099613741048c7701d215cc32e82c3056e008c09f825083ab011c26584dd09360de40eb844d03aa0e5c2818499091a35442e883df0ae608220eac5d103a90de602387c70dee072c21984d906f21ca423c8e01094a1e6434786091856038428544d989363ab41ffc5d317210de626c84cb19560b8c63a84930156199c29f8b7f07ce16f2192c2cf09d1054e191837b09ca1182023c0811d5a011c00e800d02a60de45db85031aa20c921bcc01d0ba10c96192828f051a1e52192c6f305161ba20a9c01d1d5a17445c8401d888a0c8a009c01d0026061c0c2813708c2175c01783250bce28f2023c70d008e17441bd85ca808f0ffc1a4870706f23ab418d8319183a2c945fa8bd9008e009c03385ef1966054a383c31b06321c1a386c31b06321c4c3868ead072e2e42389c31b06323e7c386c00d07a21c1e102837e87ff08141ff45038a061c940e386f28df71094250466b85f238fc213866a8dc30bdc66b46db89661a6236bc6711f5d1b2e2508cd319cd141626584dd0632141234ecb2716a6086c5c4469b85ee3412342cca9084a35ca334c4770bc216ca333c7710a6a1f8a332c5351c71198e1aa836f15dd198622383228cbb0f9c1914631877638e2315cc951261146e18c831f01fe146a314c33317ed183e1758ed089cb) (ReplayFast.packedGroup 6 0x18dc52f82e5045a1e14030c0610cba191a043c215010e01b630f8cee80c307645a9802506e62e4411180450c6e0b9415782a9053a0c2432a86a500c22ccc11680c50eca2c9c10d81e90aa6186c31281f280c307645a98b910446136c266800b002e0184013cb27019e2de4036853f015e2e242498c750b7a0fa45b2838f004d01b60678b7904460e341ce802716ca01b42ae4061816201845c881d916a6088c04a80d3076a07e2111c4eb09de088c5c44227842a089c3b241f983b22d4c0128b9103d207e42ab41e9831207a45c48247044716dc5c641f98a12012c30d86230c4a09dc0fa8d3704d2099c1a4835d171e2d240fc8b6e80cb011431b8b9114be07645a982e5055e136c266876b044616dc29f8b8d09de09245ac820504061e145c28ae5041a0094323824700ca2de41e685210f8501960ec8b5303d2081410186230f0a2e14572827700ca08b21cec38d019a0e74572802716c9088e3b581d906e62e2434e852f0a6a033c06280cd16f215745998ae5004e2d94036c06d04330eac5b7404583b20dcc17282af09aa18b432786a10a860864184876b008a14a429785350d3a1f2406780cd091e2de42ae8ae50b7a009c279832716c9011652f81d916a62e445c48553044615542db809500560ed45c6824916b2080c57280d3008a0dbc05886828493077c0ec827b0492094c3c8421983b22d4c26d84cd0bda1dac16c82190e421c1c5c445ed89b613340ef81d90cba0a6c1668661195631d4696827b04a6033c1f4853f0ee62de45b2838f1711150e327829f06121dac106878486e7136c26a81db0a8e2d5212fc4db09aa137c12f854706e6150c2e882fb0b0617b40e48d4f0f6d0dce12f865d05ca12141b981bb0e2a377c38c465d859a0b3c38a43738cba1c3c26d84d50a8e133400884df002e09d417e807d052a3d7428e852307a237dc2c083731972030c2bb8bf316720eac64e465d85ca0bec32c83fb1915196626a84cd03b6076403e85ff0a46082c13d8c8a8bff0f442258cfe84bf1e143b5820d0e420b6412f87450f0a0b946ee425f8e4205fc3c282e509b613540ed80110036137c17d85470b061eb47578579173a1b3461282ad0ba2097c1198267176a1e445a88203052e04e459186ef02b610e460a42758bfe09d438781bf0db117fe70c872082bb1c0c0ae86ee8bdb137c26a858309b6151c6a7871e8033136c26680188b570a142d58c548a97152c6f345e784fa08cc79045b584f60a6a2d4c24d053115765c48b790a9e2e1221bc3bb1949106e167847d03250fee14782850dd50fc614582850f19015e13c80568727083435e8c6e84eb07140dd86dc84af3d146374251879e16a202bc00300ae0bb426f84d50b02076c0ef825704f60a2c13a8271021a16d415782fb04a21cfc3ce81bb1b0e30e4772425183be0764128425785da095c40183a91b0e1c2436a8d6f0bd21d7418fc1bb0649095e17682cf03b211fc18f83730de60e4c2b0856701c21e74148825686e707140dd86fd1ade1d4218fc2cf1b7d015e001805705da0dcc192864f186e0c7a1b9c2850f7a1ed42bb8dfc80af015c17f8003050a0c7c3de86cd188217b470f405785da015c18fcd870d321ed202bc2ed00060b3c32c40038e720b4400186d9051e015c6df872c80af015c13cc5cb1b9d059e0df8e7a80af1ce400186d90e061974399400384f21c7c02b85790005015e13c84d509be160a001c37300ae09e438f82850e720b9c09e81d902ce08fc21e8105175e095c5a08561000617fc340831f08ee31ea18fc3f709aa004439984371a520c7a0b3c4cd09be15cc38d85e71771015e39c82790e3e0a1402b81670e590dce13c871f0e5a0a1439c816785a236fa02bc73905a209e438f82e7050a015c08681250e1e0dcc399816702da1334005848107ae14341f683d11f850dce7aa84e480af1ce413c83fb0e6611dc1b9871f0aba1584082843d09aa106c1f8805702ed157623b828505ce31ea1fdc49504f2135426f85830d3d0dce13c871f050a1ce4173871b0bce31ea13cc739099a137c13c872d02560fec38782eb0aba15cc38d828b0bce14ec3998c7b088212542398d7f01460dcc6fb455d83b6077c0ec82931d520abc128c10504a114ee23b81c305a20a2c2ae8ca887f709e4672872c84f31ce40ed81df07f61c3c71d8d6f02460bec149873304f21c6c23b84250a750fee14a83fa8e1b32b47ca43fb85d60fdc39c8507021a0fec39981c308ee109411243fb87ee1354266801109be1c342b9871b0516179c2238bad19722e841fd858117711c361fb84d503b6137c0ef81d9020a0944157858104e117b62f687688e07057436c81c90e051c1e696853e8def11dc74c46f39d820c1a20dc4d509be160c20d46e9821a100a35ccc411be91a56219866788ee1292330c2cb059a1d9a32ec4330b2118a61688cb68c0302f46eb45f78bee1e0429887728bf30f442a045f78a6614d43fd45ed8a661ef22f3c5670e71175e40485330ef5150e7aa87570e6505760ae81cb038e1c820aec733038a1f5a0a7c14f02a2056c0ae8ace829f150c575814f15a1150e2a1814d167d16d60ed80110036077c09b8ecf027116ae6178cf88b53120c6bb456d877e24d21b9c4d500220dca281c57f0a05153616a81c51a5d146e1e584be8a1706142d382e3190d141e26a81db09be))) (q (ReplayFast.packedGroup 6 0x960c880250842100c37a844107e21f92012c17f032215743f08317062a36a424a87e50a0a329c01285dd0dea1e5c3d8847f048e1fb22ddc3bf0a470c4c18a8522867f0cfc1a084c5000e0cba2dac32f014516be2fd86571d89084e20b85170425150e18b83150a85160637a8e030f2d009612e80248ae714a42b082a2880710840c884030ad310e43f24403880633647bf455d85da14fe18983150776357c2e2450b8c9a1aa2235c2d11e7506461e8850b0321102621083f0832314fc1e8855b03220bb43a983f1081211ac210810d0dbe12fc03f85cb02f60c3413d8711059e36da2adc43f0722340425f446b885a0fc2204cd870cfe10221f8c2ed07e100962c2802487e30c5c18985771daa361a1f1c32707e2158472d846b0a520f8c6754547877635522a1cd491b011506498853707331b0c33783988a7f06443a3853d87a2142e24b8540834b125c24384bc832313542428313062a0f4429e819107221f4c6d186cf0da219f42f28409034a0eca0c8c4d50a7a142c1e884451b4630ec74686cd01620434304853f0de201fc26680d302ee1db404a80e105b2064229fc4d50a7a0f442428ec907221f4a29ec3d109aa142c2428313062a368c36786d10cfa17941d9853d037606941c884b108130c5c1898577081114f626a848507a20e44746810d1b461b542f4860f0a16111429e807f0b6a05ea29ec6d50bd21b4c30b82f90a7a365437285070e2d14f637c8e3f0fe1142e18983150a15148e6af8eea8a170eec6af8da28a0f0a3c19245059efe10b4309867d080513f61688e0c89f3121c25c44f78906330a279c07f02ed137e0c08317062a19242ee86bb0d9a3a642c78e4889b70f4428644d587a2111468444cd8f96365439144b18fe236543974403862e0c4c088840288d312646bf43fb88663dda1f8c4891d02318407086c51d461afa1d7c5570d92368a18cc285050e0a0442e42fd85a231fc74c42c1890a16f215bc06719a2024a13ac0ef00cd09be24b8131036509a6166830484bf11dc33c425385da0b442c88477060e165c2ce8d4d1b5d089e091888302ea02fc060815c81530614054847083bf056c57641db86de000206ec4f90a4a0372001c00309610766001831880cf000c03340838006020a006c003001904c6001813083af000c16041b78006089a0c5c003056d05ce00181d682bb000c0c54153800605ca09bc00302a503a600180e881bb000c06e401f8006007a061c19903360abc22c81b280af0b2c7bc402788ee10bc1de84fc804b15f41bb401b8866338200cc0b11035005e04a8ef88023132c667400b8a660f0423b8c448007002c78584db099a137c0ec80110b963d2c29e8b9b186a30842fb80031a5a02ac16f8b310ae6086c2828c228007015c00181c90bad0046785800b05da3bac36a85e9002e006c13d8f0b1586169c26a81db09be077c5c8801904be321c17083f1002209bc1388d2102b9006e1828bb70cc23ae432e401780163c2c26d84cd002e0b24330865d059a009c65586e31a5a033c147853f0ee63acc1dd8ba4802f174424285a700163bac36a85e905da13540ed81df03b230d4182827b00220fec1f8807d0cb20b84129820b05fa321c279802508d2112c25c401189aa076c26f81df0022097c13782710b0204d409582748023121426a84cd03b6004400d81d91956142c17180cd019e0bec10585230722067409b850680173c2c00585cb0fba136c266876b0a7a0eba005c00b05920b8417187910ed61c840bf87851b02083436886d31ace18ec33887ad0a5a3afc3a280b1036e220c0da82688017169c7858011002e002c6438187018613da005c2e50b8a1b4431d800b0e8a1e143b5852d817a13be1068ebe8017002c26a84df05f6160c3d685790ed6097c69684ef0f9214d460f44f7830e28b43a280bd0f09006617180188007000c39044ef89b6133429f42698e421bbc3e882690fad13ae16d89310a6e35aa269c57906ed12b62bb837687bf35346d543cb85b618ba1d7c53318410e7e1458c7a873b0b341cdc2851b690e4621f8d12871f15dc6c3842d18950dde2a48b8e86e711dc2b38cf519510d861e5839e85470b8c7ba4265836206bc22c8376827300240038138823303541328141023109fe16d8f450b65050e16781c30c9e194461e86091852050c0c9427789a612a2134c1c707bd099e21e84f684c30d6c1d7411386c2044a124c27f1e09028e24080a2848f0b84130408d8736023210fc2d3043d08be10d822e844f169c2dd42238546340a10ec1c30c21085e0e18f3e842b0b4c2d74207838a39aa0fcc2871a8507ce14e821c83d70bdc62641e9852e07aa043cda50c9d01b60e5806585da0e8404b40618a5a1292022ce770d1900ae1e78dfa804f3d2c32e8d8f0cc1009626a84cd0959002e26d84d50a8e2e440058ae5019a2c9c0688b79004a0324599808503b22d4c01583730446011452f85ad05ca089c01385b7171a018410b864703d2156c12386210d5615a2030c02b00d9009e103855c804b136c26681f880172e440ec8b5304460dcc15784db099a002c00b8025004e025465580610ed6019416c872080c30254655837303b22d4c0128227008a297c1728060804b07645a980251722088c26d84cd1666032c0628b79164e07cc04381f9871a0e4429f8b8883e72ccc0628cab008a) (q (ReplayFast.packedGroup 6 0x10d43f480ad0622137c23d832716cd02b601285d0814b025c0128037084215d42bc8f23026a1ee2029cf1f014a02b40eb805286170c3439a4097812e148a056c0a5015a007a155c0671955025e2468097006e1084155830b085e10cc3f6870b01fe36e43fe84750fbe3a1430683d7062e0c546a887a7056a2cec1458d110ebe06040e184571c190c2e1868037086610bc04b82ab08421bd418586df021231d2185cda307821b442f2865885570aac2198425061a1bfa155c425100909fe299827e812f00dc04b82aa85fb06746cf82b1055e029c050862285571094155419f8a2602ac2488f1f01de067a155c4330dfe0aac2824097812e11dc18b8315033a367c74282af059202542b0885f0b621aec32481810156160215fc27d05f9092e0378176812f00dc2198096821312641eb80f70212066c0488173003e0cf4234419b89320f5c2468185036231241bc8173057e34aa0cbc0b10187083440d4097806e025c37c80c30dca14dc2ae40c3812e0ee437c40979a5a0abc3788097093e030c36f84991d4e0fc462440c388ee0c5c18a81810b5d025e3788477062e0c5404b86df0302070c3248c52812f1bc41768d2d055e0c5424c8c490162355201bc5bb0c5e00dc04b819704960fcc06186e507e6144c06184ed0df1030e2898477062e0c54061819b0302184c32486bb033a0b242d9876d0a6e1f2a0cdc5130335030e092885f10fe030c15c82af06150fce205803d091a03dc07f83f28817123430680f702120fce37886130dbe0f7624c861f036219e41bc42a1891a0f5c33f424b88ee19740cb824b039635443a3879319ca097c3d7424b891a11dc32e8197062e0c5468b82a10cd216443a3849904961f2c055853f06f1092e29b876c832f092c0cb87f0872b107c25241978772065c3ba42ab88ee367c04a85410ee9092e23b88ed0dfe34b43e982df039617ec3cf40978b7618bc01b8097100a0f7437f84b1077231d4070810b04961e7a13bcf9b1b45025e1ee80370c5e025c3ef870b039609dc3fe8475081509de0e582ed04ee042c03287a684ef12440e58db90f061fb41de8276812f0f7401b862f07e60aac6ca82ed06220c5c18a84cd012e11d4250868d0d1e192433683950a520a8c1f483e71521025e37c81cb09521a5c0b085e9012e1e6a266c3b90df2072c0b080650f35102e14785f685570f741f980e1006e18bc378840b0f960ee40b0879304970a3423a8311062e0c54250868d0d1e1924320866d05420aac1ca85730495102e1c684cc87e731d431743dd87ba18bc07f8c750fbd0f7631785bb07ba102c07f8c7507e50f7601b862f0b76070c1ee840b861a20121eec399061a1d7a1ccc12510be21fc15c82af0732030c185c30b014e116c06f861e873303ec077861e806f18bc2dd80250ffe00dc1ee87050fb20094186880b11da1fdc23d8d9f004a0254345839887bb00943ec80250816202c1ee878905a236d2205c025195637943ec81bf0eb2028424c8173018a06c21eec025050606fc3dc8ce50eb100de01287ff07ba00dc01281610c4a1f621eec0250ffe0f7438283f3804a10f475243dd806e009414787d8806f009401b87590fb20f74405808709f90f7601287d902c20dd63d181a18596320a0b0c3d7091a1a042b88ee3021606841ba83f2806f00943ec803719560bb434180e10932009440582d1060e193c3298c370c0a042c07f87a30e0a058408683dd15d217ca1eec02510160c441f383e50b9a159c5ed4037804a1a0c67287b906220c4c2058b6b16c2009467287b9006e12642bc83770a2e0fa4209858303620f7430f440b87ca0c441898b5d0816134a345c5370ef91a0e01287d9004a31d42e6868b0d061c12345c43d17051a0e246813d16b6339472c82988d03124c1eb8571021619fe21d83ee8cf302840b9419b891a11dc0cd80950b01198609a812b0dbd197618b83150302070468b465986260c541d6464d9e5224c207ac3db025e03d441a462f804a1cd4291c5230e45184e23b86128c4b0a2c3d1439986220c541cc8f1888f7009423b847b0fed049e08e812700cd188e743861f03ae06ba132c61f04c9150618883150a81160618883150e7a15043a7419f833e0abc30f81af06f204842c081d68c3f030430f46219106186c30fc0bf003d014e02981ae856f186c17d848d035e3124096846500ce0adc2f6461b81821a2a309c317062a06040e18d168bef0c5c18a84a50bee1a3415086488ac709ec2b145238782148a308c4770e1a32a22fdc2cb051217de18b831500c20a9c68b41918aee06422f6c1371a45160623282b68a7f03041f844cd899a1f7a0c8c28d0b4500960128191062e0c4c29f85770f8a10a42c045d78a4216822ddc577062e0c4c2c0c4010cfa1b3c2df453f8a7e00943e94569879e33fa29fc439092a009429f8da90f9514fe01285690e8e33943d782f30a7d15a6012849505f236a429f87ca8a17142c2a8455d86220c5423d8d97126100962dd80248a0b23b43f84403879e14321f8c0bf026e144a012c1910aba1f840128569006100960c8855d0fc2009439384030322125c24a874b0fca14146538580804b06442ae87e1004a1b341f88da9092e12543a587e505d6361a1f8c421004a19440c883f10a0e1f9422086f4804b06442ae87e1004a1d2c2b4c497080736a421083f10ad1) (ReplayFast.packedGroup 6 0x392c36a401b88ee006a0b0c477036d006e168801a800b0f04002415388f20b3c030411985060aea063c433057902a643a81c711c102662198cd480af0b840a985b8800b031c0cd848d000a17ac1f64005800a128c2464005800a12340cd80c710a611d402b8161109500a623c8475117d00161fb80c70336123405483f305d6214c373881308ea3d1c253821d0d1a1a3c34b8c3d0c1217a40d38c2b1eda0c7c06a8049023200a404c8004815312340cd80a9018e0fcc413448d8336031c054899912220b7e23a8e128337066c06383f30152031c16f847504e624a216fc0c70dc1066e0cd80a9018e09cc2838830826b0a0c13240a9826a02a4063848d098226ac42982ed05bd130620384a708ee32244ba42df85a210cc1478fa2826b0b7c09a44a3818e0fca249c2e91da104d605480c7091a124c42988bf08f20bb4253854d0d1a1a5c4c18c370bd204d2249c4930ae63602249c81d08f23dc2246c0a9018e141a15dc2cf1dbd02a615d8f4901510aee24d82bb0336031c249899911c611e4246449388ea02a60cd80c70866128c3468c3719ca02a2246c433080e128a0cdc84f10ee031c23a86e083330b3467c40c78332070c0e5819b018e20c4413848d106e3544412882905160992246c82705d220941668d810daa05842f48c8f1051031e0cd849b19ca0b7c07a8319053217345d3809189320f5c08380910182031c2f642df89360aee260808c833706640e581c909361a2440e8813093233940cd881684cb0b44326419b850a0ba42bc840b1b0202c436786d5036219142f4810d1921041e24684990336029c1bc40f5893203d408380a70142187c0b981b0820f126407a810704ca05cc30f82ba8333124c672819903822444494843308ea00ba0ccc877109e163c416410785be041c0cc4493893616bc0e381c10926238c4ec89290866130436d808d1e91124e2d784750b3a02a62d885c4811b12642d38c67092632ac6f2808d01520f72260c5cd09260b8c6f284c107b916be2d8849b10ee213c1c38d550b1e02c4416849918920abc2e88e4f0a5214c4799887c8577312415d85af06f1177e7a885df1679158e23a85628bef0f2437044c98992328a1fac51707e916f627d83e90b7905560aa8acd15b6055c57045f388ee11d444445eb88ee11d44d545df85ae0b5447445d986e20d945784563878e1b82022c0451859099e2458266864b041476d41b785a2018209ac2cf036e0c946d782fb026a158a0dbcb0d131d025e04b81b6899f3b5c2678eda8bab11dc23c88e88427049424c82131a2100d601a803d02ed0c662ec83190ba9176618c828f0516216a2eac869051a26ca2ddc60d1b263a122cdc5eb0226166c5df45b185ee3e2a2d7c45d0125047e094811f003d167621984b2867b0cf41be458f85ea02f42054583885e16061de84a0845708ac6c0457399a63eba2b5c2cb051636da2aec3a11c850d0e16782cb119d07962a183ec83c7078c0f284c2800b0d0c00243d98a52370a19dc3d90675150e23c847511dd15062bc89da8a4b14d42aa452388ea283228ac2d50329141e23a83ec89ef112c27b4505888e093a194c329074511ee174847a89bf31bc68586868987137c261425f84be264227ec5791f9d0c8606f801e804b00941904005804a0012276c0250ba9130e01284c280d7009403544df804a177a266c0250bb112c6058810d0d6912a66208f1919e6114c10f447b85ce2642005c2db00150f8e1da83e2862f0c5c4f8447185da006a234c579050a37fa1cfc567073d09be6378c6904d1022e17d826f01161a4a22bcad70add107e00c888288170ee46ae4409817a33a46628500854b31f429a809d1c0e0a943198ee687f70bb46188d8084ff0a3c13f43f3851e0fea1f8c2e919c50fb61e08f7087670f045f540db8c12310406d43758c9e1a3435d83070cce167437b40a585d63d8405240db804a0b7423f8c6d032a378406d433b81ee32ea18bc58509a50c5628a8e54862711e470943118a420efc2ab430b8912020c19686be806f02c443f4025804a00dc23c830b062e0c546e0868f18590c2e01b802508f205fc0e485430f0d03760e28506804b009406e87050fb200dc15ac1c5059e0a3c64140dd804a1f6401b82cf01ba0a860dd8c3481bb037413d80250fb200dc16782ed18b600943ac87d9027a0bb461b8daf1b0e15d42bc87ff0f7219847814109859e06ec64140dd804a1f6401b80dd0f721e2403e81090eb206160dd8272821300943ec812305f6217c0bd84090ffd037601287d9050a15e46d786d50bd200943ec803705da0b3c18240ad81620eca052c1bb19d1025e2928cb480a7163c2d84037812e009439a8185006e108418980ad06161d6402985a709260b8c0f38c670cb606742b587a30e0a0a3421684350ffe1fa41eb849908e2037419d8469174604d414c4053812e0094405830b0eb21cd401b8421014a1ffc2bb842d0e0a067407f82b1055e0b7c6cf87d91d0e1df43d18daf00a6159c36687f718823712052c097004a0c2c3ac80ad0e6a00dc21080a50fb20e643828435051e1fa41cc83d7091a35440848ce505420fb414c82b517790c2e04b80250e6a00dc18887050616202c3ec84df11da11ea185c097004a0c441858704862302b404b80250fb206fc14783111016196c1ba4311812e00943ec81bf006e))))) (q (q (q (ReplayFast.packedGroup 6 0x41478c89038a192465580950afa062c48a457d859a15f2305c38d000215760df855c8aeb11f42a644a980fe3a0a236c677076d084e109887e839b19040e64349817e0c0603e81e989d205d20e6c651033100060008a0f01fb131c2e780238a92308200ec2d104fa12a46ce4001800227fc00c801d12720bb44b982cd1352083420f89eb1d86193c182827d139a363c478817f1dd61b4440d863b04c608a200ec00113fe00640d1801d061a008a00ecc8912e5000600e8001140e03f479d899c81fb0b6c4b4400181fa00742e78019098e283c5c5807d163e00042368f5111f226c44bd809d0b11000650784c7031a073430c85f100020d241e28dd281fb007400c85cf098e283c5c580fd037606042ba86110c1503f65c581bb03d201f414a8bb3060203f4145862b1e76261a07ec67301fa194e09381748c5726c44bd89d50c5616220f4c8f908d6230a00ec01d03d20062310c07d052a089a0f4c99d12d214d418688e709620b642c440f185da3caa00ec0190c9a007418680f103d20a14702896083d33a5c6db40f18cb201f414a865305c208e40f481230c4203c40ba46599d2e0bb448a8909114214d404e8dc90c5a32bc61b86510d46170479382688ca70bb41138e97122a242445089230a6a02742c5865f1b9100760dd81a300fa0c3474b88c3002600741068dcd0b12389440d464d8ba23a52324c01d18e518fe2a2899c8c6b01bc00f462b812a19ca156c2cb195e0ab41208ee88c230a5c3088bb28c470a144c94611850a390446e460b93aa255c77e8265130d15d6734823f1dfa182c4a585751361182e1658cf90ca231046f0897b1e2a27ca2f6c0cb181116f605e85008b170a2c13444cd851633e2031c4cd00c513a60788101003d130621e8d18896325a404e88e6872315dc1c843ed8c56361a056c6cf0da219f42f283331f1e10040868455015a1ad214ec537053a24c21c8c57910dd0a7672f86c284db0a1475786d50bd21b4431d86cf0c8a15e467c829f053a3afc258826c803313a42c5839110ee210c42982e9041a00644368ec30c9e0a14134401990a60bec00c869287230e4442782f707da20fa1c8cc73098214d4242883905ee15241c383bb1b02355436880b10d4a1a4c6c682fb0a4220f4420857907a20e442d8c585180d15f62be8dc8815f02bc069458b8b16214c2d8883f0a6a0eec6d0882c8b63162c70288388b17162c4218deb1061162e2c5854785ee0e1c1dd85468b1720b470288248afb197c0cc43b7870e0edc2c5457585d6372a2a3c0bd1aa915161dd85b089d321ec4438e05108d130e426857f10a911c62bb8854886f0b546b343358a6a11f419a43ed8a6a10da1b9cbc917f20d9c58443379ed210742744335813a381c305866f063909261c38546804b0354012422390fa322442441e58afa0dca0c1c4771e31059e1668166822b15d4111410b866a0cdc26140998296001404c8183022a072c0e389fd13b2238c1248c750216270208ac14b000a079408a89d9061e23646a885bd034226da187c47907d9045621382f30afe04542278e3c83cb27f464489708307052c0c181cb038e0704471818b1251060e0c180990936174421985448307079404c814b000a126c2e8865b030611e42f688e2830711841878cb1030507960a5800503ca27f20a1c4710b7d02660a580050132072c0e381c113fa24a4471818b13b209240a1402f878200ba238cdf30da508761e086ca813300140a5821d08ee28347ac80991aa211c210ec14b000a0874311814b08c21a3461b8d8113563b746a8814b0c222702311c00502960874230868d186e188c47981d51401188e6c08edd133108761f689fc8133052c002809908ee3d347648a0c8133052c04c821d12763b744944099800a052c49b82f901310bc6178857d19b511c64e7818b049227b208acd45022a188a187c30f08e2272a2f6cca711990ade0e581d48307060c471418b8c360adc05f818b0bda04dc15880a700ce04c46c44525818a32aa0a5c14b0a490c3e213830e88e30b2c238462f9d260a8a2a2c54503cd188e2bf8dac880b04542be84048a4b11d400283c70c46266c1e38d810da21a9429289668c47109c31143fd88ea18ba153c3870b7e17141d683fd054e1772319cda3125518be1dc862389421a3461b86750b7e17141c386228c27351430946259a8a0f8445c4623875a0a9c1fe8648895b1614256421d85f20872309c3e1121d16462bb8f8c84a70bd410e405385a20bb42c8825306ea194461b8c4100a636ba303c4771f5116f614485bc8bf70b341658952828735444e0413f859e11e41758143094a018409f82248307060c4e045bd850626da2dcc2cd059e22ba161c2c3195a096a1c5c69912b5055e16688fc82970f1c1f94143859e055c0a18e0d0c0e052c1c5415798560b3c0a181571c1916be16c809d0a6a0f1c2d786351b9115be04a856e8b63083417a83870c7d16be23a8d708b3b0f1c332458f896616fa283c3b90db5140e17b8f1489cb02c40aa44dd885e10cc41744c18a6214d442444a38a6214d4485448d9b46224a0a0c2cd05a225d209fc141027d102e01e85bc82ab0bdc20540a5837602920a1c4790285053e0a7815487e7072c1f94361864e0d82161c1c10d290aee17982ba857b0bac27242bb822a140a10ec1c109b906de17582c28337) (q (ReplayFast.packedGroup 6 0x232a00dc0290482006c002809910c20b14431401b8036365440a88a703960a3c1668c8282a7074c0a9830a87fb233c1dc84250d950c2e4aa8953058b10941fe415385d208341ce841f137a26dc1f689b880370ba4162801b039620ec1ce818b10b5006e17484590036054a162c81511a6072c00d41d5884a16420e9c39910fe13944664183818202fc743815d0616187a0a9cc8912b1037e29a8de2805313840a980df0306003401488bf001a0d2445c85390a0e23020c1c0df02a602646a8881281bf054c0c183490392037a0c1c1c9000a02642d182c510a9054e2bd81d50692054c45c849b03063adc46241838d321b4c33886cd188211dc37b81830ac214a40e988bd1ec616020a9c1c903aa0d2406fc2ed09fa049425880df084201dc080817504f6054a27ec58509fa0dda0eac1d5091f126c75b41d58af6075440981cb091d168e219842510a9075624d85d10cb6072423c81d500a621622c5c1c9061d1386120849b0ba213841a4800d0a72157e2c285490abe15f62a485851ebe30922afc5771849141e21285068a7310f4258434991060a4c091861b0691138624d8eb70a72026427045398af6090429c8f51039630d2120c1c904811386174800509c2354440e882310220fb440f44e18be6072402984e083f707240fd45398a72208a270c88909c2212229cc00b10210ca61e680c10c3e020c19440f9825a03e2273c3c71b9900366328673014e028400644b181be040406f812500ee05da1d8c3b113110b161628e44891f0ec446244598762219a1f9c3c107e510de7ca8dbb0d190ec623b805283f711e40fd43a78ace168c35786b10cf6310477043a385ea3612190cd9f01fe194a0b7c07702de0c821cdc55f18dd0d7e1af89c512d200042e78a070a6626742a4820d05ee360456086cd05ae3c4a1afc56b000227544ab853305a2261c49a81db077e02044e4435985d606ec1a3c47f1f510cb6106841e860302d402480da820f14fc083424384c6090a156c009000e04ea131c2630bb20dca131c35f06d60db457a4245961238cc1ac8afc84873e14583407b807a0cba039c07b00e6007a120c2cf07f508f616583fa8463047407340df90fe349c30f400d83ae116c22c81b303620ae4060861f001a037a0fbc28503ed08ae1708e8e83ef15e40fb40f3847a03cc6c441f79d8e0c7a0f9c083065902de4ce82731259015e31d82f71bd100de01b8159028e2b6201bcaed028a2d32016c20d086d000602b899d006e25a4016813d0002365447382d9091e01f405b852903b7083440d80b11c72388c2c440e780fa318a05dc4291a8d00de02b89c512d200b409e80011b2a239c16c817f133a083405d82f7083e277411986c1006d02ee02b899d125a37ac4b4402d80ae00b475b89c4805b015c01689dd046625a416982f3133a02ec4ff8d9511ce05fc28186cd0d3102ee4b4820d0a6a02ec65580950b1102ee4b488e7096205fc69e402d9d6e015c43d89c503b607cc4ff8d9511ce039c6728549133a0bdc4b4820d140621ec2e8828d085a305c1c78b4510362edc10183e50a4202ec592802d17b107ce4b489c505a621ec29a83870776062c47384b101ce11f45a541f185b237b20edc05712d2193443d8fc705c634b44ff863f125900de31c80371405074e1e684491cb5045661b86370c8e04542e0408d838a0e8408c405780ae023474b894b05d2074c2d5896083a7015c4a582e9011a22cc74b81d30b8a30d436a85e91b6609ec0ed81c5108d076e17d88830246217c0588977045607c47548f9912ad074e74b801307f5042e2b88ed680af023402b8e9705da171436a85e9051e36ca05bc2e11d69018e03f83cd01a5015e04680571d2e042c2a48db700c6188c170823f021636dc2a4845f0c5a1a841068001091e174473f8cb500fa14a45928e111dd2154c2aa81db0136139c69d406385da3c7403e845f0c5a083474b8d8110361b4431d822903a6012c03188d1137605fc1314063841a206c74b827d11ba05fc05b869b046a090412281f30486026c03182308217215c1cd887080af32240468e970216015c441861b024602fc0fb8293060107de44180b119ca07da138c3bf076107de0fb82ff04e21b4436a863b0bd2162c277898684e30a2c1d141f79b66193c31b8dbf09de26b202bc10b0afa00040468915041a09c4491845f0c5a1a8414982e1091e174465a85290a72154c774805700fa14740f081f684e3245474b845f0c9e1332118cb2115ce35b4569410b99120004247808d1d2e2084344885702fe0bec30d8ce505d208342a4888b0d36360440d82310d9a1b4436a80b1016e18ec2f48c49035e08a41828465025a07c413d808304e20d1c75b8caf02fe1c044328237046a07cc1568241013614a4295852f074e042c01f8b92874b0f342248327189d0e8e6c08986865b0e8c1d2832d0712007a2bec08d191206ec6f588c28a9b0f3477f408d811a0b8c2a68d2d12e515361718d2d0a9a0234176857d1272062c4f5828304d2193c76189a88afb0b342a68559837e30d22a6c2e31a5a00021c6c521077e15620f3c20d0926197c774408d871a000409e857d1cfa182c702896112120b9c2e885790a9a079c0468c750b0a16a45de42a5838a0a922bec57d0ba2182c1c6800112120bb40c5854d916611f42a6865b12ad15f629a860b071a) (ReplayFast.packedGroup 6 0xbc11f801a805f3544024823f0216026c042802f008e00c2017c049047e042c04d802f05263d6a04dc3f71e8100be11f810b005e0124224809b0afe0fdc24d858505e2306204dc9250392225a017cd510092070c0de82f90936068c009848f11d20b6c344823f010a042c1f0842507da0f7c3698e210ac219c42508e6d005d012604d823f003602cc024824103a902ce0718e41016611d423c8ee30a52012411f810b0036038c44e8e6711360f240d440b3847e042c212823f003601240718247021606dc2524049847e042c212804881373904071404981c639040fb8049047e02142ea82c307e1012611f810b01361094024409b847e038c7208ee30a52091c2b882e1010a0bd40c0810502160fdc23c80d50136083424982cd03ce193c32381e104b1026e10488a8809308fc0718e41048e021417a810b07ee04f432184a5044a02cc346868f0d2e045c61e86090bd207ec24988d5077a3d5c04d804883f7038c720824703f622a20fbc23f03ee02120fdc23f03f602120eac23f0216075404241a9856e3592075ca050412277a06ac8d504122392024c1a9034e012406a80eb0bfa13b43d581170f9d0fce1e3846e87e311dc23c88b481c708fc07143e385d610da1dec8d50326256a1c6c38d0b0a134c4374337879a33aa130c47908ea207212acf69066e1074130825487630d5c5f2438d87ee12b2178ceb70b99064e16c847903250ade7d2838c84a7006c0718d511c61082672e8117187a1a346b28f95089e127417841b78d1a30dc30940e3821600a400d848f1aa2094c07182e91ea20c243278651187a310467481b681c7206441686ed107e21f407182b704122fac43b887508420f8a129cd5104a611dc23c82410baa22d417a8f611efd094e12984610d1e1a5c62085e91e86240412d892e818f031c43b4025804a069a192c0770c690b1604c88848587132c249427f88662062120c47708f2228a0dbc80f104a31bc41b41958a660b6c6d3410b8036042c0db81cb038607240ca88331c82227a0cac1b7032a070c0e48d51114607240e1800b112106de0db892b038206f443c8e4111c906de0ca81b7037a35441624195832a099c718420988f20bd41128643094a0124059868f1882082210bc09910f1082663780da8217042c139802883f711e40fbc2f50955011623c80448217006c0148d510216227c120892a8217006c0148d51021606dc12088a3078211dc16883f0836f24bc0a5c00b1201042e00d802904ce00140db814b0cae19c408584dd041106de41684331dc614a418541959b1e15ec002414b85d23b4414d828f104900a6042801b121a00a40e1897e8053021401488b708f2021400d8e13121900a6042897f005202144a0801b121a052c4c488ed09b2260a0a5c30d005104fe23b825b079235ca042c0290036021409f81c303923904449413f922206f46a888ba804b01240128192810b006c014814b1c8207dc23b8085085e014c1d888bb132e0b742678cb71331021623b84a50d1e310412d86090b5a04fc452876305a2085c0db81950092021406d41f788ee014c488414b8052006c0fb814b038606f44cf8d8f1175052e48889170392052a0fbc029003607ec13f81f7133e109421789af134e0c944d585eb1caa0ee434b8f471c8217a42cb8cf7118907de13383b1084a363c12388c103ee264213fc917084a099c48941fb8052006c0fd827f091e267c4d782eb086e11cc23c8c65118909fe247891683f700a400d827f058607ea1d8c425133507ee4cf82eb1c8207ec46242c384ce00a213fc267122d052e6c78892805300a442583f312fd04fe4cf84770bc2096c4a140f7896636aa014c01b091e00a407b8099104e216442981c30c5100a624d8029091e15ec1d8814b05d609fc09f88a5058623121d8c911109e250c161899e84ff216430388388297245c41388fb08ee09fa014c57b0d11006e00d802902960ec44bf421d884a08721d8c00d117611e41a4898b093615e434c86d30ce20ef44cd8585084a123c2e68c1908920ec21dec34913161a643698671001a22ec23c84b108860ec62c18996829700a400d897f0296001404c885308e20f042d183b08297213c2bd88bb038e10cc247899f05ba19a4299894281ef213c0a589988153134477b40298052006c1de894f1b021b4431d80f709de2324058847910fe270c1e080a8877b00a400d8d810d9a31041de89c704b6253a1dec0290036217404c8d810da619c46ca88c908f2071c61640f7833e27046c086cd188224c418689c680ab34b428980ab055e062c29f80f7035e015406943b188ea163a185c3c10c050b16474800b11550ade1e48bea8053006c15b80288477109411d42b7893617441a485490a7216140e9cc2502a715dc2a0402f877a2382014c01b005200bc6a88818818f167441f402f89363adc04c857b11d211dc219802e8153109425983e0805300a41e08ee30a5238e2014c01b005211e40c6849b0b9a21f416e8d810da619c40548f3b10ed02a62a483c1185a176c25083cd085e02a2014c1c708f2031a00dc02900360bb40a9858b116e067c4c180df1281054e00d80291096072c04c8153116e36541d84153803600a415b884a803700a400d858b058a054c0e9830d119a11d41fe42c58b16006c24d85d10052067c2a48d810bb61b441e686a50622))) (q (ReplayFast.packedGroup 6 0xfbc20583ea81e710b420240eb800a085a053c48903e5021e165808681330014162407f8842098a035c2cb0999014e0e2811880970f0400c404984c2011609e809880730f1c21280f6805b036409d40278072009c022802d084a10bc4b3811f12c500b601c802f004e253c022830d12d637d43628671023a259423a83c70941009e0138039023a011424d802d061a012426385d30a6a2e2a024c425085e27f408f89f4805b011408e80ff1a46029c016811f0b7500b6017802d023a00e40138045061a01247a480ff1a4612943478c41126224bc07580f300ce01bc14a832080933d244e083951401009e024802712621b0c3378537008a03fc2b78d22804f012401c811d008a00b401780270062012c08f89fc809701fc0178045023a00e44e0810b13b203fc6918449024e05da013c027138101260228049023e012408e804501fe348c05385ba8093012c022811d0072012424d8155140a131c2e98535084a1124608404b805a011408e8039009211d4018823b078612843468c37061a24bc6d58a0480930c345004039809200e408e8045005e05540ae805308ea00bc59d81c30256195c33884a7094a0f0c210804b00d504ae0958053805e2cec17581c312b20dd461e80ff1a4630a4086805312aa0824212894d02c203cc13d806700de0c820aec9530a7625d2025c07f01fe3c440bb827b0095012601c811d005a241423a802f11fa0124483816f02aa242c0ae85670b0e240c15f80e100fe110c64288fe82df00e40168049120e01140aa815d0062047e07f860d00a6348c19580a1023d05760168039005e23f4013890a82ab0c340224049807200b408e890508ea00bc47e8045061a0124485412b85d6070c78d41238256318a029c0ff087a0f5c0ce8d2302f205dc15880a100de05ba01cc053023a011407f843d0c1a348c01c80a10b76047c279408785ce3e82030cdbd0c1d014e01682cd023a0114017812301fe0c34691808705d605740aa805301fe348c18689d3062e0a2c079812700c2019c210824a82bb00b408e804502460c3407f8d23010e00bc1f1847708ea329c4e74087812a00bc7a6808682ab11dc2914123808a0474016802f038603fc1868d231e9a0254043c12302aa021c49b4155810e247c2bb842506f5048e7a6893d084a36c4369867109420ee449d411d91da0112079c11d01e503b603f83a4810f14dc22b893080d714ec4b7404b821a0af2022c06b0096021c07688ab008a250a076c06b00960c4c035804b010e2ffc45d406b893600b40098087009606f40a1404b810e00b444c890101da012c0aa8479185a1a3c304819301c21094217892b1db6249a025c02d010e2444076849f113200bc48d82d502fe24043a1820d05ee360434d8e3910361b4411982370a5e14ac31d86a50452155c025850900d6189c0fa40ed805a021c44c80ed024600b423c8901005e0f046f8830b0d1e1a4429486090d4a3d5c2ab80950436148419183cd124d03b601680871202244444c85af1c4211e41e08df10d221a942ab851d0a4200c403e854c810f0574076831301da021c0178f25114d021e0ae80ed010e183a0aec0ed061e0bb4016802f112a0b2c61940ed805a00bc076849b191a004a0aac901062a24a20a1cdeb1175048e44c890107e624a206fcc3701bd03b6076891b037a2322076c1c30392225206fcda31131025e119827d0c9501261dc8684805b012408b802d012e037c0aa89e912be16744c840df80920bf408b80970a8600b4017834301be220c30d8123017e0bb4079815d003e01dc113817704f6108403081c911620cb446040df805e27a44dc895f11b60bb414581c91ca1025e0f281e7005a012417e809711560cb445d4097917222a42ce88d8805b012408b82fd012e037c076801b02fe259c016899a81db045c17e802f068603b206fc2f31162037c477411790fe030405f815d024a10f427981d4812f050c0c3804905fa006c12e88e308ea109408b40498036188402481e1012e06dc12f40978c42012400d847707821a12024c01b033e025c0c181d303c2012447b41e18932049421e83d7082e34440ea83f51dad074e0cf801b012e060c1fb849b03c215240e941838036067c4ca88c508f20a042bc86990d9e1b4c2f186710b06269c03f832708920f341c281830a3a3e5c4d740ed839203b20f3cf990035061e0e6801a812f126c2a481870ba2025c0e941e588f208720e9c5850ba2074a0c3c5490036067c24d85d103ca025c2be81c91721025e2d38489030e025a0f2c49b0ba20fdc2af81c9194d050e23c857f084a050a04bc49910be049421e83d7082e344466682af0a2e025a0c1c85f10fe0ae40c141e1805e2cec1768d810daa17a467c830904fa072446f41d587ae084a0e6c2cb01e106de6c086b90d9906a610682cb04fa07340cc85e70ca21584657862e8217109408540f184fa03c20aac88319ca02c44fe81551335045e31286d30daa19c42f484a1022e0ee4457411787720b4c45f88e311b209f467c410b85020792024c17f13e200b44bc402f847e094c11f801b009200bc2398c6508f211dc085849b022d042e24d81c30215045e75b85d482173adc45140d5847e094a059c09907820014346868f186e19d47758217054e21da017c23f005e094a04dc431084621e2042c25b1409011e34c89d6805f) (q (ReplayFast.packedGroup 6 0x25a059c09f13f602cc5028429016602da04bc5c70d9e1b4433e85e5012e100205bca050b9615dc60b84d7183102ce0028279140d027e00284d5140d026e00280611406001400089c511ce267417b8005192e281a043c301034d0216241856880eb234c466846b116d0186002802500c201d400089d111ea28441458c810d8e17a40cc89ac80eb018403a80251ade0214145847b1e59021623d808480eb01840128c8d1242233c0dd8c8880c300141af802b9f3200aa024c5cb063500ae0158d6f0b0a000c22384810bfe0d04043402b9f3200940158049059a36fc142891905da361c367867d04f615dc22380e700ea043470280bb123e03b448e404985d606ec030402b912a0bb46c386d10c7614b445b4025809200947cc89791f320bb4015847f073d00ae233800511ea3c1c01588ee804b00141af804912aa172c04d8959059e0bb46c386cd02fe027c36986170c1215dc09e80251ca623f204dc2ed1b0e1b3462088d305a2378401588cc813300141af402585ba11fc17681bb004a358a043c2ed0aee361c36a85e909c6232c0268981059e33e2042c9b904da261203fc249117d019603e8b22809301244aa88a7000a0bb46c386d10bca1b341678001090a111c0328953079e33fc15088fc80cb0014000848502fe11f41db83bb070e17744a883ad07a217fc1fc88fd03762dca025c32703ba16dc1f54049800a00040248d6f1f320bb44af826d129101260248f99120d01261458f99021222c2022c535125100e6121807f00720dcc1b18bcc80730dbc7b74033800a02da017c44b0a35009e2fa8c431e79006e28c820a802f00144f7400b8a6614c44b24005802e006c0e481cb004e00144098ed3002e006c0e480050396009c0e1880f0066207c017881519ca021c40b4005808a005c0028033004e006c0e5800b020e047a005c045002e009c00d81cb001600e2022c0050922005c05580990066009c00d81cb00922234424849910b2065c1bc4033800a009c00b801b0396070c24d80330d1215ec04c82ed1052012463580388037005c00d81c7004e011401980d5031a05fc427812b05ee360467286cd018e21a2022c017031a38c200dc04b01660014042802700ca16b424d85cf0036042c4a183cd132e041c04d813e803700142a4849b0b5a173c289801b05ae11dc17b85c50d9a31042d98529008a0ed408c83e51f69011617b85c50d9a310436986710a92126c2d685cf08ee30242508091084e0112059c005010a009c019811c810b009c0328477002e02140e0814a810b20b40ca883e80e7064435786b1186e19046e885c280db37ac409406580ca012e013827f005e232402588d51176101c6c086cd1156140c2298df08097005c24d80270d12339447280170936009c025868880cb026424d85cf000a34b42bd82c9138e25ac03289df0466267c2a48ac10d35019600b8027031602ca022c08512cd00a677686ae802f0194014801b00da0114032813d002e049a022c549008a0196014801b0262005e0aa8016808b011424d8d9507fd005e014801b00ca005c0148f250035005e17b802710323604002847919ae335436685f7076a108430488751f261454070801680cb0194013807280ab041c02a411d820e21e2039cd8103360472032c027000a3654111402980e604dc0138827005201944884137826e055617b85c50da60f0436b4137804e01cc06a8829004e08f4416407384e600a409b8e0100e609cc09b83c10ae61232039c273026e00a4032800502aa05740398997078210c413b415d805201944cd4155878219aa09bc273005204c60138f25109d01ce05583cd00e5049e014884f1c0222ea08fc00b108904761d9883e816702cc43e4073866e0e2476d843b064e0cec039833d026d03c62bb8f5e81d716f466283a280b70d04027805b035d038e1fc85dc818f213c42e8f15107d025e22a83ac80971524019842707ee0014013849b0ba2176c0718c168067006c02580c7000a34b415783f7004e00cc29f83b5035e0434075818b012d03ae23b83ca81c70f34226404b800a009c02580c79f3207940138818816707040e5892e813336540024033800a34b415982af0a2602ac1fb853f0d4e06bc0698165006604c2025cd95031603c2024c87d038620da01cc825038620fa002c039008a009c024804b01c621840028ca71109012602482df009701240e180398092009c022887708ea00e40754049804e0124022809901c620a44168005194e20ca024c049004e0264002804503160e32024c099008a009c02488770ac6213a024c027009201140258f708133009c022811d0166031c04c883109ce209204cc027018e011424d818b024e026408f815502ba03c417685cf098e083429b8265053a2ae411784ea82bb20fc0e6883c82ab21dc0e6886c823f011408f8852824f009c063818b000a01146558c75012a03840938855108a06a44374127804e062c06a80050936049a063c045018e213a059c027000a0114059812b90f2072440f40b3804e02ca093c5d105320c642bb8c588167012402280b300961bea04bc845107e025c41e40f1909221cc43e82cd01e1047e0028045109e216441c84c31f6624c204cc005008a215443c8845111a0264176886f041a14dc00e411d81aa006c414411998122e4424f8c16821715242ed40f78916) (ReplayFast.packedGroup 6 0x55409a810680eb0a0c6cd4033800204241cd80c68047042401180ed0316324c08f402382120d240aa803305ee01d408f857b098e174c0f9802280eb04240c1826f018d0126024805b804e016c4fd89f50a6218c202dc02700b609b44f0405b804e11ac13689e680a7000c24b848704ea03ec30f8378808727dc02388e113ea15dc366817f08fa0e1c5f980e31829008629080031ade152424b81a300421ad443f811b0b0a014c2e582ab00861412029cc250b26165460b816d176d010e067807d027a172c25b804306ee2c8c60a8b2f16720ce42cf85f1176a186414b80610339010e2c9858d0b2a2c4c5958c13175616dc0fe8c0f0c3a2e5a010c5490a42014c24280bf00fa000c6b784970a4a031406584bd1bee33fc2c283410042153c02184e9052e05d40eb8e910b6e307c2ca8bb08087009c03089bf12c60b4c0ed4021827a2f846038b0b165216540108ba5008605b45a740538b960c6c2638c210a9e17b2015c3bf1931009e02983cf022e0154015853d004e0bb402d8855012e214202dceeb0daa17a406e88c105da0a3c6c3838f0daa14842f482691289014e0158027022e006429e82ed1dd61b3c368867d0bca0a3c796894512920efc215833304e20eb405884550dd21ad2015c53d132e009c4cd85770056266423685be805714f44cb802713360f3c2a480ad012e0b9402d4027822e014c67280270902143421c83d1132e10d40154027822e009c029c4030031009e21c8ce505da021403a898f0a1a0f5c048824907a2009c02980b10aea26540da80b312f901d6286808d07a2021417683d7012222f403f8eeb016201d436781b5118a178c07b8561086a15e42eb402b931615e424b84b90a920f4460a89970056148460641178a7a07dc0018d6f088e045c1a0858503f626447e784e283f71524032c57917e630541ad806483ef14f40018d6f092e263417985790a0a111c08b82fd079e16144d188bd134215241a08abd17e6361c23e8c15070e038c36640759dd61b3436a8c410bd201d4029ceeb0d9a31042fa86d50bd20b4402983fb19f2071413d8019088221fc09280bf095205ec10983db0649014e672898f00a6045c00c40758bea0bb403a88bf01ea0e644a3898303ee006203ac5f519ca0b442d682ed19f201ac03a80f504da236203acce500ea26dc1cc8283003107de1448268836f0ea40db41f583a6079416883fa83cb00040a541ab804a22aa095c577085a0e9a012c025102217240174025804a224445588a5025635bc454808f85e609b2017c02f0b96229445582ed114e04ac0128891092e169c170826d11520bec16381f7011e3122017c02f116a04ac0128891063622bc452846b115500be0128891025622ac4538497090a0b8425e8cb5076a0f62012c025115e151c452402583562044095802509060f3c01788ad089613dc23184650096172a017c2f90256120c0d58811079e37dc0f24025835620440958025092a350409540258356204445888ab004a0bac6c3802f0d9a22bc62085f50cb622d2017c12b005e22b4241809703ea35ec45841ab825607ec222812b03f60f4417c82091162044421685771b561b3c369867d0c2e3e3c0d583ab17f6135c5fe420989b604aa0fdc8ad0a420efc1d741f5825612540f2c8b1012f15dc04b41a99db2339a0c6c36108ca34320bcc8af0a6623ca0b2c4a3120a14cc49d4145806e2d6207ccb79161605145a740a7806600640c6828b02f215ec0538033031a0584000815d03aa11fc7d482e90399029e0f28033031a0a2c0bc800102ba006417f857b02c21a2423f861b19ca0594000815d0032361c2bb80970d9a055462080f9079a3c6429480a682df15dc2714033827a0794019828f0002027c67281a91dde1aec0c581271c3e14cc0984033851e00cc147828d02de35440fa41f78b4e0b8416385271dc500160028e78800300140004019800a00620fac0051f8d07ce0028e7083cf001450741e5800a39f20f0c0051cd10776002877883ab001442341d3800a252a0e7c005122907360028856839700144d841c9800a23e20e3c0051325070e00288dc838300144f241bd800a27ca0dbc00512ed06be00288f483530014501419d800a073a0cdc0051265065600288a08327001449c4191800a24b20c6c00510f5061e0028a06830700144fc4179800a21920b7c00513890596002888a82c30014410415d800a223a0aac0051101052e002897a827f00144844137800a25ca098c00512d104ae00288b2824f0014473411f800a23aa08ec00511850466002899c8217001449f4109800a282a083c005141103b600289c881ab00144d240c7800a25b205dc30d0b9500ae264850e804f2354002802b11be009c40b83d711ba10e405d8897000a237404288b908d6236205dc00505da0b4446e8495037e395c744402b800a237421c802b07a2235c77586c90621009e00288dd0872125405d8da907a2236446b80c711be14c401340c784ce15ac46340bb800a143446e402b800a237424284b9092a001446e88db0aee161446a8485097233fc1bb8463112e06fc40b802b016f04142b883ee812f0ccc21483bf012d02ce2b880f6813f001450380b3013e10e450240ad86660efc5f0409f800a281c05b892f133e02cc210809f13f615dc05683e0816f027c4fd83bf066602cc21082f90aee)))) (q (q (ReplayFast.packedGroup 6 0x7420a850f04a9028e0a681511625025e2a4815318290226290801c807300e41c2801c809313ec024832e80eb0e0c03a801c808f0dfc023801c80e7095400e403185461584018406f8aee10b46ec4063839e0834000810b000a11ac1c98c9909be064c05883bf012a018c00e4055886a0072018c28d085a15dc039401d812e0074018805513f500c604b8183011221d400e803100de12146fb89f70aee0ddc4938d6109ae30ec10c8b788113025c00e89270062028c76489f680df025c00e89270062060c1e789f50812265a02ac055011211fc16e8097124e00c43e08da318761b3405c80b51d1a369c29980da80ab025c02a8927006201bc05189f71d9223b443a40a3812e01bc201818280ab025c0378183079e067c02a409b842a159c359406f812e265c4fa806f003a1024493408785d60d1c3278651187a0bac0438e60812f025c167809a812f01bc64480970112028c006806f1e4a2542051c01d00de0a3c05189030a962512053c4951956033c27c40a380de322204dc06f1869025e00e819b00620004084801101a9024623284ba811300744708031117a0fec16688ac810b001c34440838002072c04c8d510232074c08e800706b2073a03fc10f046a03941ea80d680ef12640608e9c80eb01d403f807701062bfa01ec485000100be6c88da2802f005c2da40238af2235200bc0a3007a311a003c017010a04c429982db000e046200bc085011200bc1cd802f004602640db801703a900be04c823f00020244017857b03ce03f2048c0850a6602241688007800e02040ed4089810a026400081d30a66022408e857b01f902260e980850132022404d826f039a0d2414281c6811302140e9809903c20d2404481cc8047026404280f50a72024404b8023023a02260e280a704ad008e04b8085012214cc04c80f505d2026c67281c300460a0c2278e6f0332193c32886550cf631043528cf30ac2022204dc47f038a3ea204bc085012214cc04c853901ea0b440b081cd08fe0ba40538d9a8123026429c81d5010a026411f80f5005e11fc0e982e90002071466783970ca219540f386090d4a31b40708edb06220072046c46718dd02262aa83bf003a3b5c07981ae810b00042e7818705da052c1668099039608341ce81bd05f60a441a480a719f22a2c08a864e810701fc1aa8b0e80ff01d403b836b06a62c0203bc36f06da0ec203ac2451c660dc41ad8bde809b013444e81c5125101be00e803080d32e045ac815f15c9019622d8d24808f011c2cd81130cc5016e1c7892a809b06fc0dc88e28087010c085404989fe0b02023c59b008e0d8c1a58b00808f2bd41ab8bc2802f00042e983490b0a152400b8c24808707240c281ca806b249c48883c51c7100ce22e86b6805724a44cc89fd0c022762012c4831de636a2010c44b049d0036701857b00310026146812a800f02640008003003a173c2a480070af6002409881ab03aa07140fa40098a9200042e78b91001215b401581268013061c0e481c502b9001e1e980088007152400e80030002173c00380cb00130efc6044007800600042e78025001a007443f80210012001c080804306822e445fa8b451662063c19981ae8043000c00085cf004a21fc14b80210066007401a81210236013c0b481d70086034c1e986a701122c945fa820106ba3072021c001019e020c1df81e71e6d00d60128297004200cc0828174806701bc03b816b02e2033406480e8804b000c04c4021803a000c0008021024a21fc10985cf0a92030405f83db182e0c9400f8b25006a0d9c5ec4021803a000c00085cf0042026c0cf81e7098e0f4c1df8c0480430a5c01080d118bd008600180010b9e007401086ad0a92302460b835317e90086582804f02f5000e00e800300420efc64d8eea800700942238002804b110401940038a9235bc0018341003a16140b7858500ca276a00ec01d004e010c17480250092011c02d826d13c60ea47cc88d71aa226d2023c049008e009400e8043009a000c08d82ab00c201a44f188d7059e36fc13d807d1bdd01a600e8043011e009a02dc2e900b50126012801d004e010c174804d024a012402dc26d10d5012600e8047090a0134097805b008600940138ed30091016e6f283dc8093023c06e88d6808f010c012801d004e0ba402440258086007417d8693016235bc0138eeb0da21b54061863b0bd23b2c0c58025038a2102021c043003a0bec03a86928087007401382f7009a04344eb804310ea152402d804713ee35142bf86cd0d9e191433e82bb137e01a41e78085084216147c781f9180e0aa41d581ea80d300746a888e1195e009c03489f480b7007401382f7090a120c02d4047826604bc00e8027008e27d404686cd00fe32bc04a806712c6238429a82d91b91023675789d680ff007401384970d9a1b4465785e50a0202c41bc88e100d307c44b14047803a275c01383cf010a103420780470af21b446038bf30c760eac27789628087007402681250a92013c2c282fd088e0214021404d803a009c24b81b305ca0bec03f81b1017e03040588eeb0daa206c2f4829f060a09ec02680c903d201a203fc01d092e06c403ac0b1004e030c4b1403390fe084c22d80cb19fd007600e80d4804714cc16d82e700e900760008109004607041778033023e060c063820d0a660074076800d0af6) (q (ReplayFast.packedGroup 6 0x142868000800b000400a800f04f6006400180d1098e081414b85df002e03bc0b280f3000a0bac181864f0ca230f4304800d01c200840bb400d98da106c00680a51355008608681a6802f011401583d7004204a466084c50152005a010c49502ee1064264807a800b000c0024015801e006400a802080570224015402180420344102829700c200b468a8d61067e054c04b8087003a2f5a016c0d1008d00ae58b8c0b01ae2fb2010c07d040a01d41a0834f00ad005600083d1001e006414b8061000616140a9854900560eec603400f80020064001807d002a00841e8844b184e05ec01680d9055a0df409d83e9001e016405a80ae8043005400c807d0042008c016c00302f602cc02e802c804300640008447003201f400a802118be0184023c5490075008600c807d004100ee2c28153012e2c8c06b8bf2802b006403e8001092a11040bd80b30252011c2428df707a200ec26084c900f6005201dc05f1992330410584c504d600ec6b6803d03dd011e13c8000808b01145888af701ca2c5a022c045179e03045e9404581d200746054043808626640098964808714d40758942806f01144804027803a031c5f34023888e0002010c0ff01650016077800502c900562648411082602b2002c1bb01e5000e00080030a7a038a001c0050a92000c00a800100420064011855b1b8614a402183910b61008e0028eeb00921b42010c0050a92000c010853d000100861478089174a081460040158042000e00084970196312417d83cf07a2000c0da86b50a9202140688005004e005403b8023003203741da8037008e056467c865500931a940474047964a2c0c25a84b70b96028c5898ad3018a102c57c4037803210346648cc100a6028c262826b006e2c4c569807b00d500de0ad8159182e2d0c5d585cb049a00f2011cae500462dbc2068cc9170203045c2402381ae10e45c040158032013c09c8015038a2b945b780db018e2e146388b64802b16140788377164630940ad84b71829001600084970046001400a83d1079e034406580030a921ad40da8c4905f6011c02781390002054c2c2803716462fcc02480c717ad011e0008497002a032c62482fb079e0f4400180190a9203441da8023000a009c01b8dcf096e011c2948ee300a70a6418c806903be2eaa023c5550d421a8c61b8caf071607c462b89d8802b000429e80148087125c17d8693036604b41944015804600140008497002a0c6c25e8485006f027c0778052802b15240018015006e0814023804301122c6406a8bee808f152400180150002125c1278027081a1ad4058808101c603e201bc5cb0a92000c00a8001092e093c013808305720abc17d80790402011c20686b5006e02c4040404780e2011c0f683188107152400180150002125c12780270d2606cc058840d00e202040718b7902b22c2a03cc079016206b401b8081818620fa03cc2fb00021ad42068071063215c47bd407195da2e9406a8b9e802b000424b80c9040607fc35a81b518920bec038850d002901c603c807102e63a6c0a9858506322ed2029ce1f0d861a9404140238002021468381a5090e172c63a8de5195614946ca82e300a6033404580a10d6a05cc06c8ecd0a7a102c1f3804709e20b02002c1ab004e000400283b5079e1994471400583560004011809f0a66009c2e582f70636362c00288e2804706ac0138001090a33fc01182fb032e1a4a011c02705ee06ac106800111aa008c75786cf0da2178c31d822d01621ad405e88e5024a02041438818817b009c75786cf0bc60004223853d10320a1c05e40f3835614d40bc40ef8016027a06ec2cf059a06aa05ec08901ba169204cc089075d023e04485568103108421f80890b4900e61e7851d0112111419380810071021e58d80e515f501ae57c80e5163100364a38eeb05d2023c00c81370daa17a4043806b050a254c4ae800d1ade16e40d5890503760c22047c099017a0e84147813719f20a6c1648141037e01446f289050116023c4ae40bd804e15744824099851e02643278c37017a009c6d18904817b06ac14780990caa1a942dc8137017a241429e80ed8112038c2ab40bd85d207141478e1c813306ac2dc8cf9063e0262043c0870b7206ac1838cf9037602660138904810f04dc00685fb060902160008487092e033c06583788043000424b80210005020e044855280c708340dc863c806f00dc0a28ae502922d2202bcf8301a5010e5858c0101b62f82009c20d0746015c30a4011866201d2003c2cf05422092002c3bb0aa900060038099000235440028043013d001604180991aa2004c0038005024e064463786bb0c6e14b2002c0991aa2020c0098007000a021414b8f5b00220d640314011800e065405e80e308a1001600380050132354400983470021004e003800103ba04c40f2813f002606ac7a88005010e0c2206fc127090a125407684b9076a0f440448e390aa2009c06f86a081db10e4093409188ba024200ec367003903a61b4801c81cb0d9400e40e3877e007206ec4290039036e1ae801c81af0d6c00e40d586ae0072063c351003903161a6801c81830dc400e4025879e0092029c0ef00a502de24580b6804f009c003403d807a3df205fc1d103c502e627a807a802304740088194816b0f440328d0e80e301e4038801e816705f40a78018815b) (ReplayFast.packedGroup 5 0x87c30286170442083c10881631f22010405f402398ea038465580cd05a600140ed8529006100260088021000a007c0b381110012027a010c005003e00440b381111aa2004c4bf4011803e35440028011095e253a008c005003e0a340118111000210b4010896b1956033c066857705f239241c786cf0a3a022433e844500223e3a011c2cb0701008600281110011007e6a880050006007c1478f9902ae36fa00fc0030aee354448d8901000a10b400f809b006e365404f401f800624041698005085a15dc04d809f1956025400ec5891221006e1dd850b063900660dc81430355005e000852901de02ac128400781c6370a002c001000a111c003400f81c632742ab85770d42117c4954007802e00140008eeb0da21a9422280ec800b00040038005079e36546844007801e001c00bc83f0006006c4164007800e005c00780031052003c0018c8d1049005e00780030032203c00b88370006003c4168001000a0f3c176882505b212fc2348eeb1b8e20ac366827b047232bc413820d04563b8a00bc003001e00644168825011a203a003c00f000e005a00cc019001e001c41f801b9bd6213a003c003037632240034019801e005e03681aa801f00140078001079e12fc03280b70b95003e0008005079e003c0198065097e120c0258d08801f00041e784831bee23b4030800f0a2201f4102854902f6043400b81d90075005e00083cf0006034c058802f1222030c480400f80fa000424183cf1bee23b40308075009e05ec68a8d61052a054c0718c06800b000400c8447000a003c00c807d052a317a007c019000a0004223800f052a01f40008c510462048c05980610556019c07d8051003e0acc68480cb0126172c048400f852a01f40008003004631440738123021a003c1e88c4f007e005c00d851d003a154a00dc01b1ee500763508c3719ce18ca007c023001e039c086807d052a02cc09180030206013c03984fb0056005e0218036801f008c073810d00fa0a54059812318a2000c05c83450a92005c00784f10086009c58e401797a22f1406b8af8802b15dc6c38d4b0b41003e4948037006900160008019088e0012006c0dd1b7d001600c8005001a033c6cf400d8032001400080bb097d001600a800509b60002002c001002a003c00c8005090a37dc6be80d1019e032c10281fd0a92003400e8b2d16322e6459b83390bde332c1eb8189002e306a00ec01d172e2cd45898b2b067217bc1eb8ccb002e0624607401d81822b945738acb07ae005c58e821b0356063c569859907d22c8200bc5b715a900360068017018201aa00bcb1301d22f42006cb19181a00745ea4005802a))) (q (ReplayFast.packedGroup 4 0x182420d80e1188e15c472b88fc800f000424a81ab0a6a17e4003401d8002004c24a824f076a0f4404c4019809a14d40d581c5037200da00ac05501122ea41028c0a802710e4000400f800a000c147828d001e246c4a7897f17fe051c009400f800a0a3c0048003001e24ac4b3899b002a15ec03188e4802b00244cd8967000624ac2a289fc801f000400780d10a19003e000843900021254127800504f600041e880550a922c4c0ac8068801b0a3c002400980120014006800f00323b22007c00f0012000c04f8899120231bc35d8c3707c22442008c0030356228c44e82651125003e00280110222003c7644011800600140048021085a0fdc0008899003a244401c82f700b600540d4828d0ac214a401e891a801f0044002801f00020fdc0dc801d001e0c9c2228024801f000c044800e803b0084001890105b200dc494809d003900460018009004206ac0088898804300240068004803f0024002801f001b0a3c006401f800202540048005085a000c00f889912020b642bb801d0a5200dc771818d1236022414680290b490076001801d1201007e002811100123b240dc81ab0023004c45d40098042007c008800918ea038465580951b2a001414681670222060421682f9004626646c3806f071e14d436686cf0da6159428f8caf00fe) (q (ReplayFast.packedGroup 3 0x592007c001092a004c25c83d1000e36a4263800e8023000424a80130972002c1e880071b52131c00b800e8017000424a801309720f440038da9098e004404f800b001d0046002800d002a07140df8010802b003400083d1000a01540448b7d040a2d5a007c005001e0052003c0130002125400c8da9000d006600980a70001001e0028003000e013400c80dd186900660028003000e01344b2892917fe2662003c007003206ac29a80de8033001c0008495000a000c23e801d003206e42fc89010112027400d401d866a001c001801d1201001e1eb8001002612540028003001a001c0e282a508fa0a6c103864f0ca2) (ReplayFast.packedGroup 2 0x3800b000206ac00282b5000d00066a88007001a000400480050006003c4838955037e0682007c007001700346e3400780120004001892b12ce37ac4cd40018002120400380130002125400280031b5212e4067800b00a20b24008800f0ab2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21507 : (runProg 6 (evenMask 217) (s21507,get4 s21507 0) p21507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h56 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4676,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z5723 u96 96),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z2210 u47 47),(R Z7804 u55 55),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3417⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z5016,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u60 Z1417 60),Z6516,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u106 Z2356 106) 109),Z3726⟩,⟨⟨Z499,(R (R Z5211 u86 86) u96 96),Z499,Z499⟩,⟨Z1618,Z6850,Z1618,Z1618⟩,(R u113 Z2557 113),Z4101⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5511 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1868,(R (R Z7470 u55 55) u80 80),Z1868,Z1868⟩,(R (R Z3046 u124 124) u127 127),(R Z4362 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4916,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1118 u24 24),Z6008,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2242,(R (R Z7845 u55 55) u64 64),Z2242,Z2242⟩,Z3493⟩,⟨⟨(R u72 Z275 72),Z5068,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1471 29),Z6580,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2456 u47 47) u64 64),Z3826⟩,⟨⟨Z543,Z5241,Z543,Z543⟩,⟨(R Z1734 u42 42),(R Z6878 u55 55),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4146 u96 96)⟩,⟨⟨Z722,(R Z5542 u87 87),Z722,Z722⟩,⟨Z1972,Z7702,Z1972,Z1972⟩,(R (R u60 Z3073 60) u64 64),Z4448⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4956 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1309,Z6252,Z1309,Z1309⟩,Z2275,Z3564⟩,⟨⟨(R u72 Z331 72),(R Z5109 u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1493 93),(R (R Z6697 u55 55) u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2487 u80 80),Z3876⟩,⟨⟨Z568,(R (R Z5418 u86 86) u87 87),Z568,Z568⟩,⟨(R Z1813 u103 103),Z7246,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2784 u86 86) u120 120),Z4204⟩,⟨⟨Z784,(R Z5599 u96 96),Z784,Z784⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7734,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z4513 u96 96)⟩⟩,⟨⟨⟨Z141,Z4982,Z141,Z141⟩,⟨Z1368,(R (R Z6334 u55 55) u80 80),Z1368,Z1368⟩,(R u109 Z2317 109),Z3635⟩,⟨⟨Z459,(R Z5138 u96 96),Z459,Z459⟩,⟨(R u93 Z1533 93),(R Z6786 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2521 113),Z4056⟩,⟨⟨Z588,(R Z5449 u86 86),Z588,Z588⟩,⟨Z1830,(R Z7446 u80 80),Z1830,Z1830⟩,Z2946,Z4248⟩,⟨⟨Z883,Z5663,Z883,Z883⟩,⟨(R u106 Z2175 106),(R Z7772 u55 55),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3331,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4702,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),Z5756,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z2215 u47 47),(R (R Z7814 u55 55) u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3452⟩,⟨⟨(R u1 Z201 1),Z5027,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1425,Z6528,Z1425,Z1425⟩,(R u109 (R u106 Z2360 106) 109),Z3741⟩,⟨⟨(R u106 Z503 106),(R Z5217 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6857,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u49 Z2579 49),Z4114⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5519 u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1906 109),(R (R Z7479 u55 55) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z3050 u124 124) u127 127),(R Z4403 u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4924,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z6026 u64 64),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,(R u60 Z2250 60),Z3503⟩,⟨⟨(R u72 Z286 72),(R Z5090 u86 86),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1477 29),(R Z6600 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨⟨Z547,(R Z5259 u96 96),Z547,Z547⟩,⟨Z1751,(R Z7012 u55 55),Z1751,Z1751⟩,Z2734,Z4152⟩,⟨⟨(R Z748 u47 47),(R Z5554 u87 87),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1976,Z7713,Z1976,Z1976⟩,(R u109 (R u93 Z3150 93) 109),Z4464⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4964 u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1322,Z6284,Z1322,Z1322⟩,(R u106 Z2283 106),Z3591⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5116 u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1500,(R Z6712 u64 64),Z1500,Z1500⟩,(R u113 Z2508 113),Z3880⟩,⟨⟨Z573,(R (R Z5425 u86 86) u87 87),Z573,Z573⟩,⟨Z1818,(R (R Z7303 u55 55) u80 80),Z1818,Z1818⟩,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R Z4212 u96 96)⟩,⟨⟨Z793,Z5612,Z793,Z793⟩,⟨(R u56 Z2047 56),Z7742,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4991 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1375,Z6408,Z1375,Z1375⟩,(R u109 Z2321 109),Z3649⟩,⟨⟨(R Z482 u42 42),(R Z5146 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u29 Z1555 29),Z6809,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2528 49),Z4072⟩,⟨⟨Z595,(R (R Z5459 u86 86) u96 96),Z595,Z595⟩,⟨Z1834,(R Z7453 u80 80),Z1834,Z1834⟩,(R Z2971 u42 42),(R Z4322 u86 86)⟩,⟨⟨(R Z907 u20 20),Z5674,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u106 Z2182 106),Z7780,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3339,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4906 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1051 29),Z5855,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2231,(R Z7826 u64 64),Z2231,Z2231⟩,Z3460⟩,⟨⟨(R u65 Z233 65),(R Z5058 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1441 84),Z6541,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2364 109),Z3761⟩,⟨⟨Z519,(R (R Z5224 u87 87) u96 96),Z519,Z519⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6864,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2604 113),Z4123⟩,⟨⟨Z692,(R Z5526 u87 87),Z692,Z692⟩,⟨Z1940,(R (R (R Z7485 u55 55) u64 64) u80 80),Z1940,Z1940⟩,(R u60 Z3056 60),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4928,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,Z6192,Z1254,Z1254⟩,Z2260,Z3530⟩,⟨⟨Z300,(R Z5096 u86 86),Z300,Z300⟩,⟨(R u93 Z1485 93),Z6664,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2472,Z3859⟩,⟨⟨Z555,Z5268,Z555,Z555⟩,⟨Z1765,(R (R Z7033 u55 55) u64 64),Z1765,Z1765⟩,(R u56 Z2748 56),Z4168⟩,⟨⟨(R Z772 u80 80),(R Z5579 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),(R Z7723 u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,(R (R Z3181 u61 61) u64 64),Z4475⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4969 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1354,(R Z6314 u80 80),Z1354,Z1354⟩,(R u45 Z2299 45),Z3615⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5122,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u29 Z1504 29),Z6757,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2512 113),Z3884⟩,⟨⟨Z578,(R Z5433 u86 86),Z578,Z578⟩,⟨Z1822,(R Z7393 u55 55),Z1822,Z1822⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64),Z4230⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5638,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u72 Z2074 72),(R Z7750 u55 55),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z4997,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1408,Z6428,Z1408,Z1408⟩,(R u109 Z2328 109),Z3677⟩,⟨⟨Z488,Z5160,Z488,Z488⟩,⟨(R u29 Z1565 29),Z6840,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2549 113),(R Z4079 u96 96)⟩,⟨⟨Z606,(R Z5475 u86 86),Z606,Z606⟩,⟨Z1838,(R (R Z7460 u64 64) u80 80),Z1838,Z1838⟩,(R u106 Z2991 106),(R Z4332 u86 86)⟩,⟨⟨Z936,Z5696,Z936,Z936⟩,⟨(R u106 Z2186 106),Z7785,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3353,Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4910 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z5988,Z1113,Z1113⟩,⟨Z2238,(R Z7832 u64 64),Z2238,Z2238⟩,Z3471⟩,⟨⟨Z256,(R Z5062 u96 96),Z256,Z256⟩,⟨(R (R Z1462 u96 96) u124 124),Z6564,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2421 109),Z3765⟩,⟨⟨Z536,Z5235,Z536,Z536⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6870 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2617 113),(R Z4134 u87 87)⟩,⟨⟨(R Z718 u80 80),(R (R Z5533 u87 87) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1949,(R Z7553 u55 55),Z1949,Z1949⟩,(R u60 Z3066 60),Z4432⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4952 u86 86) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z6228,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2269 106),Z3538⟩,⟨⟨(R u39 Z318 39),(R Z5103 u87 87),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1489 93),(R Z6685 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2483 u80 80),Z3868⟩,⟨⟨Z562,Z5280,Z562,Z562⟩,⟨Z1789,(R Z7168 u55 55),Z1789,Z1789⟩,Z2768,Z4182⟩,⟨⟨Z778,Z5592,Z778,Z778⟩,⟨(R u39 Z2032 39),Z7730,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3207,Z4495⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4977 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,(R Z6322 u80 80),Z1358,Z1358⟩,(R u109 Z2313 109),Z3619⟩,⟨⟨(R u65 Z434 65),Z5129,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1508 29),(R Z6775 u55 55),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2516 113),Z4050⟩,⟨⟨Z582,(R Z5441 u86 86),Z582,Z582⟩,⟨Z1826,(R (R Z7440 u55 55) u80 80),Z1826,Z1826⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4235⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5654 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7765 u55 55) u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3319,(R Z4535 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),(R Z5006 u96 96),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1412,Z6500,Z1412,Z1412⟩,(R u45 Z2333 45),Z3688⟩,⟨⟨(R u106 Z495 106),Z5185,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6844 u55 55),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2553 113),Z4087⟩,⟨⟨(R Z614 u80 80),(R Z5497 u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1861,(R (R Z7464 u55 55) u80 80),Z1861,Z1861⟩,(R u63 (R u60 Z3006 60) 63),(R Z4349 u86 86)⟩,⟨⟨(R Z988 u87 87),(R Z5712 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2191,Z7797,Z2191,Z2191⟩,Z3375,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z5738 u96 96),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z2211 u47 47),(R Z7807 u64 64),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3427⟩,⟨⟨(R u84 Z187 84),Z5019,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1419,(R Z6520 u55 55),Z1419,Z1419⟩,(R u109 Z2357 109),Z3733⟩,⟨⟨(R u106 Z500 106),(R Z5212 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1627 u24 24),(R Z6852 u55 55),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2558 113),Z4102⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5512 u87 87),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1869,(R (R Z7473 u64 64) u80 80),Z1869,Z1869⟩,(R (R Z3047 u124 124) u127 127),(R Z4363 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4919,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u24 24),(R Z6016 u55 55),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2247,(R (R Z7850 u55 55) u64 64),Z2247,Z2247⟩,Z3495⟩,⟨⟨(R u72 Z277 72),Z5071,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1473 29),(R Z6588 u55 55),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2457 u47 47),Z3827⟩,⟨⟨Z544,Z5242,Z544,Z544⟩,⟨Z1735,(R Z6879 u55 55),Z1735,Z1735⟩,(R (R Z2675 u120 120) u124 124),(R Z4147 u96 96)⟩,⟨⟨Z724,(R Z5545 u87 87),Z724,Z724⟩,⟨Z1973,(R Z7704 u64 64),Z1973,Z1973⟩,(R (R u60 Z3075 60) u64 64),Z4451⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4957 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1310,Z6256,Z1310,Z1310⟩,Z2277,Z3566⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z5110 u87 87),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1495 93),(R (R Z6698 u55 55) u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2505 49),Z3877⟩,⟨⟨Z569,(R (R (R Z5420 u86 86) u87 87) u96 96),Z569,Z569⟩,⟨(R Z1814 u103 103),(R Z7274 u55 55),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2786 u86 86) u120 120),(R Z4209 u96 96)⟩,⟨⟨Z787,(R Z5602 u96 96),Z787,Z787⟩,⟨Z2041,Z7735,Z2041,Z2041⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4985,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1369,(R (R Z6336 u55 55) u80 80),Z1369,Z1369⟩,(R u109 Z2318 109),Z3641⟩,⟨⟨Z460,(R Z5139 u96 96),Z460,Z460⟩,⟨(R u93 Z1536 93),(R Z6787 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2523 49),(R Z4062 u86 86)⟩,⟨⟨Z589,(R (R Z5454 u86 86) u96 96),Z589,Z589⟩,⟨Z1831,(R Z7447 u80 80),Z1831,Z1831⟩,(R u60 Z2947 60),(R (R Z4313 u86 86) u87 87)⟩,⟨⟨Z900,Z5666,Z900,Z900⟩,⟨(R u106 Z2176 106),(R Z7775 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3333,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),Z5781,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2223,Z7818,Z2223,Z2223⟩,Z3455⟩,⟨⟨(R u65 Z221 65),Z5042,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1426 60),(R Z6529 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 (R u106 Z2361 106) 109),Z3756⟩,⟨⟨(R u106 Z504 106),(R Z5220 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6859 u55 55),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u49 Z2589 49),Z4115⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5521 u87 87) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1920 u103 103),(R (R Z7482 u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3051 u127 127),(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4925,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1171 u24 24) u55 55),(R Z6028 u64 64),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,Z2251,Z3505⟩,⟨⟨(R u72 Z288 72),(R (R Z5091 u86 86) u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1478 29),Z6632,(R u29 Z1478 29),(R u29 Z1478 29)⟩,Z2466,Z3847⟩,⟨⟨Z548,(R Z5262 u96 96),Z548,Z548⟩,⟨(R u106 Z1753 106),(R Z7018 u55 55),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u56 Z2738 56),Z4156⟩,⟨⟨(R Z750 u47 47),(R Z5557 u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u39 Z1984 39),(R Z7714 u55 55),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4469 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4966 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,Z6288,Z1330,Z1330⟩,Z2286,Z3596⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5117,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u29 Z1501 29),(R Z6727 u55 55),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2509 113),Z3881⟩,⟨⟨Z575,(R (R Z5426 u86 86) u87 87),Z575,Z575⟩,⟨Z1819,Z7323,Z1819,Z1819⟩,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),Z4215⟩,⟨⟨Z796,Z5619,Z796,Z796⟩,⟨Z2067,(R Z7747 u64 64),Z2067,Z2067⟩,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4992,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1380,Z6412,Z1380,Z1380⟩,(R u109 Z2322 109),Z3671⟩,⟨⟨(R Z483 u42 42),Z5152,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1556 29),Z6832,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2529 49),Z4074⟩,⟨⟨Z600,(R (R Z5462 u86 86) u96 96),Z600,Z600⟩,⟨Z1835,(R Z7454 u80 80),Z1835,Z1835⟩,(R u106 Z2978 106),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨(R u84 Z923 84),Z5675,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u106 Z2183 106),(R Z7781 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3341,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4907 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5964,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2235,(R Z7827 u55 55),Z2235,Z2235⟩,Z3463⟩,⟨⟨Z244,(R Z5059 u87 87),Z244,Z244⟩,⟨Z1442,Z6544,Z1442,Z1442⟩,(R u109 Z2365 109),Z3762⟩,⟨⟨Z521,(R Z5229 u87 87),Z521,Z521⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6865 u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),Z4124⟩,⟨⟨Z694,(R Z5527 u87 87),Z694,Z694⟩,⟨Z1943,(R Z7535 u55 55),Z1943,Z1943⟩,(R u60 Z3060 60),(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4931,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z6200,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2261 60),Z3531⟩,⟨⟨Z314,(R Z5097 u86 86),Z314,Z314⟩,⟨(R u93 Z1486 93),Z6668,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2473,Z3860⟩,⟨⟨Z556,Z5272,Z556,Z556⟩,⟨(R u39 Z1770 39),(R (R Z7078 u55 55) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u56 Z2749 56),Z4170⟩,⟨⟨(R Z773 u80 80),(R Z5587 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),(R Z7726 u64 64),(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,(R (R Z3182 u61 61) u64 64),Z4476⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4970 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,(R Z6316 u80 80),Z1355,Z1355⟩,(R u45 Z2301 45),Z3616⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5125,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u29 Z1505 29),(R Z6760 u55 55),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2513 113),Z3885⟩,⟨⟨Z579,(R Z5434 u86 86),Z579,Z579⟩,⟨Z1823,(R (R Z7407 u55 55) u80 80),Z1823,Z1823⟩,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z4231⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5641,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7754,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5000,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1409,Z6440,Z1409,Z1409⟩,Z2329,Z3679⟩,⟨⟨(R u106 Z489 106),Z5163,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6841,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2550 113),(R Z4080 u96 96)⟩,⟨⟨Z607,(R Z5476 u86 86),Z607,Z607⟩,⟨Z1845,(R Z7461 u80 80),Z1845,Z1845⟩,(R Z2994 u124 124),(R Z4334 u86 86)⟩,⟨⟨(R Z959 u20 20),Z5700,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u106 Z2187 106),(R Z7792 u55 55),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3357,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5992,Z1114,Z1114⟩,⟨Z2239,(R Z7833 u55 55),Z2239,Z2239⟩,Z3488⟩,⟨⟨Z264,Z5063,Z264,Z264⟩,⟨(R u29 Z1468 29),(R Z6566 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2435,Z3767⟩,⟨⟨Z539,(R Z5236 u96 96),Z539,Z539⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2626,Z4138⟩,⟨⟨(R Z719 u80 80),(R (R Z5536 u87 87) u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1960,(R (R Z7563 u55 55) u64 64),Z1960,Z1960⟩,(R u60 Z3067 60),Z4435⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4953 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R Z6232 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2270 106),Z3540⟩,⟨⟨(R u39 Z319 39),(R (R Z5104 u87 87) u96 96),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1490 93),(R Z6692 u55 55),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2484 u80 80),Z3873⟩,⟨⟨Z564,Z5283,Z564,Z564⟩,⟨Z1799,(R Z7191 u80 80),Z1799,Z1799⟩,(R Z2781 u120 120),Z4184⟩,⟨⟨Z780,Z5593,Z780,Z780⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7731 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3208,Z4496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4979,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,(R Z6326 u80 80),Z1359,Z1359⟩,(R u109 Z2314 109),Z3620⟩,⟨⟨(R u65 Z441 65),Z5132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),(R Z6782 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2517 113),Z4052⟩,⟨⟨Z583,(R (R Z5443 u86 86) u96 96),Z583,Z583⟩,⟨Z1827,(R (R Z7443 u64 64) u80 80),Z1827,Z1827⟩,(R u49 Z2902 49),Z4236⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5657 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2122 109),(R Z7767 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3320,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5007 u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1413,Z6504,Z1413,Z1413⟩,(R u45 Z2337 45),Z3716⟩,⟨⟨Z496,(R (R Z5208 u86 86) u87 87),Z496,Z496⟩,⟨(R u93 Z1591 93),Z6846,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2554 113),Z4088⟩,⟨⟨(R Z616 u80 80),(R Z5501 u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1865,(R (R Z7467 u64 64) u80 80),Z1865,Z1865⟩,(R u60 Z3007 60),(R Z4350 u86 86)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5715 u96 96),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2197,(R Z7799 u55 55),Z2197,Z2197⟩,Z3403,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4687,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z5741 u96 96),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z2212 u47 47),(R Z7811 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3434⟩,⟨⟨(R u1 Z195 1),Z5023,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 Z1420 60),Z6524,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2358 109),Z3735⟩,⟨⟨(R u106 Z501 106),(R Z5213 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6855 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2575,Z4103⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5515 u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1870,(R (R Z7475 u55 55) u80 80),Z1870,Z1870⟩,(R (R Z3048 u124 124) u127 127),(R (R Z4378 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4922 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1121 u24 24),Z6020,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u60 Z2248 60),(R (R Z7851 u55 55) u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3498⟩,⟨⟨Z282,(R (R Z5088 u86 86) u87 87),Z282,Z282⟩,⟨(R u29 Z1474 29),Z6596,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨⟨Z545,(R Z5247 u96 96),Z545,Z545⟩,⟨(R Z1736 u42 42),(R (R Z6880 u55 55) u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2713 113),(R Z4148 u96 96)⟩,⟨⟨Z729,(R Z5546 u87 87),Z729,Z729⟩,⟨Z1974,(R Z7708 u55 55),Z1974,Z1974⟩,(R (R u60 Z3077 60) u64 64),Z4452⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4960 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,Z6260,Z1311,Z1311⟩,(R u106 Z2279 106),Z3575⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5113 u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1498 93),(R (R Z6700 u55 55) u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2506 113),Z3878⟩,⟨⟨Z570,(R (R Z5421 u86 86) u87 87),Z570,Z570⟩,⟨Z1815,(R (R Z7289 u55 55) u64 64),Z1815,Z1815⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z4210 u96 96)⟩,⟨⟨Z789,(R Z5603 u96 96),Z789,Z789⟩,⟨(R u56 Z2042 56),(R Z7737 u55 55),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4986,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1370,(R (R Z6346 u64 64) u80 80),Z1370,Z1370⟩,(R u109 Z2319 109),Z3642⟩,⟨⟨Z462,(R Z5142 u96 96),Z462,Z462⟩,⟨Z1553,(R (R Z6789 u55 55) u80 80),Z1553,Z1553⟩,(R u49 Z2525 49),(R Z4063 u86 86)⟩,⟨⟨Z593,(R (R Z5455 u86 86) u96 96),Z593,Z593⟩,⟨Z1832,(R (R Z7449 u55 55) u80 80),Z1832,Z1832⟩,(R u60 Z2950 60),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z901,Z5667,Z901,Z901⟩,⟨(R u106 Z2177 106),Z7776,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3335,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z5805,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2224,(R Z7819 u55 55),Z2224,Z2224⟩,Z3456⟩,⟨⟨(R u65 Z227 65),Z5045,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1429 60),(R Z6532 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 (R u106 Z2362 106) 109),Z3758⟩,⟨⟨Z512,(R Z5222 u87 87),Z512,Z512⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6862 u64 64),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u49 Z2591 49),Z4116⟩,⟨⟨Z671,(R Z5522 u87 87),Z671,Z671⟩,⟨Z1924,(R (R Z7483 u55 55) u80 80),Z1924,Z1924⟩,(R u60 Z3054 60),Z4422⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4926 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1172 u24 24) u55 55),(R Z6154 u55 55),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,(R u60 Z2252 60),Z3527⟩,⟨⟨Z291,(R Z5092 u86 86),Z291,Z291⟩,⟨(R (R u29 Z1483 29) u61 61),Z6644,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2467,Z3854⟩,⟨⟨Z550,(R Z5263 u96 96),Z550,Z550⟩,⟨(R u106 Z1756 106),(R Z7023 u55 55),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2743,Z4166⟩,⟨⟨Z767,(R Z5572 u87 87),Z767,Z767⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),Z7715,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,Z3158,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4967 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,(R Z6310 u80 80),Z1349,Z1349⟩,(R Z2293 u124 124),Z3613⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5118,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u29 Z1502 29),(R Z6749 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2510 113),Z3882⟩,⟨⟨Z576,(R Z5431 u86 86),Z576,Z576⟩,⟨Z1820,(R Z7349 u55 55),Z1820,Z1820⟩,(R (R (R Z2839 u87 87) u103 103) u127 127),Z4216⟩,⟨⟨(R Z799 u8 8),Z5620,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u72 Z2069 72),Z7748,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4993,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1383,Z6416,Z1383,Z1383⟩,(R u109 Z2323 109),Z3672⟩,⟨⟨(R Z485 u42 42),Z5155,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6835 u55 55),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2530 49),(R Z4077 u96 96)⟩,⟨⟨Z601,(R Z5468 u86 86),Z601,Z601⟩,⟨Z1836,(R Z7455 u80 80),Z1836,Z1836⟩,Z2979,(R (R Z4327 u86 86) u96 96)⟩,⟨⟨(R u84 Z924 84),Z5678,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u106 Z2184 106),Z7782,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3351,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4908,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z5968,Z1101,Z1101⟩,⟨Z2236,(R Z7828 u55 55),Z2236,Z2236⟩,Z3464⟩,⟨⟨Z247,Z5060,Z247,Z247⟩,⟨(R u84 Z1447 84),Z6548,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2409 109),Z3763⟩,⟨⟨Z522,(R Z5230 u87 87),Z522,Z522⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6868 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),(R Z4130 u86 86)⟩,⟨⟨Z695,(R Z5530 u87 87),Z695,Z695⟩,⟨Z1945,(R Z7542 u55 55),Z1945,Z1945⟩,(R u60 Z3061 60),(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4932,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1260 29),Z6208,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u60 Z2262 60),Z3533⟩,⟨⟨(R u39 Z315 39),(R Z5100 u86 86),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1487 93),(R Z6670 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2475,Z3861⟩,⟨⟨Z557,Z5275,Z557,Z557⟩,⟨(R u39 Z1782 39),(R Z7154 u55 55),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u56 Z2750 56),Z4171⟩,⟨⟨(R Z774 u80 80),Z5588,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2030,(R Z7728 u55 55),Z2030,Z2030⟩,(R Z3183 u61 61),Z4490⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4973 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,(R Z6318 u80 80),Z1356,Z1356⟩,(R u45 Z2306 45),Z3617⟩,⟨⟨(R u1 Z408 1),(R Z5127 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),Z6766,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2514 113),Z3886⟩,⟨⟨Z580,(R Z5437 u86 86),Z580,Z580⟩,⟨Z1824,(R (R Z7419 u55 55) u80 80),Z1824,Z1824⟩,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),Z4232⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5645,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z2096 45),(R Z7755 u55 55),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3317,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5002 u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1410,Z6444,Z1410,Z1410⟩,(R u45 Z2331 45),Z3680⟩,⟨⟨Z491,Z5178,Z491,Z491⟩,⟨(R u29 Z1567 29),Z6842,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2551 113),Z4083⟩,⟨⟨(R Z612 u80 80),(R Z5479 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1847,(R Z7462 u80 80),Z1847,Z1847⟩,Z2999,(R Z4347 u86 86)⟩,⟨⟨(R Z960 u20 20),(R Z5708 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u106 Z2188 106),(R (R Z7793 u55 55) u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3359,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4912,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),Z5996,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2240,(R (R Z7839 u55 55) u64 64),Z2240,Z2240⟩,Z3489⟩,⟨⟨Z267,Z5064,Z267,Z267⟩,⟨(R u29 Z1469 29),(R Z6568 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2446,Z3773⟩,⟨⟨Z541,Z5237,Z541,Z541⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6874 u55 55),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2628,Z4140⟩,⟨⟨(R Z720 u80 80),(R (R Z5537 u87 87) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1969,(R Z7628 u55 55),Z1969,Z1969⟩,(R u60 Z3068 60),Z4446⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4954 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),(R Z6234 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u106 Z2272 106),Z3542⟩,⟨⟨(R u39 Z320 39),(R Z5105 u87 87),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1491 93),(R Z6693 u55 55),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2485 u80 80),Z3874⟩,⟨⟨Z565,Z5301,Z565,Z565⟩,⟨Z1800,(R Z7195 u80 80),Z1800,Z1800⟩,(R (R Z2782 u86 86) u120 120),(R Z4195 u86 86)⟩,⟨⟨Z781,Z5596,Z781,Z781⟩,⟨(R u39 Z2035 39),(R Z7732 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3209,Z4506⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4980 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,(R Z6328 u80 80),Z1360,Z1360⟩,(R u109 Z2315 109),Z3632⟩,⟨⟨(R u65 Z447 65),Z5133,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1510 29),(R Z6783 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2518 113),Z4054⟩,⟨⟨Z584,(R Z5445 u86 86),Z584,Z584⟩,⟨Z1828,(R Z7444 u80 80),Z1828,Z1828⟩,(R u113 Z2921 113),Z4246⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5658 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2128 109),Z7769,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3323,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),(R Z5010 u96 96),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1414,Z6508,Z1414,Z1414⟩,(R u45 Z2338 45),Z3719⟩,⟨⟨Z497,(R Z5209 u86 86),Z497,Z497⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6848,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R u113 Z2555 113),Z4098⟩,⟨⟨(R Z617 u80 80),(R Z5509 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1866,(R Z7468 u80 80),Z1866,Z1866⟩,(R u60 Z3009 60),(R Z4351 u86 86)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5719 u96 96),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2203,Z7801,Z2203,Z2203⟩,Z3412,Z4615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z5745 u96 96),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z2214 u47 47),(R Z7813 u55 55),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3451⟩,⟨⟨(R u1 Z200 1),Z5024,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u60 Z1423 60),Z6526,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2359 109),Z3739⟩,⟨⟨Z502,(R Z5216 u86 86),Z502,Z502⟩,⟨(R Z1629 u64 64),Z6856,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2578 49),Z4104⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5516 u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7478 u64 64) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z3049 u124 124),(R (R Z4379 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4923 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,Z6024,Z1160,Z1160⟩,Z2249,Z3500⟩,⟨⟨(R u72 Z284 72),(R Z5089 u86 86),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1475 29),(R Z6598 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨⟨Z546,(R Z5258 u96 96),Z546,Z546⟩,⟨(R u106 Z1749 106),(R (R Z6942 u55 55) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2714 113),Z4151⟩,⟨⟨(R Z747 u47 47),(R Z5549 u87 87),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1975,(R Z7711 u64 64),Z1975,Z1975⟩,(R u109 (R u93 Z3141 93) 109),Z4463⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4961 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1316,Z6272,Z1316,Z1316⟩,(R u106 Z2281 106),Z3589⟩,⟨⟨(R u72 Z383 72),Z5115,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1499 93),Z6704,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2507 113),Z3879⟩,⟨⟨Z571,(R (R Z5422 u86 86) u87 87),Z571,Z571⟩,⟨(R Z1817 u103 103),(R Z7292 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4211 u96 96)⟩,⟨⟨Z790,(R Z5606 u96 96),Z790,Z790⟩,⟨(R u56 Z2044 56),Z7741,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4989,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1374,(R (R Z6348 u64 64) u80 80),Z1374,Z1374⟩,(R u109 Z2320 109),Z3644⟩,⟨⟨Z471,(R Z5143 u96 96),Z471,Z471⟩,⟨(R u29 Z1554 29),(R Z6802 u55 55),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2526 49),(R Z4065 u87 87)⟩,⟨⟨Z594,(R (R Z5458 u86 86) u96 96),Z594,Z594⟩,⟨Z1833,(R (R Z7452 u64 64) u80 80),Z1833,Z1833⟩,(R u60 Z2959 60),(R Z4318 u86 86)⟩,⟨⟨(R Z906 u20 20),Z5670,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u106 Z2178 106),Z7777,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3337,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4904,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),Z5809,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2225,(R Z7823 u55 55),Z2225,Z2225⟩,Z3458⟩,⟨⟨(R u65 Z232 65),Z5049,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1432 60),Z6536,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2363 109),Z3759⟩,⟨⟨Z516,(R Z5223 u87 87),Z516,Z516⟩,⟨Z1659,Z6863,Z1659,Z1659⟩,(R u113 Z2603 113),Z4122⟩,⟨⟨Z682,(R Z5523 u87 87),Z682,Z682⟩,⟨Z1936,(R (R Z7484 u55 55) u80 80),Z1936,Z1936⟩,(R u60 Z3055 60),Z4424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4927,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1173 u24 24) u55 55),Z6184,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,(R u60 Z2259 60),Z3528⟩,⟨⟨(R Z298 u86 86),(R Z5093 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u93 Z1484 93),Z6648,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2469,Z3858⟩,⟨⟨Z551,(R Z5266 u96 96),Z551,Z551⟩,⟨Z1761,(R Z7032 u55 55),Z1761,Z1761⟩,(R u56 Z2747 56),Z4167⟩,⟨⟨(R Z771 u80 80),(R Z5575 u87 87),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z7716,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,(R (R Z3180 u61 61) u64 64),(R Z4471 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4968 u87 87) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1353,(R Z6312 u80 80),Z1353,Z1353⟩,(R u45 Z2298 45),Z3614⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5121,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u29 Z1503 29),Z6753,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2511 113),Z3883⟩,⟨⟨Z577,(R (R Z5432 u86 86) u96 96),Z577,Z577⟩,⟨Z1821,(R Z7373 u55 55),Z1821,Z1821⟩,(R u56 Z2852 56),Z4219⟩,⟨⟨(R Z802 u8 8),Z5623,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u72 Z2071 72),Z7749,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4529 u96 96)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4996,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1407,Z6424,Z1407,Z1407⟩,(R u109 Z2325 109),Z3675⟩,⟨⟨Z486,Z5159,Z486,Z486⟩,⟨(R u29 Z1564 29),Z6839,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49),(R Z4078 u96 96)⟩,⟨⟨Z605,(R Z5471 u86 86),Z605,Z605⟩,⟨Z1837,(R (R Z7457 u55 55) u80 80),Z1837,Z1837⟩,Z2990,(R (R Z4328 u86 86) u96 96)⟩,⟨⟨(R Z934 u86 86),Z5693,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u106 Z2185 106),(R Z7783 u55 55),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3352,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4909,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z5980,Z1112,Z1112⟩,⟨Z2237,(R (R Z7829 u55 55) u64 64),Z2237,Z2237⟩,Z3465⟩,⟨⟨Z255,Z5061,Z255,Z255⟩,⟨(R u84 Z1453 84),Z6552,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2412 109),Z3764⟩,⟨⟨Z531,(R Z5233 u87 87),Z531,Z531⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6869,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2615 113),(R Z4131 u86 86)⟩,⟨⟨Z696,(R (R Z5532 u87 87) u96 96),Z696,Z696⟩,⟨Z1948,(R Z7548 u55 55),Z1948,Z1948⟩,(R u60 Z3062 60),Z4431⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4935,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1261 29),Z6212,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R Z2264 u42 42),Z3536⟩,⟨⟨(R u39 Z316 39),(R Z5102 u87 87),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1488 93),(R Z6672 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2478,Z3866⟩,⟨⟨Z560,Z5279,Z560,Z560⟩,⟨(R u39 Z1783 39),(R Z7159 u55 55),(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2754,Z4172⟩,⟨⟨Z776,Z5589,Z776,Z776⟩,⟨(R u39 Z2031 39),(R (R Z7729 u55 55) u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3195,Z4494⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4974 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R Z6320 u80 80),Z1357,Z1357⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3618⟩,⟨⟨Z429,Z5128,Z429,Z429⟩,⟨(R u29 Z1507 29),Z6770,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2515 113),Z3938⟩,⟨⟨Z581,(R Z5438 u86 86),Z581,Z581⟩,⟨Z1825,(R Z7437 u80 80),Z1825,Z1825⟩,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),Z4234⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5653 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7764 u55 55),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3318,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5003 u96 96),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1411,Z6496,Z1411,Z1411⟩,(R u45 Z2332 45),Z3684⟩,⟨⟨(R u106 Z492 106),Z5181,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6843,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2552 113),Z4084⟩,⟨⟨(R Z613 u80 80),(R Z5494 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1848,(R Z7463 u80 80),Z1848,Z1848⟩,(R u63 (R u60 Z3005 60) 63),(R Z4348 u86 86)⟩,⟨⟨(R u84 Z971 84),(R Z5711 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2189,(R Z7796 u64 64),Z2189,Z2189⟩,Z3372,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4915,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z6004,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2241,(R Z7844 u55 55),Z2241,Z2241⟩,Z3491⟩,⟨⟨(R Z270 u8 8),Z5067,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1470 29),Z6576,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2453,Z3823⟩,⟨⟨Z542,Z5238,Z542,Z542⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6877 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 (R u56 Z2633 56) 60),Z4142⟩,⟨⟨(R Z721 u80 80),(R (R Z5540 u87 87) u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1971,(R Z7701 u55 55),Z1971,Z1971⟩,(R u60 Z3072 60),Z4447⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4955 u86 86) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,Z6244,Z1307,Z1307⟩,Z2273,Z3543⟩,⟨⟨(R u72 Z328 72),(R Z5106 u87 87),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1492 93),(R Z6696 u55 55),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2486 u80 80),Z3875⟩,⟨⟨Z567,Z5305,Z567,Z567⟩,⟨(R Z1812 u103 103),Z7241,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2783 u86 86) u120 120),Z4202⟩,⟨⟨Z783,(R Z5598 u96 96),Z783,Z783⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7733,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z4508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4981,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R (R Z6333 u55 55) u80 80),Z1362,Z1362⟩,(R u109 Z2316 109),Z3633⟩,⟨⟨Z455,Z5136,Z455,Z455⟩,⟨(R u93 Z1532 93),(R Z6784 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2519 113),Z4055⟩,⟨⟨Z585,(R Z5448 u86 86),Z585,Z585⟩,⟨Z1829,(R Z7445 u80 80),Z1829,Z1829⟩,(R u113 Z2933 113),Z4247⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z2166 106),Z7770,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3325,(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5012,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1416,Z6512,Z1416,Z1416⟩,(R u45 Z2339 45),Z3722⟩,⟨⟨(R u106 Z498 106),(R Z5210 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1612,Z6849,Z1612,Z1612⟩,(R u113 Z2556 113),Z4099⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5510 u87 87) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1867,(R Z7469 u80 80),Z1867,Z1867⟩,(R u63 Z3018 63),(R Z4352 u86 86)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5720 u96 96),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2209,(R Z7802 u64 64),Z2209,Z2209⟩,Z3413,Z4675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21507 ok21507)
