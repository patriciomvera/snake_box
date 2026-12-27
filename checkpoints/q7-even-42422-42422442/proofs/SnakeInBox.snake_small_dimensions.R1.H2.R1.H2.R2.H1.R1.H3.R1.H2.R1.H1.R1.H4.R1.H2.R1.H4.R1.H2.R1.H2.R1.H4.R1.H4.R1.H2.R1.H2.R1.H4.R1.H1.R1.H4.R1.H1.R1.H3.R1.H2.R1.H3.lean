import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s40651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986667575) (lf 828759099465728036) (lf 57349)) (node (lf 100616656707719) (lf 94562496643102) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074925) (lf 963864884028997662) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 882790749048438804) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7305658333200028598407) (lf 3211529) (lf 936849889374634040) (lf 7305658333200028598407)) (node (lf 11068532857727317475340) (lf 864791188510081078) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 125907840344261) (lf 8264952085320225423400) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 6789032397843495747592) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745222791) (lf 3547567) (lf 8707836088069808390212) (lf 11745222791)) (node (lf 1080961229026328744) (lf 95660598870032) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 128107132035209) (lf 9297969756748374245422) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 8560027917512914272268) (lf 15638257863) (lf 15638257863))) (node (node (lf 1261056277933621256) (lf 3449251) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 135801968418983) (lf 1008918473160097808) (lf 135801968418983) (lf 135801968418983)) (node (lf 53331750395921) (lf 8855401025763917086774) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 792723704303091732) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1335435) (lf 7852597305) (lf 8781478931584518651940) (lf 1335435)) (node (lf 31338833158153) (lf 131948912074782) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564735) (lf 963869282075574302) (lf 1564735) (lf 1564735)) (node (lf 729175) (lf 1044925283906158628) (lf 729175) (lf 729175))) (node (node (lf 109962438189190) (lf 3375389) (lf 972891880533196880) (lf 109962438189190)) (node (lf 103915460010125) (lf 1080969474624847936) (lf 103915460010125) (lf 103915460010125)) (node (lf 127007083520135) (lf 9298077839840896450600) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 7969732104954111623176) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3490125) (lf 9003056057440805912656) (lf 14161207443)) (node (lf 1482805) (lf 963862685005709328) (lf 1482805) (lf 1482805)) (node (lf 15772246155) (lf 7896125293534955274286) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 8707836057283482812428) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14832607389) (lf 94568939094032) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 1080949679992324124) (lf 35737953558569) (lf 35737953558569)) (node (lf 16175079633) (lf 8855446067257749012544) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946281) (lf 7969822183543728963604) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 9463472261) (lf 16980484317) (lf 7969930278730879074340) (lf 9463472261)) (node (lf 101716705222821) (lf 783720904101576748) (lf 101716705222821) (lf 101716705222821)) (node (lf 1441187619047702584) (lf 918844280247222302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1007711) (lf 129754184507500) (lf 1007711) (lf 1007711))) (node (node (lf 15944059559941) (lf 3211559) (lf 7674728341350577111096) (lf 15944059559941)) (node (lf 11142328842320922066958) (lf 1008918473160097827) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933703852101) (lf 7896017206044386557996) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 7305793433487435923464) (lf 7315726437) (lf 7315726437))) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 900815587817930768) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306155323589) (lf 7379562419573154644020) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 8707601871202370748430) (lf 16040943787) (lf 16040943787))) (node (node (lf 417827) (lf 117653516083216) (lf 417827) (lf 417827)) (node (lf 101717107974313) (lf 8264925057125391384604) (lf 101717107974313) (lf 101717107974313)) (node (lf 14161584277) (lf 9298239989218691383372) (lf 14161584277) (lf 14161584277)) (node (lf 16175177961) (lf 882802294054748182) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1543626759) (lf 16175079617) (lf 936845490657034278) (lf 1543626759)) (node (lf 1400875) (lf 963865983540813870) (lf 1400875) (lf 1400875)) (node (lf 1581233) (lf 6641602578033813061672) (lf 1581233) (lf 1581233)) (node (lf 8389369885) (lf 1044943975603830854) (lf 8389369885) (lf 8389369885))) (node (node (lf 918820095354028164) (lf 3375413) (lf 8707908139066776682552) (lf 918820095354028164)) (node (lf 8781505959783715651750) (lf 1135030262339436640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147973) (lf 8855337969871575646252) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 9076861008551869251592) (lf 15906676901) (lf 15906676901))) (node (node (lf 117659959222418) (lf 3244399) (lf 117659959222418) (lf 117659959222418)) (node (lf 30239992635415) (lf 963870381587218448) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027382927) (lf 8855446060660679245876) (lf 14027382927) (lf 14027382927)) (node (lf 132507057823917) (lf 8560117990604973473806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 125906229502117) (lf 864776894858919964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 9298239962830412316700) (lf 1564861) (lf 1564861)) (node (lf 1098999269451923604) (lf 1062934733338279944) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880243) (lf 9002947939163911618582) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 155659) (lf 16577781975) (lf 972874287541846052) (lf 155659)) (node (lf 6715398561535624495238) (lf 98960543219742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8389107757) (lf 810743593928343582) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164759) (lf 747682760361295894) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 1140924421) (lf 3195149) (lf 1071957878195994680) (lf 1140924421)) (node (lf 97318390292645) (lf 1080963977066709046) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369609413) (lf 7379517376979811090472) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401323098192) (lf 792714907404632072) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 44531361898505) (lf 3293509) (lf 9076861041537218084932) (lf 44531361898505)) (node (lf 1466419) (lf 109955994861584) (lf 1466419) (lf 1466419)) (node (lf 8560226109437932765320) (lf 8855256906177794457646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 792724803277864972) (lf 16040911015) (lf 16040911015))) (node (node (lf 1286299) (lf 3375485) (lf 1286299) (lf 1286299)) (node (lf 135802505322647) (lf 1080981565829988368) (lf 135802505322647) (lf 135802505322647)) (node (lf 62127843385361) (lf 9298239977124063477814) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 7674584206371291693076) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 7158066364012550996100) (lf 1693418338862694456) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 783718705078321192) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4228309039) (lf 864791188308672542) (lf 4228309039) (lf 4228309039)) (node (lf 15101272279) (lf 96768164585510) (lf 15101272279) (lf 15101272279))) (node (node (lf 9597722763) (lf 3359007) (lf 1098992670099800144) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 918844280247222307) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 8855446054063609479208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 7969741112153366380552) (lf 1876131) (lf 1876131))) (node (node (lf 3556941843) (lf 3359063) (lf 9003056061838852423768) (lf 3556941843)) (node (lf 31339638464533) (lf 783720896249823248) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928820162573) (lf 8265105211006091182126) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 792714907807285262) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10551960982613777399830) (lf 100060054863888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825655849) (lf 9297915703657241051164) (lf 3825655849) (lf 3825655849)) (node (lf 1080987069898653896) (lf 9298077857433082495048) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992464) (lf 792723704437309462) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 10000375941) (lf 2023615) (lf 9002947946860493013028) (lf 10000375941)) (node (lf 128105521160357) (lf 864785697394393132) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691389105) (lf 1135017065582231582) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810635) (lf 135251742646390) (lf 1810635) (lf 1810635))) (node (node (lf 42334217707533) (lf 3326247) (lf 7969885253729721565240) (lf 42334217707533)) (node (lf 97318524510351) (lf 1135019267223158860) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166948361) (lf 7527091331768779194412) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 9002893888271801679880) (lf 7852630117) (lf 7852630117))) (node (node (lf 5838725143) (lf 3162467) (lf 5838725143) (lf 5838725143)) (node (lf 134702322458773) (lf 1080959575597105168) (lf 134702322458773) (lf 134702322458773)) (node (lf 130306960629957) (lf 8855301945472603127860) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 792724803412082702) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1466531) (lf 138549404860432) (lf 1466531) (lf 1466531)) (node (lf 105565532897460) (lf 7379517370382741323804) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832836757) (lf 9298240000213807661152) (lf 14832836757) (lf 14832836757)) (node (lf 16175177905) (lf 1044931880640380950) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4764917767) (lf 3195139) (lf 1098975077242667046) (lf 4764917767)) (node (lf 7181033515) (lf 1135002774548742190) (lf 7181033515) (lf 7181033515)) (node (lf 680003) (lf 8264916056523206393896) (lf 680003) (lf 680003)) (node (lf 15101304989) (lf 1062963871671484496) (lf 15101304989) (lf 15101304989))) (node (node (lf 918828892453707908) (lf 3408183) (lf 9076861034940148318264) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 85763920461840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455614601) (lf 9298077842039919706156) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 1543675913) (lf 3375473) (lf 1543675913) (lf 1543675913)) (node (lf 93696104703966975552176150) (lf 900825483422728208) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16040681615) (lf 7527136373262611120182) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 8707800029585975410702) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8412490009117514285188) (lf 918823944650850332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 900812289282998302) (lf 1564851) (lf 1564851)) (node (lf 48934106488855) (lf 96767426265100) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679221) (lf 9076770944255903072278) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1204357) (lf 1112522164304265398) (lf 1098975077108449316) (lf 1204357)) (node (lf 8486322024707295297670) (lf 105557613084702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559197) (lf 963865983540641822) (lf 12953559197) (lf 12953559197)) (node (lf 1108004270019068054) (lf 1044920335768289302) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 4899282953) (lf 3244303) (lf 972885283463430212) (lf 4899282953)) (node (lf 130303739125925) (lf 900825489529700416) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504451858498) (lf 9297978760649094119464) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843417) (lf 792716006916276232) (lf 1843417) (lf 1843417))) (node (node (lf 1225023080250851336) (lf 3227975) (lf 9002947965552190685254) (lf 1225023080250851336)) (node (lf 92487031301390908245950482) (lf 131948911771664) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1044931879969292300) (lf 1908841) (lf 1908841))) (node (node (lf 10478020865789331144716) (lf 3473789) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653869361651925142) (lf 1135039055815114768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12396716465226405969936) (lf 8855337980866691924032) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958123) (lf 9076536755975767752724) (lf 1958123) (lf 1958123)))) (node (node (node (lf 2483101701) (lf 1007723) (lf 9076680879959936892964) (lf 2483101701)) (node (lf 92919941079177) (lf 900812295390167080) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575599) (lf 1008906378532012062) (lf 12953575599) (lf 12953575599)) (node (lf 123159866687688) (lf 1062940781927301158) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 13624270987) (lf 3490079) (lf 1108004267401068632) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 963880282359513160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 6715398563727063498796) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 936845488643768328) (lf 1892515) (lf 1892515))) (node (node (lf 3556941829) (lf 3539287) (lf 9076897081329353392216) (lf 3556941829)) (node (lf 93091568025198314593337380) (lf 918828887084204048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827885064449117683724) (lf 9298167915131978907694) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110232232) (lf 6125057700878335901710) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1835164) (lf 109962102112272) (lf 1835164) (lf 1835164)) (node (lf 3825639465) (lf 7084324429206577840156) (lf 3825639465) (lf 3825639465)) (node (lf 1728659) (lf 8855446071655795523656) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921232) (lf 7674584207470803320854) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 13221666949) (lf 2072801) (lf 8781623046772594769956) (lf 13221666949)) (node (lf 128104984289417) (lf 963864889196724268) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115557171377) (lf 1135019264605519902) (lf 106115557171377) (lf 106115557171377)) (node (lf 1663131) (lf 1062950677531951160) (lf 1663131) (lf 1663131))) (node (node (lf 81000834017446539126980612) (lf 3375405) (lf 8560226100085774745656) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 1080981565829988419) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729796874249) (lf 9297978762848117375020) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 9002902895471056437256) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830836371475) (lf 3178857) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 918833285130780688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117504253868195217548) (lf 9298059832039456702516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 972874286065451022) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88255274414891845003001860) (lf 756690503801831452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516157) (lf 8265042150715703230492) (lf 516157) (lf 516157)) (node (lf 16443482309) (lf 738675560167014408) (lf 16443482309) (lf 16443482309)) (node (lf 16174948529) (lf 7305739397988488773654) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 7674728331454972461094) (lf 11208302727)) (node (lf 15772000427) (lf 918833290969448500) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 6715398561528040243240) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 1062977065811017832) (lf 16980353229) (lf 16980353229))) (node (node (lf 17043571204103) (lf 3473723) (lf 8560181070686570725444) (lf 17043571204103)) (node (lf 106114751783081) (lf 900805692213133328) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311039013061) (lf 8855446056262632734764) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986864231) (lf 7969669056758351577100) (lf 7986864231) (lf 7986864231))) (node (node (lf 5972877321) (lf 3482023) (lf 5972877321) (lf 5972877321)) (node (lf 135802102669491) (lf 1080969471201902608) (lf 135802102669491) (lf 135802102669491)) (node (lf 130855844003982) (lf 8265042165009354391606) (lf 130855844003982) (lf 130855844003982)) (node (lf 8855504637150434525356) (lf 9076770939857856561166) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30239724216359) (lf 963856087936163868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466523) (lf 1080956277062172702) (lf 1466523) (lf 1466523)) (node (lf 103366625961301253300994070) (lf 936833944174329870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662517) (lf 7231871364596804927524) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204359) (lf 7986815065) (lf 7674674287159932289060) (lf 1204359)) (node (lf 57727112241189) (lf 117658683621406) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091061) (lf 819754091852234782) (lf 16980091061) (lf 16980091061)) (node (lf 6510288983) (lf 828752501791981604) (lf 6510288983) (lf 6510288983))) (node (node (lf 92368171745412) (lf 3490065) (lf 972886382975057990) (lf 92368171745412)) (node (lf 130304007577765) (lf 963875879145439267) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736550504384708614) (lf 7527172394363048755240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827459) (lf 6125057697579801018376) (lf 827459) (lf 827459))) (node (node (lf 10134659219) (lf 3539273) (lf 8707836094666878156880) (lf 10134659219)) (node (lf 12282388627) (lf 810740295393411088) (lf 12282388627) (lf 12282388627)) (node (lf 15772262603) (lf 7896107279136445759534) (lf 15772262603) (lf 15772262603)) (node (lf 7584161833) (lf 7674674273965792755724) (lf 7584161833) (lf 7584161833))) (node (node (lf 12684861589) (lf 85766403489808) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 864776894657314844) (lf 1515577) (lf 1515577)) (node (lf 15101206733) (lf 8855355995265201438784) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 936845489449074708) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630618117) (lf 14020088513050675216444) (lf 8707755005684329529380) (lf 4630618117)) (node (lf 128104984289447) (lf 1008898686447255592) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564847) (lf 918839882200645662) (lf 1564847) (lf 1564847)) (node (lf 1007709) (lf 108863463579718) (lf 1007709) (lf 1007709))) (node (node (lf 24740152582155) (lf 3227941) (lf 1099008063262589036) (lf 24740152582155)) (node (lf 61027123585063) (lf 1135017068199903304) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120453641) (lf 8855220876281263800364) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626117) (lf 3318163) (lf 9076897092324469669996) (lf 99516339626117)) (node (lf 134702591025331) (lf 1135001672419213328) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724082885) (lf 7896026217641687826484) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 7305649321597894688782) (lf 16040960235) (lf 16040960235))) (node (node (lf 15033958556) (lf 112155286855696) (lf 15033958556) (lf 15033958556)) (node (lf 4362543145) (lf 8264916049926136627228) (lf 4362543145) (lf 4362543145)) (node (lf 14564352197) (lf 8855401037858544992332) (lf 14564352197) (lf 14564352197)) (node (lf 132507192074449) (lf 8781388851895389683734) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1006706695) (lf 1843393) (lf 9076861023945032040484) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 1135001675037114412) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1581245) (lf 1080987063388209182) (lf 1581245) (lf 1581245)) (node (lf 8389402717) (lf 972885282054144068) (lf 8389402717) (lf 8389402717))) (node (node (lf 112710479093893) (lf 3359023) (lf 8560262128882793775160) (lf 112710479093893)) (node (lf 131404458746023) (lf 1080987063388209187) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485877768) (lf 8855301941074556616748) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477))) (node (node (lf 118209782145171) (lf 3342697) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796967) (lf 1135006070465789968) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027415751) (lf 9298077846437966217268) (lf 14027415751) (lf 14027415751)) (node (lf 68726792233005) (lf 1098975075632054286) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 125905692598437) (lf 783712101566103580) (lf 125905692598437) (lf 125905692598437)) (node (lf 516139) (lf 9298077833243826683932) (lf 516139) (lf 516139)) (node (lf 1098999269854691524) (lf 882790748243132424) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7718199347) (lf 8781478923887937257494) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 9002947947960004640806) (lf 13355835527)) (node (lf 1417261) (lf 1008905279020490804) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 9297942731852075089960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 1108015261108060268) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603750407) (lf 3440961) (lf 8707800059272789360708) (lf 25840603750407)) (node (lf 132503030833321) (lf 1080949679992307728) (lf 132503030833321) (lf 132503030833321)) (node (lf 119310502109321) (lf 7527082325669036064814) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 7231862344203410636812) (lf 7986798631) (lf 7986798631))) (node (node (lf 5973155861) (lf 3252619) (lf 5973155861) (lf 5973155861)) (node (lf 101717107859607) (lf 1008916274136809488) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750395977) (lf 8265060179407863906358) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 6789077440436839301140) (lf 1957999) (lf 1957999))) (node (node (lf 88859811120685952352403462) (lf 1134992876326379548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575925) (lf 819749693805658142) (lf 4362575925) (lf 4362575925)) (node (lf 103367511432038389123694614) (lf 738675560972320788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 8560036937906308562980) (lf 1135041812513980596) (lf 1135041812513980596)))))) (node (node (node (node (node (lf 90117) (lf 16577880279) (lf 882802294994272292) (lf 90117)) (node (lf 127005875314855) (lf 95668450738206) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074909) (lf 1008900880973791262) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415255) (lf 1044920335634071572) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 1122313) (lf 3293449) (lf 972878686393663544) (lf 1122313)) (node (lf 11068532865973856059404) (lf 900819991971561526) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 112713432342661) (lf 8855247895680004816936) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 792711608869699592) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95667109314694) (lf 3178821) (lf 9002983993249698086980) (lf 95667109314694)) (node (lf 1080969475564880044) (lf 98959536406544) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 128107668906121) (lf 7527091332868290822190) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 8781388846397831544844) (lf 15638257831) (lf 15638257831))) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (node (lf 135801968418967) (lf 1080976068271767568) (lf 135801968418967) (lf 135801968418967)) (node (lf 62127843418129) (lf 9298122883533751631926) (lf 62127843418129) (lf 62127843418129)) (node (lf 1648379043718676526) (lf 6789140490831622602772) (lf 1648379043718676526) (lf 1648379043718676526)))) (node (node (node (lf 1597579) (lf 7852466233) (lf 9002839860469435924516) (lf 1597579)) (node (lf 57728185999397) (lf 138549404860446) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592311) (lf 1008905279020367902) (lf 4362592311) (lf 4362592311)) (node (lf 6510288969) (lf 1062939682415673380) (lf 6510288969) (lf 6510288969))) (node (node (lf 109962438189188) (lf 3391773) (lf 1044949474571255888) (lf 109962438189188)) (node (lf 130304812884133) (lf 1080969471201927232) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503909063) (lf 8265105207707556298792) (lf 15503909063) (lf 15503909063)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 9003074071839315427408) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 1008898681950502928) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679437) (lf 8265060175009817395246) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 9003074034455920082956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 8117414155484147122316) (lf 95668450738192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543159) (lf 1134992876326076444) (lf 4362543159) (lf 4362543159)) (node (lf 123709085556937) (lf 9298239982621621616704) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 7969930269934786052116) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10000343173) (lf 16980484285) (lf 8560226089090658467876) (lf 10000343173)) (node (lf 97318121808009) (lf 878297596391964716) (lf 97318121808009) (lf 97318121808009)) (node (lf 175926223028284) (lf 963880277192015902) (lf 175926223028284) (lf 175926223028284)) (node (lf 680011) (lf 130853696135278) (lf 680011) (lf 680011))) (node (node (lf 42332338626565) (lf 3227943) (lf 8560172056890246201400) (lf 42332338626565)) (node (lf 11142328850567594852366) (lf 1008918477656555596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874309) (lf 8264952087519248678956) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080563219) (lf 3490145) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025317) (lf 918829986595848208) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912724033677) (lf 7527136372163099492404) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458493610) (lf 8781388847497343172622) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1351843) (lf 123156241842192) (lf 1351843) (lf 1351843)) (node (lf 106115288719529) (lf 8855220867485170778140) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443400341) (lf 8855446079352376918102) (lf 16443400341) (lf 16443400341)) (node (lf 132507057856721) (lf 891809493309505558) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2617368583) (lf 138554573062336) (lf 972874287676063782) (lf 2617368583)) (node (lf 3154485291) (lf 1008901980485435427) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 6715389554328785485864) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 1062958374113345606) (lf 1843421) (lf 1843421))) (node (node (lf 918828891447050372) (lf 3391797) (lf 9003056044246666379320) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 1135030259721961539) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 110514274869385) (lf 9298059827641410191404) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 6051171644292049518604) (lf 16443547845) (lf 16443547845))) (node (node (lf 963870385950048390) (lf 3285391) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424633159703) (lf 1008906378532012048) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040730767) (lf 9298167918430513791028) (lf 16040730767) (lf 16040730767)) (node (lf 132507057627309) (lf 9002839848374808018958) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 125906229436549) (lf 900809546141335580) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548467) (lf 774711497837576222) (lf 1548467) (lf 1548467)) (node (lf 1098999269854576788) (lf 1098963530357309448) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1108019665060905138) (lf 8560262110191096102934) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 1044931881579905060) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 100066497314846) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389107741) (lf 864786790262095902) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 96767426347030) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 2751537157) (lf 3244301) (lf 1098979475960266808) (lf 2751537157)) (node (lf 97318390292621) (lf 1080963973643788342) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758931077) (lf 7527091329569755938856) (lf 13758931077) (lf 13758931077)) (node (lf 1843421) (lf 6789068426640514777096) (lf 1843421) (lf 1843421))) (node (node (lf 44531361882121) (lf 3342661) (lf 7969930297422576746566) (lf 44531361882121)) (node (lf 3691421747) (lf 112155286552592) (lf 3691421747) (lf 3691421747)) (node (lf 8560262138234951729288) (lf 9297978763947629002798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 828759097855115276) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269907) (lf 3391869) (lf 1269907) (lf 1269907)) (node (lf 135801968320663) (lf 1135024762163740688) (lf 135801968320663) (lf 135801968320663)) (node (lf 62128917192721) (lf 7527172407557188288576) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974511) (lf 7969732111551181389844) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1089541) (lf 1693418338057388088) (lf 7969876235535350530084) (lf 1089541)) (node (lf 10920940896786378424328) (lf 810740302842593320) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4228309023) (lf 900819985864507422) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 828753601303609382) (lf 14564384969) (lf 14564384969))) (node (node (lf 11476770955) (lf 3408159) (lf 1044953872617767000) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 918844286085726280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 9298167911833444024360) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465171) (lf 3408215) (lf 9076843038133824847960) (lf 29139004465171)) (node (lf 64325255864357) (lf 810742494416699408) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928551661581) (lf 8855401021365870575662) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461608) (lf 6051207674188580175886) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10551960982613777399822) (lf 105564055535632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 466999) (lf 6420241642551826022428) (lf 466999) (lf 466999)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 6789140491931134230550) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 11074117765) (lf 1958079) (lf 9076734923155465437220) (lf 11074117765)) (node (lf 128104447385737) (lf 900827139401121836) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575609) (lf 963882476215304222) (lf 12953575609) (lf 12953575609)) (node (lf 1810587) (lf 936849887965347896) (lf 1810587) (lf 1810587))) (node (node (lf 42334217805837) (lf 3424553) (lf 8707755016679445807160) (lf 42334217805837)) (node (lf 105015240155303) (lf 1135019264605519939) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 7896026213243641315372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 7674737322161552801800) (lf 7315693637) (lf 7315693637))) (node (node (lf 5838659591) (lf 3195235) (lf 5838659591) (lf 5838659591)) (node (lf 6936804533563976614036) (lf 1135002771930857488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121509793800333) (lf 7527172400960118521908) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 7674593210272011567118) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1351717) (lf 138546787147792) (lf 1351717) (lf 1351717)) (node (lf 101717040857256) (lf 8855256896282189807644) (lf 101717040857256) (lf 101717040857256)) (node (lf 16443449541) (lf 129752774959212) (lf 16443449541) (lf 16443449541)) (node (lf 16175145169) (lf 1071953478404653078) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 1107982276497424422) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 1135002771931029550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 8855211866882985787432) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 1044953871208480856) (lf 1810637) (lf 1810637))) (node (node (lf 1171471) (lf 3424567) (lf 9076897063737167347768) (lf 1171471)) (node (lf 97318524526761) (lf 756690501989793808) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107668906183) (lf 8265105209906579554348) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 792714907673067532) (lf 7449944167) (lf 7449944167))) (node (node (lf 3825393685) (lf 3408241) (lf 3825393685) (lf 3825393685)) (node (lf 93696104730989123407757334) (lf 918839882200645648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040648847) (lf 8855301946572114755638) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 8560262105793049591822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8412526037914533249156) (lf 918820090991370268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 918826688060915742) (lf 1564843) (lf 1564843)) (node (lf 65426915254295) (lf 1062934733606715404) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 9076861016248450646038) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1335429) (lf 7986913385) (lf 1107982276363206692) (lf 1335429)) (node (lf 1384489) (lf 109955995164702) (lf 1384489) (lf 1384489)) (node (lf 16980123837) (lf 1008901980485435422) (lf 16980123837) (lf 16980123837)) (node (lf 1108004270018969750) (lf 1062934734277804054) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 79791760605864921497911300) (lf 3375377) (lf 1044942877501489220) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 900825483422752832) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027664485213765386246) (lf 7527136365566029725736) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843409) (lf 6789077433839769534472) (lf 1843409) (lf 1843409))) (node (node (lf 1225023080250834952) (lf 3293511) (lf 8560262136579375169606) (lf 1225023080250834952)) (node (lf 12282405043) (lf 138546786844688) (lf 12282405043) (lf 12282405043)) (node (lf 7181279307) (lf 8855301942174068244526) (lf 7181279307) (lf 7181279307)) (node (lf 7584161895) (lf 1062946278478807052) (lf 7584161895) (lf 7584161895))) (node (node (lf 10478164998020038606868) (lf 3506557) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076626847213796245654) (lf 756690501989810204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12396716473473078722576) (lf 9298059838636526469184) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040943791) (lf 828759098391986196) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630585349) (lf 2072701) (lf 7674737337554715590692) (lf 4630585349)) (node (lf 128104447402149) (lf 918826693899681832) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581247) (lf 1080963973643681822) (lf 1581247) (lf 1581247)) (node (lf 778333) (lf 1071947981182058534) (lf 778333) (lf 778333))) (node (node (lf 7453250302387237781643) (lf 3522847) (lf 1062977067220303976) (lf 7453250302387237781643)) (node (lf 1433647) (lf 963880277192015939) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 7527055302971760164908) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 972874285662797832) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626131) (lf 3359067) (lf 9076861061328427384936) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 963864884028997648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827939109294114947084) (lf 9298239972726016966702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992018976014504) (lf 792723703900438542) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 15033958556) (lf 109955995164688) (lf 15033958556) (lf 15033958556)) (node (lf 3825639465) (lf 7379472334386467536924) (lf 3825639465) (lf 3825639465)) (node (lf 16309215443) (lf 9298167929425630068808) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 7969732112650693017622) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221798021) (lf 2072769) (lf 9076770951952484466724) (lf 13221798021)) (node (lf 128105521160329) (lf 1008900885470511148) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953559225) (lf 1008923970718318622) (lf 12953559225) (lf 12953559225)) (node (lf 120960373571738) (lf 1071957876786708536) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 95118293049483) (lf 3391789) (lf 8707800052675719594040) (lf 95118293049483)) (node (lf 131403519221903) (lf 1135024762163740707) (lf 131403519221903) (lf 131403519221903)) (node (lf 57730333745161) (lf 7379562415175108132908) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 7969930263337716285448) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832446984211) (lf 3211625) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857884217955877012) (lf 963869282075574288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854109071898132620) (lf 7896125296833490157620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 1044931880103510030) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88255274414894044026257412) (lf 774708756574732316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499763) (lf 7896125283639350624284) (lf 499763) (lf 499763)) (node (lf 14832672917) (lf 747682759421771784) (lf 14832672917) (lf 14832672917)) (node (lf 8892402629997261095088) (lf 7674674279463350894614) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 7674737338654227218470) (lf 13355786375)) (node (lf 11745452171) (lf 918833285130903604) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 7379481348182792060968) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 1099005862830047336) (lf 14832738461) (lf 14832738461))) (node (node (lf 25839664226311) (lf 3350935) (lf 9002902928456405270596) (lf 25839664226311)) (node (lf 132503030849705) (lf 918820090991050768) (lf 132503030849705) (lf 132503030849705)) (node (lf 128107132035269) (lf 9298167914032467279916) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 6125057699778824273932) (lf 7449927751) (lf 7449927751))) (node (node (lf 5973155863) (lf 3506545) (lf 5973155863) (lf 5973155863)) (node (lf 105015777091751) (lf 1135012667535654928) (lf 105015777091751) (lf 105015777091751)) (node (lf 130855843971214) (lf 8855337975369133785142) (lf 130855843971214) (lf 130855843971214)) (node (lf 9298240007368015970476) (lf 9076861011850404134926) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 56628540203047) (lf 1008892084880957468) (lf 56628540203047) (lf 56628540203047)) (node (lf 1400987) (lf 1134999473395925022) (lf 1400987) (lf 1400987)) (node (lf 103367511432038939215151126) (lf 972862741193359374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 7305658340891777351716) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1335431) (lf 7986815033) (lf 7969822192339821985828) (lf 1335431)) (node (lf 31338833174537) (lf 117653516083230) (lf 31338833174537) (lf 31338833174537)) (node (lf 12684992669) (lf 864790088797028382) (lf 12684992669) (lf 12684992669)) (node (lf 6510288983) (lf 882795697320525860) (lf 6510288983) (lf 6510288983))) (node (node (lf 109960357789828) (lf 3522833) (lf 1044943977013116998) (lf 109960357789828)) (node (lf 103915728511117) (lf 963875879145463872) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430052551) (lf 8855337967672552390696) (lf 14430052551) (lf 14430052551)) (node (lf 827427) (lf 792723703497785352) (lf 827427) (lf 827427))) (node (node (lf 12013707411) (lf 3244363) (lf 9002983999846767853648) (lf 12013707411)) (node (lf 16308953267) (lf 864783491727163408) (lf 16308953267) (lf 16308953267)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 7969876222341210996748) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14832345237) (lf 10938990608) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558581) (lf 900805692213149724) (lf 35737953558581) (lf 35737953558581)) (node (lf 16174948557) (lf 9298077853035035983936) (lf 16174948557) (lf 16174948557)) (node (lf 16040911023) (lf 972874286468104212) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483200005) (lf 14020088513050138345532) (lf 8781541981979301953572) (lf 2483200005)) (node (lf 101716168335497) (lf 1008913530189774888) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581121) (lf 963875879145439262) (lf 1581121) (lf 1581121)) (node (lf 761883) (lf 114361021718608) (lf 761883) (lf 761883))) (node (node (lf 42332338626571) (lf 3309861) (lf 1108015262517346412) (lf 42332338626571)) (node (lf 61026049777679) (lf 1135017065582231619) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745223) (lf 9297942734051098345516) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 7674674271766769500168) (lf 1990819) (lf 1990819))) (node (node (lf 10537312389) (lf 3375457) (lf 10537312389) (lf 10537312389)) (node (lf 99517816152213) (lf 810743593928343568) (lf 99517816152213) (lf 99517816152213)) (node (lf 130305886871749) (lf 8264961099116549947444) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 7674584203072756809742) (lf 15906726091) (lf 15906726091))) (node (node (lf 303139) (lf 112163272884240) (lf 303139) (lf 303139)) (node (lf 532537) (lf 8855211860285916020764) (lf 532537) (lf 532537)) (node (lf 16443449555) (lf 9298122895628379537484) (lf 16443449555) (lf 16443449555)) (node (lf 132507192074417) (lf 9076536757075279380502) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543577607) (lf 16980517089) (lf 9003083054849314373668) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 864786796906020910) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953526449) (lf 1135030259721961502) (lf 12953526449) (lf 12953526449)) (node (lf 6510321693) (lf 1044942876092203076) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552835717) (lf 3457327) (lf 8707836081472738623544) (lf 112711552835717)) (node (lf 131403384938639) (lf 1080987066810892384) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135754527527676485861384) (lf 7527172396562072010796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 9076734907762302648328) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782145159) (lf 3359083) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772698647) (lf 864791188308672528) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040730827) (lf 8265105214304626065460) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639757) (lf 1107982274886811662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99517145063557) (lf 810737553593761820) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007679) (lf 8855401011470265925660) (lf 1007679) (lf 1007679)) (node (lf 990910679371776148) (lf 936833943771676680) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577896691) (lf 9076626829067826954262) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 59926403915789) (lf 1080962877555081268) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940559313576148996) (lf 6715425583125804515368) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376054815) (lf 1099009161364930670) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961376916589078724614) (lf 3473729) (lf 9002947964452679057476) (lf 9961376916589078724614)) (node (lf 132504104607917) (lf 1134992876326060048) (lf 132504104607917) (lf 132504104607917)) (node (lf 128106595131529) (lf 7896017207143898185774) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 7305649320498383061004) (lf 6912794663) (lf 6912794663))) (node (node (lf 5973155849) (lf 3375481) (lf 5973155849) (lf 5973155849)) (node (lf 135802102669479) (lf 1080973869248479248) (lf 135802102669479) (lf 135802102669479)) (node (lf 62127843418185) (lf 8855355989767643299894) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929839) (lf 7674521155976508391444) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100617059377319) (lf 92369915805726) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575917) (lf 864785690750451742) (lf 4362575917) (lf 4362575917)) (node (lf 119311441748167) (lf 747682760227078164) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8781397866791225835556) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 155653) (lf 16577880247) (lf 891809494249029668) (lf 155653)) (node (lf 100617059360903) (lf 98959536447518) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107765) (lf 1080958476085461022) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164807) (lf 1062934734143586324) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 1140924423) (lf 3326217) (lf 1044936280431722552) (lf 1140924423)) (node (lf 90673421238057828838834188) (lf 963870386754863158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15369576645) (lf 9297969753449839362088) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401457348688) (lf 6789041405042750504968) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9346855575561) (lf 3195205) (lf 9003056050843736145988) (lf 9346855575561)) (node (lf 1080969475564880040) (lf 100059182252048) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8560262142083443769540) (lf 7896026214343152943150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 9002749775282748817420) (lf 16577847527) (lf 16577847527))) (node (node (lf 237595) (lf 3187075) (lf 237595) (lf 237595)) (node (lf 105015642742935) (lf 1135019264605519888) (lf 105015642742935) (lf 105015642742935)) (node (lf 62128917192777) (lf 8855446061760190873654) (lf 62128917192777) (lf 62128917192777)) (node (lf 1648378493627318318) (lf 7231862348601457147924) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1335443) (lf 7047159865) (lf 9076626836764408348708) (lf 1335443)) (node (lf 57727112224777) (lf 138546787147806) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592303) (lf 1080962874132037662) (lf 4362592303) (lf 4362592303)) (node (lf 794713) (lf 1071946881670430756) (lf 794713) (lf 794713))) (node (node (lf 1138699) (lf 3490077) (lf 1062963873080770640) (lf 1138699)) (node (lf 130303739076749) (lf 1135012670153392192) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430036103) (lf 8855401018067335692328) (lf 14430036103) (lf 14430036103)) (node (lf 1990885) (lf 792724803009429512) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3211601) (lf 9076861048134287851600) (lf 1220629)) (node (lf 64324987412517) (lf 1080956277062172688) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928820162629) (lf 8855355985369596788782) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 9076861010750892507148) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10551816850382935736334) (lf 98966985670672) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543159) (lf 6346436651858344083484) (lf 4362543159) (lf 4362543159)) (node (lf 132505178579145) (lf 8265060189303468556360) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 9076861015148939018260) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 1139544861982818492) (lf 8707800041680603316260) (lf 11074084997)) (node (lf 128104984289445) (lf 810742501865848876) (lf 128104984289445) (lf 128104984289445)) (node (lf 175926223028280) (lf 1008916274136809502) (lf 175926223028280) (lf 175926223028280)) (node (lf 104576584825608356753915930) (lf 134152230699035) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 24740957921293) (lf 3260711) (lf 8707746009480191049784) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 1008918473160097859) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535120437257) (lf 8855247897879028072492) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 7969876220142187741192) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080563207) (lf 3514795) (lf 2080563207) (lf 2080563207)) (node (lf 134702591025301) (lf 963865983540641808) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510062301325) (lf 7896071253637961613364) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 9002749776382260445198) (lf 1941613) (lf 1941613))) (node (node (lf 1368227) (lf 123151745310736) (lf 1368227) (lf 1368227)) (node (lf 106115288703145) (lf 9297942725255005323292) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832836805) (lf 9298167937122211463254) (lf 14832836805) (lf 14832836805)) (node (lf 132507057856689) (lf 936845489583292438) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 1044931881714122790) (lf 4764852231)) (node (lf 3020251147) (lf 1008901980485607470) (lf 3020251147) (lf 3020251147)) (node (lf 581699) (lf 7379472340983537303592) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 972891879123910736) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828892453707914) (lf 3424565) (lf 9076843020541638803512) (lf 918828892453707914)) (node (lf 8781505959783715651726) (lf 1135030264486920288) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311039013063) (lf 7896125292435443646508) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 792711609138135052) (lf 16443547813) (lf 16443547813))) (node (node (lf 117659959222406) (lf 3309935) (lf 117659959222406) (lf 117659959222406)) (node (lf 93694038668630720082395158) (lf 1080963973643681808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16040681671) (lf 9298239976024551850036) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 9076626824669780443150) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6641602578041397330052) (lf 900805692213452828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548459) (lf 810740295393411102) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 1107970729612066824) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8707836062781040951318) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1106053) (lf 16577650871) (lf 1062946280089419812) (lf 1106053)) (node (lf 8486285992611741450374) (lf 100060054863902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559221) (lf 900815587817930782) (lf 12953559221) (lf 12953559221)) (node (lf 1108004270019068102) (lf 828747553654112278) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 2751602697) (lf 3162383) (lf 891820490170613828) (lf 2751602697)) (node (lf 130304007577771) (lf 1135007172595253302) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412634141899923931268) (lf 8264961092519480180776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 7674512142180183867400) (lf 15101272273) (lf 15101272273))) (node (node (lf 1224988445433233416) (lf 3162439) (lf 8560226107782356140102) (lf 1224988445433233416)) (node (lf 7717953587) (lf 117653515780112) (lf 7717953587) (lf 7717953587)) (node (lf 8560262142083443769480) (lf 7379562416274619760686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 936845488912203788) (lf 16577781927) (lf 16577781927))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 1080987063388209168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12396716473473078755400) (lf 7896107289032050409536) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194287) (lf 8560027921910960783380) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 872488965) (lf 1693417238545760312) (lf 8560172045895129923620) (lf 872488965)) (node (lf 97318121824421) (lf 819747502097350696) (lf 97318121824421) (lf 97318121824421)) (node (lf 4228243487) (lf 918834384642424862) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509769) (lf 972868789379727398) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13624254603) (lf 3440927) (lf 1062968271127281752) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 918844280247222339) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 9298239969427482083368) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 828759097586679816) (lf 1990887) (lf 1990887))) (node (node (lf 1946329093) (lf 3424599) (lf 8781713147352444665944) (lf 1946329093)) (node (lf 64325255864341) (lf 864785690750451728) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827939109294114947140) (lf 9298122879135705120814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 792716007318929422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 15101075613) (lf 105557613084688) (lf 15101075613) (lf 15101075613)) (node (lf 4362543157) (lf 6641602571436743295004) (lf 4362543157) (lf 4362543157)) (node (lf 1761491) (lf 8855401035659521736776) (lf 1761491) (lf 1761491)) (node (lf 1657386792662171728) (lf 7231862349700968775702) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 13221601413) (lf 16510730430) (lf 8560262117887677497380) (lf 13221601413)) (node (lf 101716705222793) (lf 918828892922937388) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953575601) (lf 1008918473160097822) (lf 12953575601) (lf 12953575601)) (node (lf 1728715) (lf 972878684984377400) (lf 1728715) (lf 1728715))) (node (node (lf 80999653353768227677749252) (lf 3457321) (lf 9076689898154307928120) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 1008923970718318659) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333810761) (lf 8264961094718503436332) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 7969885227341442498568) (lf 7315693605) (lf 7315693605))) (node (node (lf 5838921751) (lf 3309923) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 864790088797028368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130305886822541) (lf 8265042163909842763828) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 828759097989333006) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 29140078370853) (lf 85766403506204) (lf 29140078370853) (lf 29140078370853)) (node (lf 105565532897448) (lf 7379562406379015110684) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564237461) (lf 698139315229851656) (lf 14564237461) (lf 14564237461)) (node (lf 16175145137) (lf 1098975076168925206) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 7674674288259443916838) (lf 9597689991)) (node (lf 11745468587) (lf 819754099167117364) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 9297933724652820332584) (lf 1630403) (lf 1630403)) (node (lf 2072797) (lf 1062968269717995608) (lf 2072797) (lf 2072797))) (node (node (lf 17043571204107) (lf 3359035) (lf 7674737355146901635140) (lf 17043571204107)) (node (lf 106114751783085) (lf 774704900767711248) (lf 106114751783085) (lf 106114751783085)) (node (lf 119310502125705) (lf 8855401020266358947884) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 6051207673089068548108) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972877333) (lf 3441009) (lf 5972877333) (lf 5972877333)) (node (lf 101717107957927) (lf 963875879145439248) (lf 101717107957927) (lf 101717107957927)) (node (lf 130855844004038) (lf 7527172402059630149686) (lf 130855844004038) (lf 130855844004038)) (node (lf 9298240007368016167116) (lf 8707836058382994440206) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8412526040113556504708) (lf 918841536836894748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564827) (lf 963862685005709342) (lf 1564827) (lf 1564827)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564533) (lf 792724804888477732) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597573) (lf 7986913369) (lf 7231952429390097743908) (lf 1597573)) (node (lf 31338833174565) (lf 112161125400606) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058221) (lf 1080959575597105182) (lf 12685058221) (lf 12685058221)) (node (lf 1108003719927611542) (lf 747687708499165220) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110512261111943) (lf 3408145) (lf 1062957276011003972) (lf 110512261111943)) (node (lf 103915728511141) (lf 918839888039215168) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736542807803314182) (lf 7896071247040891846696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843877) (lf 7674521149379438624776) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3342663) (lf 9076861042636729712710) (lf 1204243)) (node (lf 12148170899) (lf 774711497837576208) (lf 12148170899) (lf 12148170899)) (node (lf 12175328511995280900106) (lf 9298023799943902789678) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7584161893) (lf 1098975075497836556) (lf 7584161893) (lf 7584161893))) (node (node (lf 10478164998020038606860) (lf 3539325) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653869361651826838) (lf 774704900767727644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 101553901350691461164236816) (lf 7896125303430559924288) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040943791) (lf 882802293920530452) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409392645) (lf 14020088513050675347548) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 101716705222823) (lf 918841537642201128) (lf 101716705222823) (lf 101716705222823)) (node (lf 12819292335) (lf 1135007169977434142) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 101166882185272) (lf 761939) (lf 761939))) (node (node (lf 1155085) (lf 3178789) (lf 1071984266475061352) (lf 1155085)) (node (lf 25841409253391) (lf 1008916274136809539) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852103) (lf 7895990184446622285868) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 1044931879700856840) (lf 1925315) (lf 1925315))) (node (node (lf 10537312403) (lf 3391835) (lf 9076897090125446414440) (lf 10537312403)) (node (lf 101716973740197) (lf 1008900880973791248) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939107644646129676) (lf 7084369478396991160372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 6789140487533087719438) (lf 7449976939) (lf 7449976939))) (node (node (lf 15033958556) (lf 109964249595920) (lf 15033958556) (lf 15033958556)) (node (lf 466997) (lf 7527046286976412385308) (lf 466997) (lf 466997)) (node (lf 14430134419) (lf 9298239987019668127816) (lf 14430134419) (lf 14430134419)) (node (lf 16175194349) (lf 8560027923010472411158) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 7231862348606289805445) (lf 1974497) (lf 8707908128071660404772) (lf 7231862348606289805445)) (node (lf 6789194545579406164104) (lf 1008900880973979692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953559225) (lf 1080981565829988382) (lf 12953559225) (lf 12953559225)) (node (lf 1810525) (lf 891820488761327684) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093899) (lf 3457325) (lf 8781587028970692018232) (lf 112710479093899)) (node (lf 96218744414351) (lf 1135024764781297750) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135754527527676485877828) (lf 7527136367765052981292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 8560226073697495678984) (lf 15906709733) (lf 15906709733))) (node (node (lf 47830836371463) (lf 3228009) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424645268) (lf 1008905279020367888) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1062946278613024782) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99517413531813) (lf 774704902311346204) (lf 99517413531813) (lf 99517413531813)) (node (lf 499755) (lf 8265060165114212745244) (lf 499755) (lf 499755)) (node (lf 16443482261) (lf 96767426232328) (lf 16443482261) (lf 16443482261)) (node (lf 1990771) (lf 7969822184643240591382) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 7969930279830390702118) (lf 10134610055)) (node (lf 15772016811) (lf 963869287243235380) (lf 15772016811) (lf 15772016811)) (node (lf 11953940561512800755778) (lf 8264925063722461151272) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16980353181) (lf 1071986464089030764) (lf 16980353181) (lf 16980353181))) (node (node (lf 25840603766799) (lf 3375425) (lf 7969930296323065118788) (lf 25840603766799)) (node (lf 132504104607919) (lf 963856087935844368) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912455598217) (lf 9298239971626505338924) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 792723703766220812) (lf 7449927719) (lf 7449927719))) (node (node (lf 3825377289) (lf 3178869) (lf 3825377289) (lf 3825377289)) (node (lf 105015777091735) (lf 918844280247222288) (lf 105015777091735) (lf 105015777091735)) (node (lf 130855441318030) (lf 9298059833138968330294) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298226494919463764140) (lf 6051207677487115059220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88859811084653856798556166) (lf 1080949679992627228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 855787295240175770) (lf 783720896249823262) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 103367511405016791359471638) (lf 1044920335231418382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549813) (lf 7674593222366639472676) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1597575) (lf 7986683961) (lf 8560118002699601379364) (lf 1597575)) (node (lf 57728185999399) (lf 123151745310750) (lf 57728185999399) (lf 57728185999399)) (node (lf 16980091053) (lf 900818886352863262) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 936838892849070116) (lf 5973401673) (lf 5973401673))) (node (node (lf 900812293645844612) (lf 3408153) (lf 1062958375522631750) (lf 900812293645844612)) (node (lf 130304812916909) (lf 1008911880586788928) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512007) (lf 7896125290236420390952) (lf 13490512007) (lf 13490512007)) (node (lf 843843) (lf 6789140484234552836104) (lf 843843) (lf 843843))) (node (node (lf 14161191059) (lf 3391821) (lf 9076770976141740277840) (lf 14161191059)) (node (lf 16308920467) (lf 900812289282998288) (lf 16308920467) (lf 16308920467)) (node (lf 1925323) (lf 8855337970971087274030) (lf 1925323) (lf 1925323)) (node (lf 7047028777) (lf 7969930265536739541004) (lf 7047028777) (lf 7047028777))) (node (node (lf 12684861581) (lf 4496539664) (lf 12684861581) (lf 12684861581)) (node (lf 3825655861) (lf 963856087935860764) (lf 3825655861) (lf 3825655861)) (node (lf 15101206729) (lf 8855401031261475225664) (lf 15101206729) (lf 15101206729)) (node (lf 1958063) (lf 1098975076034707476) (lf 1958063) (lf 1958063)))) (node (node (node (lf 4630683653) (lf 114852565098911132447113276) (lf 9002902910864219226148) (lf 4630683653)) (node (lf 128105521160359) (lf 1080956280485314600) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702584) (lf 1080969471201902622) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778323) (lf 118759068229720) (lf 778323) (lf 778323))) (node (node (lf 24740957888523) (lf 3326245) (lf 1099009162774216814) (lf 24740957888523)) (node (lf 11142112669538808283150) (lf 963882481382768716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166964745) (lf 6715425585324827770924) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 7969822176946659196936) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12147990677) (lf 3408225) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447589) (lf 819750793317302288) (lf 103916265447589) (lf 103916265447589)) (node (lf 112713566560397) (lf 8855256909476329340980) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 7969732108252646506510) (lf 15906726059) (lf 15906726059))) (node (node (lf 319523) (lf 117653515821072) (lf 319523) (lf 319523)) (node (lf 466985) (lf 9297933718055750565916) (lf 466985) (lf 466985)) (node (lf 14564352149) (lf 8855446073854818779212) (lf 14564352149) (lf 14564352149)) (node (lf 16175194289) (lf 792724803948953622) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 2617319431) (lf 16980517057) (lf 828759099599945766) (lf 2617319431)) (node (lf 8560118009301034123400) (lf 864786790463569966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953526449) (lf 1135039055815114782) (lf 12953526449) (lf 12953526449)) (node (lf 8389369933) (lf 1062957274601717828) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552966797) (lf 3506479) (lf 9002983986652628320312) (lf 112711552966797)) (node (lf 131404458745999) (lf 1080987063388209219) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455614661) (lf 7896107278036934131756) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 8560262102494514708488) (lf 16443613413) (lf 16443613413))) (node (node (lf 100065692762246) (lf 3162479) (lf 100065692762246) (lf 100065692762246)) (node (lf 65424767508519) (lf 900819985864507408) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027415695) (lf 8855401024664405458996) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639725) (lf 7674674275065304383502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 125906229469349) (lf 819744752848519196) (lf 125906229469349) (lf 125906229469349)) (node (lf 417835) (lf 9298122869240100470812) (lf 417835) (lf 417835)) (node (lf 1098999269854691476) (lf 972862740790706184) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662547) (lf 7969930271034297679894) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 882806693846089784) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 1135006073083625524) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 11953940561512599404548) (lf 7084360464600666636328) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 1108016360619688046) (lf 1843297) (lf 1843297))) (node (node (lf 9961448974183116652550) (lf 3506497) (lf 9076734940747651481668) (lf 9961448974183116652550)) (node (lf 864788446912544936) (lf 92361661333520) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128107668971721) (lf 8264952088618760306734) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 7674584201973245181964) (lf 16040927463) (lf 16040927463))) (node (node (lf 1261056277933637652) (lf 3408249) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 135802102669463) (lf 1135017065582231568) (lf 135802102669463) (lf 135802102669463)) (node (lf 44535388905489) (lf 9298077847537477845046) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856897071) (lf 7969669061156398088212) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96218610196615) (lf 92363473354782) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575901) (lf 900814488306286622) (lf 4362575901) (lf 4362575901)) (node (lf 119311441748119) (lf 96767426330644) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 9002758795676143108132) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 90119) (lf 135805995245751) (lf 936845490522816548) (lf 90119)) (node (lf 127005338427527) (lf 98966985670686) (lf 127005338427527) (lf 127005338427527)) (node (lf 4094009373) (lf 1135001672419213342) (lf 4094009373) (lf 4094009373)) (node (lf 118211661586583) (lf 738675561106538518) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 2751537159) (lf 3178765) (lf 1062950678941237304) (lf 2751537159)) (node (lf 11068532865973856010252) (lf 1008906378532118582) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495621) (lf 7084369471799921393704) (lf 13490495621) (lf 13490495621)) (node (lf 1585320401457315920) (lf 5534689829625983565832) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 44531361898509) (lf 3227973) (lf 9003074065242245660740) (lf 44531361898509)) (node (lf 1080969475564863656) (lf 105557411479568) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7969930299079227113608) (lf 8264961095818015064110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 9076536751577721241612) (lf 16040911047) (lf 16040911047))) (node (node (lf 253979) (lf 3219847) (lf 253979) (lf 253979)) (node (lf 135802505322663) (lf 1008923970718318608) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750363153) (lf 9298167919530025418806) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 7305649324896429572116) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1597587) (lf 1693418338862825528) (lf 7305793448880598712356) (lf 1597587)) (node (lf 57728185999369) (lf 774711505823563816) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592287) (lf 1135006070465789982) (lf 4362592287) (lf 4362592287)) (node (lf 729161) (lf 1098968479434702884) (lf 729161) (lf 729161))) (node (node (lf 1006739467) (lf 3522845) (lf 1071971072335528016) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1135012667535679552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503777927) (lf 9298122875837170237480) (lf 15503777927) (lf 15503777927)) (node (lf 1876163) (lf 6789149491433807593480) (lf 1876163) (lf 1876163))) (node (node (lf 1946329107) (lf 3244369) (lf 8707908156658962727000) (lf 1946329107)) (node (lf 64324987412501) (lf 1134999473395925008) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388872717) (lf 9298077843139431333934) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 6051198666989325418510) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10551960965571011592206) (lf 100066497314832) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825655849) (lf 7527028272577902870556) (lf 3825655849) (lf 3825655849)) (node (lf 132506252353741) (lf 8855355999663247949896) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 6125057705276382412822) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221568645) (lf 2023663) (lf 8781587017975575740452) (lf 13221568645)) (node (lf 101716168319113) (lf 819749701120606252) (lf 101716168319113) (lf 101716168319113)) (node (lf 175926223011896) (lf 1080973869248479262) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810643) (lf 134152231018612) (lf 1810643) (lf 1810643))) (node (node (lf 42333143965709) (lf 3309863) (lf 7674737348549831868472) (lf 42333143965709)) (node (lf 97318524510375) (lf 1080976068271767619) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745221) (lf 9297969755648862617644) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149))) (node (node (lf 3691241495) (lf 3539297) (lf 3691241495) (lf 3691241495)) (node (lf 103915996881045) (lf 1008901980485435408) (lf 103915996881045) (lf 103915996881045)) (node (lf 130306155323533) (lf 8265006135112823734324) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 9076536752677232869390) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1400995) (lf 131948912074768) (lf 1400995) (lf 1400995)) (node (lf 864792845495992488) (lf 8855247889082935050268) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16443482329) (lf 9298239994716249522262) (lf 16443482329) (lf 16443482329)) (node (lf 16175177937) (lf 972874286602321942) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1062946280223637542) (lf 2617434119)) (node (lf 7181017131) (lf 1135002771930857507) (lf 7181017131) (lf 7181017131)) (node (lf 614467) (lf 7527046293573482151976) (lf 614467) (lf 614467)) (node (lf 16980386013) (lf 1044949473161969744) (lf 16980386013) (lf 16980386013))) (node (node (lf 7527046286980775231620) (lf 3359031) (lf 9003074058645175894072) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 1135039058432458864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 8265060173910305767468) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 6789041407241773760524) (lf 15369543845) (lf 15369543845))) (node (node (lf 963870385950048390) (lf 3342703) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 1135007169977434128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13624729743) (lf 7379562420672666271798) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590573) (lf 7969930266636251168782) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8412526040113757855906) (lf 900827138327379996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548443) (lf 819747494782369822) (lf 1548443) (lf 1548443)) (node (lf 65426915254343) (lf 738675560435449868) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566579) (lf 8781623039076013375510) (lf 8389566579) (lf 8389566579))))) (node (node (node (node (lf 1138821) (lf 135805189939383) (lf 1071953479344177188) (lf 1138821)) (node (lf 8486322021408760414342) (lf 105564055535646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559213) (lf 918829986595848222) (lf 12953559213) (lf 12953559213)) (node (lf 972895731106496662) (lf 882790749182656534) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 4899086345) (lf 3211535) (lf 936856486444400708) (lf 4899086345)) (node (lf 95119232770189) (lf 1135007169977540662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 8855256902879259574312) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 7969660047360073564168) (lf 15101272273) (lf 15101272273))) (node (node (lf 1225023080250851340) (lf 3211591) (lf 8707800060372300988486) (lf 1225023080250851340)) (node (lf 7717969971) (lf 123151745007632) (lf 7717969971) (lf 7717969971)) (node (lf 8560262142083443753096) (lf 7527136368864564609070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 972874285931233292) (lf 15503777959) (lf 15503777959))) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 1135030259721961488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12396644407632368042000) (lf 8265042170506912530496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194287) (lf 8781388850795878055956) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1409359877) (lf 1024123) (lf 9002893903664964468772) (lf 1409359877)) (node (lf 101716168335525) (lf 864783498371137576) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575607) (lf 963870381587218462) (lf 12953575607) (lf 12953575607)) (node (lf 15101272265) (lf 1044926383417786406) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476787339) (lf 3473695) (lf 1071975470382039128) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 918844288233209928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 6641611587432091074604) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 882802293115224072) (lf 1892547) (lf 1892547))) (node (node (lf 3557007381) (lf 3473751) (lf 9076861052532334362712) (lf 3557007381)) (node (lf 64324987297813) (lf 900814488306286608) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344237589254090412032012) (lf 8855446057362144362542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 7674521152677973508110) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1573020) (lf 109955994902544) (lf 1573020) (lf 1573020)) (node (lf 4362543157) (lf 6715389547731715719196) (lf 4362543157) (lf 4362543157)) (node (lf 1990867) (lf 9298122893429356281928) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138960) (lf 7305649325995941199894) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 11074183301) (lf 2072817) (lf 8707836070477622345764) (lf 11074183301)) (node (lf 128105521225897) (lf 918841537910636588) (lf 128105521225897) (lf 128105521225897)) (node (lf 1581247) (lf 1080976068271767582) (lf 1581247) (lf 1581247)) (node (lf 1728667) (lf 1044936279022436408) (lf 1728667) (lf 1728667))) (node (node (lf 81000833945388945089052676) (lf 3309867) (lf 7969930289725995352120) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 1080981569252753494) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852041) (lf 8855256905078282829868) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 8560181037701221892104) (lf 7852564549) (lf 7852564549))) (node (node (lf 30238650327059) (lf 3342691) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 900818886352863248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707854109071898132676) (lf 8855337974269622157364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722662989) (lf 936845489046421518) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 88255274378863047984037892) (lf 756694358065217564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565532881064) (lf 7527172387765978988572) (lf 105565532881064) (lf 105565532881064)) (node (lf 16443449493) (lf 698140414741495816) (lf 16443449493) (lf 16443449493)) (node (lf 132506789224625) (lf 1107982275423682582) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10134560903) (lf 3260675) (lf 8560118003799113007142) (lf 10134560903)) (node (lf 11611234443) (lf 864790095440904244) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 6641611585233067819048) (lf 1663171) (lf 1663171)) (node (lf 1810589) (lf 1071975468972752984) (lf 1810589) (lf 1810589))) (node (node (lf 25839664226315) (lf 3391803) (lf 7969885260326791331908) (lf 25839664226315)) (node (lf 132503030849709) (lf 864776894657298448) (lf 132503030849709) (lf 132503030849709)) (node (lf 128106595147913) (lf 9298122878036193493036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 792716007184711692) (lf 7047274535) (lf 7047274535))) (node (node (lf 3825393673) (lf 3457393) (lf 3825393673) (lf 3825393673)) (node (lf 101717107957911) (lf 1008911876090232848) (lf 101717107957911) (lf 101717107957911)) (node (lf 114362766901390) (lf 7896107283534492270646) (lf 114362766901390) (lf 114362766901390)) (node (lf 9298240007368016167084) (lf 9002983963562884136974) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1368103) (lf 963859940924637212) (lf 1368103) (lf 1368103)) (node (lf 1466539) (lf 1008898681950502942) (lf 1466539) (lf 1466539)) (node (lf 103367511432038939215151174) (lf 96767426281486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101522781798452) (lf 6789149506826970382372) (lf 13724936101522781798452) (lf 13724936101522781798452))))) (node (node (node (node (lf 1138823) (lf 7986913337) (lf 7305739405685070168100) (lf 1138823)) (node (lf 22542605918217) (lf 112155286855710) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058205) (lf 1135002771930857502) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 96768030367780) (lf 1777753) (lf 1777753))) (node (node (lf 110512261111941) (lf 3457297) (lf 936857585956028486) (lf 110512261111941)) (node (lf 97318390243469) (lf 918839882200670272) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 8855301938875533361192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 7969669054559328321544) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 3457353) (lf 8560262142076933308496) (lf 1543675923)) (node (lf 16308936883) (lf 783718697226534928) (lf 16308936883) (lf 16308936883)) (node (lf 1679563) (lf 7527172397661583638574) (lf 1679563) (lf 1679563)) (node (lf 7584161865) (lf 1107982274752593932) (lf 7584161865) (lf 7584161865))) (node (node (lf 10537312397) (lf 3383707) (lf 10537312397) (lf 10537312397)) (node (lf 9076653868811560468630) (lf 810733698323562524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027432137) (lf 8265060184905422045248) (lf 14027432137) (lf 14027432137)) (node (lf 1958119) (lf 891809493175287828) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2483134469) (lf 14020088513050675347516) (lf 8560181053094384680996) (lf 2483134469)) (node (lf 97318121824393) (lf 963862690173468712) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564855) (lf 900825483422728222) (lf 1564855) (lf 1564855)) (node (lf 761931) (lf 107763951951940) (lf 761931) (lf 761931))) (node (node (lf 15944059559947) (lf 3195173) (lf 1071986465498316908) (lf 15944059559947)) (node (lf 34637770711055) (lf 1080973869248479299) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874311) (lf 8264925065921484406828) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283))) (node (node (lf 12147925139) (lf 3440987) (lf 9076870070726705397868) (lf 12147925139)) (node (lf 101716973740181) (lf 1080958476085461008) (lf 101716973740181) (lf 101716973740181)) (node (lf 100344827939109294114897932) (lf 7527091336166825705524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 7231862345302922264590) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1835200) (lf 112161125400592) (lf 1835200) (lf 1835200)) (node (lf 4362543145) (lf 7895981168451274506268) (lf 4362543145) (lf 4362543145)) (node (lf 16309182611) (lf 8265105227498765598796) (lf 16309182611) (lf 16309182611)) (node (lf 16175194345) (lf 8707601875600417259542) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1105927) (lf 1974465) (lf 9076843009546522525732) (lf 1105927)) (node (lf 8560118009301034123428) (lf 1008913530458210348) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12953559217) (lf 1135024762163740702) (lf 12953559217) (lf 12953559217)) (node (lf 6510321741) (lf 936856485035114564) (lf 6510321741) (lf 6510321741))) (node (node (lf 95118293049477) (lf 3506477) (lf 9076734934150581715000) (lf 95118293049477)) (node (lf 131403384971431) (lf 1135024762163740739) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135164195684672269221896) (lf 7896071249239915102252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 8707800026287440527368) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447049751) (lf 3309929) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 1080962874132037648) (lf 1499191) (lf 1499191)) (node (lf 8707854109071898083468) (lf 8855355988668131672116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429613) (lf 1071953477867782158) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95119098552453) (lf 783715955829489692) (lf 95119098552453) (lf 95119098552453)) (node (lf 516147) (lf 8855355975473992138780) (lf 516147) (lf 516147)) (node (lf 16443285653) (lf 828747552714588168) (lf 16443285653) (lf 16443285653)) (node (lf 7986913395) (lf 8707691947592964833302) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8707800042780114944038) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1008905283517022260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953832472922519257092) (lf 8855220874082240544808) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510338135) (lf 1099008061853302892) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750411) (lf 3408193) (lf 8560226106682844512324) (lf 25840603750411)) (node (lf 106114751766697) (lf 1008892084880637968) (lf 106114751766697) (lf 106114751766697)) (node (lf 128107668906181) (lf 7084360467899201519662) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798663) (lf 6789140486433576091660) (lf 7986798663) (lf 7986798663))) (node (node (lf 5972860937) (lf 3277173) (lf 5972860937) (lf 5972860937)) (node (lf 135802505339063) (lf 963880277192015888) (lf 135802505339063) (lf 135802505339063)) (node (lf 1712209) (lf 7896125297933001785398) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 792716007721582612) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88859811120682653817520134) (lf 1134996726765027356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 810742494416699422) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215052822) (lf 1062934733740933134) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 7969741127546529169444) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1204363) (lf 7852597337) (lf 8707691955289546227748) (lf 1204363)) (node (lf 57727112241161) (lf 131952334995486) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980091037) (lf 918833285130780702) (lf 16980091037) (lf 16980091037)) (node (lf 5973401673) (lf 972867689868099620) (lf 5973401673) (lf 5973401673))) (node (node (lf 900812293645844612) (lf 3424537) (lf 1107994371796418630) (lf 900812293645844612)) (node (lf 130304007577741) (lf 1008911876090257472) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 8265060171711282511912) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 7674584199774221926408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013723795) (lf 3457357) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 918826688060915728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663115) (lf 9298059828740921819182) (lf 1663115) (lf 1663115)) (node (lf 108807456308923179341512744) (lf 8707800028486463782924) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14832345229) (lf 92369915805712) (lf 14832345229) (lf 14832345229)) (node (lf 3825655861) (lf 1008892084880654364) (lf 3825655861) (lf 3825655861)) (node (lf 16174948553) (lf 9298122889031309770816) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 7674674278363839266836) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630814725) (lf 16980549869) (lf 9076689887159191650340) (lf 4630814725)) (node (lf 128104447402121) (lf 1134999476013858856) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441187619047702584) (lf 1135012667535654942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778315) (lf 127555161251944) (lf 778315) (lf 778315))) (node (node (lf 42333143932939) (lf 3162407) (lf 7305793459875714990136) (lf 42333143932939)) (node (lf 11142328850567594852390) (lf 963882476215304259) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 8560117987306438590472) (lf 1876069) (lf 1876069))) (node (node (lf 810733704834072708) (lf 3440993) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447573) (lf 864786790262095888) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510062301381) (lf 9297978767246163886132) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 8560027918612425900046) (lf 16040943819) (lf 16040943819))) (node (node (lf 352291) (lf 117658683621392) (lf 352291) (lf 352291)) (node (lf 106115288719541) (lf 7895990175650529263644) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443400389) (lf 9298167931624653324364) (lf 16443400389) (lf 16443400389)) (node (lf 132507191877809) (lf 828759098526203926) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4764803079) (lf 16980385985) (lf 882802295128490022) (lf 4764803079)) (node (lf 8560118009301034107016) (lf 918829992434565166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1581241) (lf 6420241649148895789096) (lf 1581241) (lf 1581241)) (node (lf 6241755165) (lf 972886381565771846) (lf 6241755165) (lf 6241755165))) (node (node (lf 774704907278172292) (lf 3277107) (lf 9076770962947600744504) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 1080987068958376032) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502125765) (lf 8265042159511796252716) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 9003074032256896827400) (lf 15906676933) (lf 15906676933))) (node (node (lf 117657878806662) (lf 3211631) (lf 117657878806662) (lf 117657878806662)) (node (lf 65424767508503) (lf 918834384642424848) (lf 65424767508503) (lf 65424767508503)) (node (lf 16040730823) (lf 9298122882434240004148) (lf 16040730823) (lf 16040730823)) (node (lf 130307900154029) (lf 7969822180245194080270) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99517413499013) (lf 864780749122306076) (lf 99517413499013) (lf 99517413499013)) (node (lf 94905178124558540946620442) (lf 8855446047466539712540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1098997070428668052) (lf 1044920334828765192) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880275) (lf 8707800033984021921814) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 891813893100847160) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 864791194952532022) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758963909) (lf 7896017203845363302440) (lf 13758963909) (lf 13758963909)) (node (lf 12986944728738600517712) (lf 792710509358055432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745222795) (lf 3522881) (lf 8560262135479863541828) (lf 11745222795)) (node (lf 8855301943827497320616) (lf 94560953024528) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311039013001) (lf 8855247898978539700270) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 7969732107153134878732) (lf 16577798375) (lf 16577798375))) (node (node (lf 1261056277933637640) (lf 3424633) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 100617327796375) (lf 963882476215304208) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192781) (lf 8265105215404137693238) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 6125057704176870785044) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 127005338443943) (lf 94568939094046) (lf 127005338443943) (lf 127005338443943)) (node (lf 8389140541) (lf 918828887084204062) (lf 8389140541) (lf 8389140541)) (node (lf 135804250415303) (lf 828747553519894548) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 9076545771971115532324) (lf 7986798647) (lf 7986798647)))))))
set_option maxRecDepth 524288 in
private def p40651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aa61b19296a54f116c0d752a5904a207c80c834520914a8e018802d1df94a8637b85ed092d4a7e49c8882a53b01bc04f43958e1601cc254439387260fa41ca529b8082494a94cc6d70e5d480e0dd9202a52f06f49455295907e1db428b85c70aa14a4e461889192f22242948c60109514a3e008800d02b94a36006815ea5171bbc03381f6a513094c1aac50301450d461aa83e306a14a1e24d860ca32701fc8c9528589e61b64394528387fe0fe41fd8cc682cb010404c801701c505860b2801902c14a060e1804b03c949fe28b856e8eef046409f47738eee1a8c3b9527d8b4619942ab527b905e197406491fb0eb20a0c93cc99111ab25c446a52778ae615b40588102a4eb2544939c98524e3243491d526f84c60b0a936c6e703d949ae2e08652a4d302a406f52678fb61fe2932c7db0dc61fe2931c37706e20fd2930c4350719497e08c815ea4bb434486a87a121a525664798958a4b71b7c8c15259930a243489850738dda1bbc83941cf837600dc13d81cea4af04f41a752558152040a929c0a901c5494685290a70f42428a927c1c504231c341084537886214da475c98111d549361be860ea49702a40705249831a062407052478b5e1f8a922c337027d490e0e3826f0051378e6f188151bb9490602f922aa47f0d740fb523d80361af291dc6fb2263119424a50eba1d6208440f90dea1d743ac412913092ef258c4bb523986260fd286cc817102a436291bc1c50e121af291ac8ff10fd48ce11d870900e20832918c06d015d22de04988b7245f261c440522da422248a915c465092a48a6049890d130a21fa913c26d05bd489623281bd117e24340fb8801092d488e27b8728a4431bf4395521f87560eec6b3521d8c5e218a90dc425087d48664c7897f905221d643a897ea42f0ffc41b52158cb220d2909c46308f112462328490a4232614486520f8c9619442a8520d8376073a41bc82f106d482e037809a906b20bc41a5209905e101441b520788c61b142618478a40b0a341fa47dd8fba194a901c3290d8e00ec0e840af84da02bc08140e581ca003c07452018b02043a8fbd1f70d0547fe335847f0aa147f60c3842b028e06a28e8c42523a147ee2048759107547e634291f7888618de4a1894511f914de13682ed05c914c629886370a6d452e32e87512295476e33d81870292069c7b8c5f30013463445640058012001429380ce9edf070c02286e50686091c0f540a381460034050486b80de0282434c00b10d621a27b2c981113d3d86347860123b53d7e388870f1ec23d947b88f5f0c160e2c40888210fb63dba7b2c70f104a207c7b28f6323c7182c8f151f5887221328f9c6db04661cb28f8c1c506f208f410751ef8d8e073a8f6c1c523d921ce2368872a3db08d41bc820ea3d71f3c2738730a3d317fc25451e78b7e174432951e5838a1c0c11c820ca3c70e2c45e51e1815e0b5408151df8dae1caa8eec1b70cd206ba8edc4e50c6147662e28652a3af0c6c1fa51d58cd6154a8e9c313071d473e8e78102a3a30ffc22151cf803e057a8e6c11902c53d867b08f6b10363d7a7b0c81d10323d828e5c4610d2606da8e4c45707e9471e23581c300a600a28e2c5ad0ca5470e335865292bb26144ae51c18ab2181c32951bf8dce014c2464909927224228dec15d003e040a8ddc987116d22f63ed881090e7180427284a8859721cc45e40b3831a02ca163c2cb058e0fd28dcc6650a2e16642a851a98ac246e2454d1a9115121f6454887d12761a128dcc55f05c946de22f8fbea36b0844384870d109946ce386820ea33b1e748ce51b1838a08428d7c11f02b946b608c815ca35709b417582e4a33b145c8ce51a9932e24ea8d3c13b026a00a28d2c6b30ff1468e13682e4a34319ac2ed519fa31e1a128cec5970ae1466e0e2870f0421466633285a30aa1465e2d685e0911725e44454d979b2e216442a8d989b2f36f442b8d96a32b261c48251938e1e083a494c99712514646451893c91a72634469518f931624f28c6c8751259462e4848939117546262079172a30f24144c38952a30b1fac2028838a3071ce43b7518191ca26044c7517f84da0b828bec6ff0e5145ee136876903b20aa2399c6d70ff21ab439447318e621a843995179914a264a4b7c0b50e8a45ca43bc87712dd45862039160a2db100c8b6517787de0ba28bac1c703920fd28b9c26d055945c620e876b108945be38c87aea2a320bc8a8516d905e19843f58838a2a7108c8a9516b91ee228e4c688a29133455c21f487990f222628b4c41504da0bac0ea89b50a8e0aa24dac1d5082a0a9a471c98d11c511be23784710ca526c64da89b10051459e06d81df055d25ae4b587b0a2cb04943f285dca2c71d4c14151618cc21d4c41d515f86264576136841507e9456e0c286610325456641783af0fd610fc41b9157931623da8aac87d125217ca8a9c30b06cd45463308838929322d447fc985117d21ee43d88fe90cf219c4a4869e91b725c446d4969858625a446cc99711b1453e08c8028a29b16b42ee514b8f5a20ec4b5c96b131726344c55149830e109c22181ab228f23d48a2c997115122c64a288b0a2871054154514187fa061422180c511fa0654452c8791149111e22383d108891a260c38679084e06a2343c6890c661a1a89fc3a30846111289ec74307e6194a89dc51d0ad9) (q (ReplayFast.packedGroup 6 0x23244c388f3120a245423c92a10a463ec43b8836f053a48124a5c98712961a7a146ce1d08ba0bfc1e7829d051a4d16189843707e9487641f921ca6771b541099318a5bb1b5410986ff263149ce0e2820e8117022c380821325ba410499d904b24e61cac36b9338a677084c820933b1fea086c80c9007268705c47d8934186fa4b3a99dc7010426071499d820ea67f1c04270933d8db21cba99dd04106f64b22997d2b920914b76045821309d61cc4939c7cd200d022e819805f08ca4114109849520324cbc7fa81bd0df6401c93986fd0dfe411c825873501164b7482092c702ee243c7c4898708b6252c1e7869f068a1f5c82452dda08a1bf482387350dfe412c37d81bd08ca48ec48789871296241434f92fd0fae4b72939c213200e49cc82092cf02e205dc7d88f8906fa116c82583cf068a4ce640a9048a4e74bdc9978ff500be4c2436c902924e6119423d5337921e48ea99ad2f700be119470e837d06e20ddc7d881691f12116c1e7833f07ea4ccc77e93090db240a4295847924e749cc48153338092065c055828b01bd4cbe02f8465038a1c0c8f8820f1f620dec82592a1121e261c482932f266305c4820532f88ca4bdc0b49323a6023e2224ad03300be1194109808304363fd480381c50e06083493a82b3208e1cd437984951226259649c89650f021e7c39587310db2141c34892e788c206da911d04325ce488c991932da0324cae3e087010daa4c5c395531b8daa4c6a91fc6f9247d4ca62708728a64f406411e932586f6083a991d2b30e0213ac98ec6d5263d488e973904324463fd481986d5263a00ac01992a3205211ac95dc54d25761232990c35702c5488e821870325ce1b54911931b2031488e91192b2a63f1f043945223a0861c0c973903300be119436a92f7012622044c3890524454c7637d9240a63708f498cc7c10e55488e3e0922325f94c3e0ba8fb11f124bb630191cca5d320441c58fb0a5cf410c82292e725da41049748ff500ba4c3c80c93131102261c482931909c24c5481453198e024c5481486d90e5e4c5e1279006a62b118c98853138e0211b470e809302ee00ac01992a31f1240a427086d9091a12a42d685d30a7a194a988c03308f54ba682292ed20821c0498892e920314c46822930fa5da4aca986c27507e94c2e380846d0952204427087db20524be4824522fa45e241297cc03325714bb6380846d09d612a430085ff1f62412c02d92f9110a220c479893912ce231c9768ff5037a1be41b181f6a5db1c0423684eb095217fc82586011f6207140b79019047a083439882b30f3e1e3c82387350de21e02973d04320664b9c9769042a6131f343955307837a1bec0fb53058e0647c2976d2f725da412c981c6f724814c062e692fd88f640a2976d2ed1fea4bee97e8fb125f60dec0b79018a5ff4bdc92052fb8e06071497d52fd8e0607141c592fb841e08e480352ed80be4bdc9768092a5ef00cc01792f6a5f3024c0b4803325ef3e242e69028a5eb00bc92052e7a08205ec80c92e71fea1c0c97452e7a0824bc4973817b20320df4803824f259d4bce23281bd0df607dc24b83570bca2042978d0330df606f4820805f20964b1c4898939118e07dc1ab836302ee3ec48d68f88a5df244c96981f4a5db2214975c8f3122a48ea974d1f125cf05c47d852e5a0824b260bd9018a58f119437b85e7092d49d616791e4a0e70934051490d921a015c93a8e9f00e601bc038806d20663ec47fa90731e764b1c25584bb2082172c96452c7a58e084c10e9019200e116c05184f920820f3c952816d1f114b5e1ab83cca58f4b1c82085cb09f24b2682480a3104240641269006a58f06f423285e9092e244c49c88c703ea0aec9649046a4eb243493a92c70b9a3e240b48fb100ea3cec08290071dfa4b5c825881325bb172c82452d788b60df497183cd001a005c34881b90b96171423f819d01c6211417c8862a58f410440f90490bae4a2a93ac90d203205ec0ba9041244b17347c4490da4ea4b5c80c8e9f121a01f403c92dd1f61243693a92d720323a7c70e890d0426087c8038ff508b601dc79d8105079a3bf4102837306da0bf414dc29b05160fd2486d0330dda1c4493a850925ae40648148e9f099600cc2318057121a01ec7fa900708b64b1c82092e3209648944c2890308f54b8e30192e18d2218c296fc8bd20914b1e40c904b06fa0f24952928b82ee3e22486d0330dda49d482292d7203240a474f84cb08c6015c7d892df1fea06f49638951130a22fc486928b029a125a96fcfb100ee4b7679d8105200e3bf422d817102d241047c48691032e06e296dd195121d4b5e412882120824b5c82452d980fa4b5296bce9f02ea173c7c452d582de3ec2967c45b079949d68148073206601c47fa806f1f6241cc822805724ea084c10e9019259e401a969c939118d4b4692c8902a59f01cc38880a30a0a4b3622d92cb8d2206da93ac4b124ea4b1e25884630e3e1e8482392c9119223cc48a92a1258d4b2695492c7908e412a962c29f0a9a038a2fec5fd0ca54b0e4b38780a58344c495fd21112a14af61be904aa57700bc7c4803320524a8c0158e1d032e17042e9847f01c202b432952b988c61b3c23d52b7910a4ad6479891522614ace0bd90408927119424952b18b5a1842957c7db0dc61af2956c90508f54aae02481972495) (ReplayFast.packedGroup 6 0x177a9b3c70108da13bc25493610c16412c8f8881d20814d8627793591f6240649ae91e926c14d9604f9363808605ac7c453619f624064825816b102e3e249afc5cf2091178e0158047257240a22efc5df0c8e178a9a8c0a726a14c8e0359322a6bb05cc820535b881e0a9a9aac16d26a94d6612980a2a57b17942f392bd02c54d5e0518503208205e49aacf8926a7010c04c5351a6964b1a9a7c6fb00d611941d58621260e4b4c24b534da2624d2e07e9349912224429a3c7cd0dae4d0e37f872aa66f24144c3806b266d4cf610993358082026290ec6fb00d64872961c04101351256381823f011713ec99e4089a086022c96192e920321c0404486bf200e093c24a469b8d361a54996c35b03ed4bfe326860ca5e311ac02692f0a58740cc97f904102f64b0a97fd32d25874064803824f011a017c04486950d2e116c1e6835725863bf497f932f9fea487498352c3849e116c1e783cd06260d5c02f8e1d26123e240b48fb106f20dd47fa829b260e0bf418388c905661e7c3dd88f32586411a996c08902ea3e24911c5cd0b9e488c814532b867e0f3a994c37d07994c9e19f833707e94c8e96392d3247d4c4e28b8570a47f06f491f52e982de05ec7d891f120814aee3dd9046a547065c07052458f9a0c12364c6d90e5502260468085011240cc95d904b0d923fd49228efd254604148038f3b26263ec48f8904125d223044c3890502f605dc80c8f89049e116c99f83cf20520d1499752e98df206f40fa92e903ed4c4e0b8816f20824064275930f849e4c2e3e68730a48b02248198e1d200e4c2c8f8904102f605dc80c8f89049e116c024819702324ccc1e683cf248a0dd419f83f4a6173ec40b4816f1f124064984c197254d4a460cb81aea3e31c0423692908d930224819870108da1b248f8901902f64104948c4eb25214bfe082900701d23cea364cfb1038a022481987011c3a401c8f28239041e05a40b78f892032116c1b683cf067e0b1a074c2cd23c9022604486c9005600cc01792a320523e24803854d032e0a7c07449658d5e1ac401446c992ca022436a870325ca401a044c089208a1b244b2c9651fe94ba61ab82b323794b56232836325424c1c969d2d31225259695d904b200e017c93889851206259482092c702f6244c80c8939049e116c46383cd06ae4c1a4b2c05f08ca4ba480c824f08b60f341ab92d5260d1b2695d904b0dee017c24780830e06401c8f2823924ea0acc364904712261cd44b252bba00e1bfc95d86d50f8a1cac127901902f605bc0ba90411f624bfc7c452fb88da1b5402684e125e3153424652bba57640cc80391e920824bc480c824f26854bc68f492b2a5d71b6499452bba5f63fd497892eb2082401c02e817b2032116c95d83cca5d74bec7fa9045200e4bc437f92eb20324cd496752eba5f64bac7fa52ff8c06497a978d007049e406495992fb1fea401c127901925d74bdc232805d25d64c1c1ab835b261d4bae4608987120a4ba60ba9322a5ab4bac46452bb8df611941ab837d260e3ec446485e911e6245424b52b588c611ea8f4c46d0dfe13ac8f45205a5aa4062364d275208e1a663799130853b065c02480e08117410c045869904261afc803829d0e02125699f872b20521f143659044853b4aec8258699092a3fd4803821b20320174109869520660a743e292050426401c10d9019053a1f1439884f720521b3c3649048a43b4ad446446c988ba487214ed04b00ba1a6c34a90450d921b2c82490290b96410496389131272231c97487cd05394ba61ab92cea5bb0d141e552bb8d32401c10986bf0dfe4c2224ac69904261afc381872b0e5e125480c91f11f624aec81486cb0f82411295dc4f7266112560bd900720821f1427584952089488e36790489107017c96346998d7e1a6c34a92230d324aec82092dd20964ba47fa805d2626220c49c88c703ee0d7499652e98d7e488c34c92bb20821c0498d92c8a5bb1a5435f92230d324aec820869b25ba3fd402e93131102220c4c38939120a231c0fb835726564c2c80c860b25a94b7634c8701038a4b7499352e584721f1439552dd8d7e488c34c92bb25650e061c0838707e94aee38084eb263d1a6634a90330d321c0c37f8ff525fe4bc234cd03324461a6496e92f11fea4c6c97252b78d2a490234cd03324464b748208699205211ac02f86bf256e024c01592bb25454ade34a92b68d33017c01986cf01261a6482452dd8d2a4bfa911c69b0d2a411436486cb209240a4911933f0b964104974904b25ba01749a38ff4a5bb4c4c4418939118e4d1c7fa81f706ba4b729a3c23d25914ba6380846b09c212a499f860b1f6205bc96ed3172031488e82286cb20521b24824903324461c0c37f8ff50b964bc2911c05f208a1b2c81486c92092172c8209223110a23cc48a92c720961a663ed8698a447024c0bd817102ee00ac95190191f623e240cb83450eed1a6634c8695110a220c4798939122a231c24b92f30bca17a49748ff48117410c0459222851b1384396408b81161b54109828d0e024c62146c08b25ba412c109903300be1bdc99d86ab0e063fd410d9019200e1f141469205a0824b1c4898939118e4b3c0de8357053b07e4159845b06090a3610990070436406496787c50e6213dc81492f7037a412c37b805f08ca1b5470e8357051a0acc21a81f91182))) (q (ReplayFast.packedGroup 6 0x24141139019200e3874109821f1fea4b6403f870f25ee11449748fb102d24cac7c452d99d3e0224482822720324b647c4821f1fea084c803845b26fa412c74f8089120a089c80c821326614b6674f8089120a087c7fa81c5044e4064109900725b24dc47d8537d86f60f329abc14301f54c4628b856ca5ef0714107820d06da0b1a96cc1691d3d4a2e0e292d8920b3a7c0448905099640a426990410b9a3a7c044890509a6410425f903309564a2c966c60125c14a2e97b8e9e920b241494592cd20824d5c74f447b88c61b1423d4905a516179496690411d3e022481984650dda017c24b890f130e241440f904902ee3e2404485d7262240a29bdc23525d14b268b5843ca5174b2496690411d3e022440c881f209641249bd8ff50dde01740b88fb106fa22f4423870b208e40cc9778f3b00ea4a2a8c9c46523254dee386837b11794b26966904125923a7a9bcc51d0ed94dde0cb937588c206e2935c5d324d54dce0de82bb03e94dbe2b28652a6231b1498841f7837a07da996c1bd0dde4cb29b4c6c326d14b369b792cd200d4dc61bc807b23da082438482cd0ae54bbe0de869905764bba9b7d0191d3e05d49718f88a6d3412436285cb20514d960828092842301ec0e2838b04214b7e044882125bd4d863769130a6af02240b88fb10c164d5a9afc6970e3d4d760cb813ea6af206482552e9838a4ba2945d1cd25154ce607f8028a32717a424b4937838a0e2c8c9492d8bde19144968981126d4cc6044881320924c961a2931788be0f3a974c37923254b8e044882126bd22fe4c288bf252d4b663869324a44b1cec3295043a5c6412a4acc88512b21c7a24ac79d23e9022682180890956125439890070f9a410a24ac495262e410a8f8c07d23e116f62de8652a08b11b403e860b0951155e1289044892b40642ab849500e6489482081792662010c7c45225a086155c24a807323e2489295dc051091a174c9a54495a0323a7c2ab92d9092a406474f90430aae02249749049102e412c8f49041099240a499f92bb1df94ba62ab80890956410c38084950dae1cbc39492bb8f9a095224ac557011212ac821870100fe4aec24a823f0e5e1b5c9b49043011212ac2ab901923e24d9295dce9f2086155c03f92e9203141163dd872c8aaf4aec02b903308ca410c2ab8e9f00de01c40368fb11fea3cec0de86fb208a1bf437f904720960aec2f683632671411604490430aae3a7c82282532066022c81484af25124102822d2bb0aae3a7c0388ff500de3ec480c835b208a401a987c18f248b10ec0d75045a0664aec2ab8e9f00e23fd437d81bd00da3cec02b80890956410c12887310f3e1eec3e29047208a0aec39a924503f1155e9878089206612f42ab9040a6734ce40fc534b8a2e194a95dd2bb261f4c3c803488d930a2232987d043011212ac987496192f2258297bcf8902d23ec295dd03325764bda99cc8c911e6245424c533181124bf6255809aa5ef02242559041095e40a425e92051d3d4aee04484ab2086401c95d8e9f25d7094498552bd8086027a95dc557206549163c08967919223cc4b35225a032022425593631f614816023809a8aaf022425990290aae4062476c99711da0f7a2abc17524490b2633585568113410c04482c9240a01cc74f807d248a3ec2938c45b060d491699884eb261e401a902c0731d3e01f49024efd8e024baa164c08900ae410c81984651dfa0b24037807100da3ec47fa8f3b0df6401c94490410bd2125c4898939118e06f4129845b079a0d5c0fc82b305764aec18244458a464a8a164d04301123a7c77e82c9200e093c222904102ee3e2422d83cf26520d1499c904a92db1aac3954445a0863a7c97b861701123bf49388ff520661bec1649007049e01d479d8141037a0e64232805708b60f3c1e6831306ae4914092817d113e26044b688f9127e11140fc92bd1181111630b900720860adc15d90470f761a443d784450d0e3682922c6fb037a119492281f9118223244c388f3120a245434c90470dfa1eec39586bf0db24bf2922c2b30576411c37e87bb0e560bfc36b8337882a0d4a164d34b1d3e3ec477e81691f1249c404090331fea1bec0de846500ae401c22d83cf079a0cdc1ab82c9092e244c49c88c703f20acc92242c99dfa116c1e683cf206638742f6904b06ee0b229a5d3171df90b2692282c9035e105c1fa52719d3e01ec7d8927126614c069a58698a4e301ec7d88efd047a1c0c819805700364bdc0b48f89260211941bd904b24e24a82980c4651c3a0f2c1e6820b066e0cfc21883f505ae411c34c9271a57a243a77ed2711df94ace10980a2a4e340640378fb126ba140c9b780a29dfb40648198e9f2566406402b920500f63fd497b846502ea3e24938898512063bf295ec987120a3bf2911c6d50e721ecc3b84efda4464c022f1c695226102861ad93068113410c0448e9f26c2022474f9043206611949ab82532512028404c904109f60044015804120523bf49b89305257a3fd403586fb092e401c4878987120a178c23b847b2092148c29586bf208a1f1439586ab107e1db29b8c0891d3e410c9ab82530132010c7c49289208205b47d85357a0324d5c9b7c251200d4d8e9b1809aa6db07148c95365a6ca3ec29b5c04301354d9e94980fca6c31c04277936123e24d9c80c825325324cfc9b4c09f0086) (q (ReplayFast.packedGroup 6 0x3fc2820c06f2082482a9cad187269d4e4e80a85271ded4e4626684c120594e269a786c5007a254c9c0d19525694da61ab91cca6c745140d453558a3e15c29a7c6c50e3d4cbe38384a8a60f46cc982d2d323d94bde36a8728a5e7149c90352ef806a4bb62938476a5cb48cc8d952d58dbe1232966c03510d14aee40e882520ad4abe3f186bca54319342b7527ba0323d1a936c2bb247703f494981f4a36b46d481a84b7209948ce48a9203919207d28fdd00b043a3fb28f7c2cf239f1c2410651bda37a40d4256902aa37b130425a9026a36b133425a9036a30b1c3c254517b8e0212a28b1c6490add458603592f2a2a711ac95d514b846a4bda86cc82f229540a6024902888f3118c23c49978de64bba4c6c627269d261e204927a930b01d48de498180ea473a4bcc1c5236925c620491628c0711ac301496380824e0a4adc06d2705155e37e85568d37019c34d494f8daa4b924a6c46b255d251603592d49287119495040a180d6028249cc81321b124d60dd91ee832720bc8fd4185830a064a0d2c187034906ae0c381aa907b20bc41e41d38376074a0e8c1bb03a106560c28194832306140c8447588c611d223bc46308ed11f6231847c92670e6c8a941a9830e06a20d3c187034d07e60de81f8892f119424b41f5837a07d2493c2eb22f524864179160923f20bc8c24839905e20e224cc465093120ee417883a9203131c82148b3920222ca453c901114d226e480889a923b25144a148f3928a2482442c8f3110921c649c8870922724e4489491b92e2247a48bc971122d23364b888cc912f25c444b48e593022392465c9811195233e4c688ce90df263443748f1931a247239bc9970e6d19164cb864491cf265c473431192c60c4228ac9790a2923be4bc89269113261c4444865930a219239bc95b0e6d1a7e4a7869e91bf253434f464592661912467c9350c89145648d851487bf23c41ef486f91de0f7a188c8df062109ae467826a801721bc005486d90da002a432c865001521c6438800a8d33019434c51f380de4cd28f6c06b260d0e562368394910712f444151e1838649b28dfc1c52465073e36681cea36701ac91d519b8446480a8b8c07b23d921ce03e8872a2a31c0c8f9504580ee4782091c18b024509de0e38276841b0714106420b838a082a0d1c189034507b60e181ec83d7070c0f541e78386079a0f4c1c303d108260e28208895311b4254431f83920c7a0f2c1c303c940ce2059150891b11ac246501980f646ca803c70b20893fd603d930481d301dc0744f3b80fe466a70ec46b237d227e338917090d701940358f308c07150c246445187de0fac1c7408988a2387403786030132022443590071e76114438880470c561412301d0072066227c0358ff51c3a114411d860320313cee2288e1d00de3cec956d04101313cee8039033113e01ac7fa80651e76114470e806f239e07ec0b0486ba00e40cc44f806b1fea114470e8603203208ec435504b8b5a1832820c01102bd401e2288e1d200e410427692cc911b223448146978d2e1e02824c23b25d1401e70e8089104a206440f9019209641247d8c60b1f131c2c1be88bc9c3b11447d8900700e24ab480c816b1f1238749b552958dba4a5270ed2ad20323ec40b9904108a213b470e806920650ac603881c5046e0b3410642ab85560f9415852e38c9215c2956c451200e08ec956904125c64b3c44f52e388a24ab4820900704763ec40349033259f13b405152ad88a2401c11d807126aa3ec2803cfb108a23fd4033889f00e64ab4967904102da3e240219383200d4b7e263847aa59f1144033889f09da401c8398450a55b3ec47fa80671c3a41047d8817320314a7602384e3013d411e05380fca08700f423d5029832e04fc00f80de9c3b114444f84ed2702227c7d8901908a213b40399362921b13b423685ff0729227e0449033113e243425584bb0962410481485cb2092204c821490d913e022448690191c3a410440c904b06fa4b3a70ec90d2032227c8038451049a11741e783cd06de0dd496f8f89253a40a49b4903308ca38749c687bd208e1a64487898725594a9639c876c921b227c04490330dda0ef41d5932f0c07022441286032081227e7d8889f1f1205ac80c900708b605b49659040913f40cc0449007254a410448684b12052172c82488211026227a952c4510112209495292ed203124367d8903327223fd497190192712227e825900708a2406412693690c2e010c09280830112387422d818101320f341e7889f06260ddc4c0938d11f224fc34384470d221f244868b6ea723401c2288043270b01c49c24389871205729c7c21301314bc636f92f0a55b00f4956538d860a4574183515f860a0c1c16cc43522bd083e11d8071038a48cc38482d705b2083a9c5c04701314da69b48088a51701c411d928a919323cc46452ed849a4bb29c4c08910264b548248213068a401c976c45d079d4b7e228808900de173c824881320960df497646039036412c386860307164b7a996c21d2659083e107938786da0fd223cc039019211e29c2c23701314b3e2289007049a4b3a9c1c24d01314e068399006a6ff117c0db537d8a2e154a9b8c047266301b404d529d808e13e494e513b8e7244ea8d9c1c5071646ca96cd2c10e3d4afe95f871e9d3f21a448749058c9a1852228ce9f0112) (ReplayFast.packedGroup 6 0xc3c4a540059286084c255824d000a1b047fc901d279a40dc126901d09da05cc82646c1800a093410989430956259c7988f3506b64c1c3608f3892cf001412689430112259c7f78ffb0dda408c7f94ffb849a3fbc8128ff10d8a018410984ab104a206c7fb8fff09da3fcc4238ffb257f44c43d292bea04713b4811502589f2408e0b98ff692cf0184126821309564d7c9688967202e25144cb9025108e40824b3c6ef042613b480d92bb103e1c2c81187db1022211c1ab9021252e0aec3d289670f054b463778061042612ac996835b118e23fc4898951236605cc96884ed204e4d3c40d87a5207e211c81d52d1a5a240aa9afc061049a084c25584e309f24d7c80b901b128a265c983902520420d5c382881f117a408a9afc061265a231c48991b327a500161268943042612ac0028f2b1e623cfc79a86c126be3ce2990d33725e546f64a88781a42246ca360c4ed104a3cf2002c24d0426250c2558089000a3ed47d38fab0dde1b047d793070f02211c9d146c19f6a09347d584ed104a3eca002c24d1286025404b8213095600149cd86c10a0a4e4c1098089237a3fcc7f78ff100ca1bb4898921112a24d3c3d2881b1ff6211c7ff51bd842602248de9321202e40548d986c5260e243c9088357232a25440b1934f003e04643d38f83203e00f414f93d8a643018c109932102c60d5c0fb88c7275e244c8d9882127cf173c81e532180c6084c08c93af264207da9ecd2132793148c07153af9182231c8ca89132366409c8218f86a58b00f495a46c1a73600144a1821309564e4c1268095012e084c2558089275e405c7f786ed23664c1c908835712a2058c00f92c50d82407a9d7c4f9275e13e404a8097042612ac04491bd104a40d48d9930724220d5c4a88163003e4b1482786c18d821e9c38f539b849a250c04a8213095613b4271939b1fde018c92f93bfa03a1bbc80d90151f064f24480870b1206207c47f902303ee1f6c1ab8810a737084c044939b209a05e492f8f8ca7374e6c9d7c8251fed4e6e031882520560eac96853998a461494071829f209d4b4640d90530dde07dc47f8951269e211c3d29050800b09344a18095042612ac044800527264e6c9cc93bf25a23fcc9d78ff0a5a306f49af92d108c6409a9dfcefb1de601944cb8f031036211c78352d1814e018c8de935f204e00e496853998956084c9c984f9104a4e629cdd01726be3fba9ccd03526be3fda9c9d0371ff24d7e983932186ae0582002c24d12860254255808909da138c990925f000a4d7c80e8ef72726041c97989070c4a23bc2c7400588c63fdc7c58eff209a06f40318035020e029c9798903120e2194445812700094d7e0bc88251f194c8680a902b02f2497c7c252d1a5e6240c47f886503ee045499051b5814e00e49df4943811241048da935f00e246149cc8f2b1e7201a49cd809f0056011c02080431e6e3b8c793852725a23cfc381816b25323cd47a2928b0d9e3d1c23e92db12854b4603492d0a7334d7c9ec9398911b03f44468476a7c73ebc7d68eed00ca029c293888f911e03f29ccd39901454f7e80e8ef725a240529ead00b20064b4477a5399811241048da935f273201840389185047608dc802900102e64f529edc13702454f56805900120121bb496191311dea243c8ca92f32763400c2e5882120214bce01c92f2a73301c48c29399013e011c02093b0a73308dc7d4535fa6be46d482093d50146084c12993db1f524f7c7f7817327314f7e9e69000a7b74e9c80253d5a5d64d7e9af93d51e654b4e0fb92d3092d4f5e0a68496a7ab4d7c79f9041236a028c7958f3127aa3ce4109824d279a3cd29eac3951e8e206c8398f34a6bf028c9ed91b520824d7c7d480610426402c8028fed132e4c1c4a2900f06ae404c38288bd2022207c9ccd2e120114d7e9ed91b520824f7c12691b501124d7c9cc80410136005c9af93e30426310c0a693e5032e4f5c98393d51fdd4f5e9eb9016a7cb06bc17b80dea7c7052407a93e31a314e66083821327323bec9e68ef6a7c70bac93f80e2a7c30d5c98353df849a084c7d78fa71f560eac98353dba7b6028a9eed00902da3e029edc07309521ba499791b520820224109878127b601cc99784a90dd2084c3c0839507264b0c9ee81071e023c1c40d8ef6a7bb2ddc0a68b5ca7b70934039809b00824e7c9afcb7702922c223c0cfb51f4e3ee403182bb0f4a07d446188ff12c225449af8780a7b308fc05153d782d63e1a9eac16b1efd4ef69de80fca78b011c36c848ca36b4b848da51bd8dde1bec81b51b5811246f48da92eb27894f4e0b99034a37b46f49e8c047279f01cc04d53cd86b64c1a9e5c5710a2e02b605680e0a7934aec80d53c78f6e1ca29e2d009096a40129e1c23f00e202729e0c319024547ee8fd9000a77f4e7497953bd912221b29ddd2db092d4ee62ed93b78c9a15429dac5170aa14b4601c92f30dda4b429d9c23700e247ba9d8ceed1f6a3ebc7d693af8dda019401c92d125e54eb601c92f30b1e4e464778906a37b46f4039917b272240ac261904ca7573bb42f48efea7531b7c9be52bba576409440c901ca74f01cc8bd53a58a3602ca9d1c35b06ba3eea9d0c5272425223e4478891232a24442f1c5e324254e7e0838ef4a73b219448140fb911a03ea9cdc2371e654e660838ef5046e3bca9cbcef30a4e)))) (q (q (ReplayFast.packedGroup 6 0x2244477890f11124fec77f9195280219f49bb80a5007a3e2a45fc94309f613bc2558089117e1bec8d9890f122a465446488cb020e259c7798f070086026400b93f52366243c8ca8f75032e4a8c06f8523053e11d43658fb7261205cc80f4f759bce3bb40b98f851ded3c1e3e686fb2366243c8ca89151192041c7798f071eea05cc0b68f831bf23e1622d8f7f879a457c1e74f07820e46cc487919525dd3bce031806f23e64f64008802b02c64ae41ab8f0503f21b5c15d93f91e05259e77c91f31f5a05cc80a93091f09232e45f8089128612ac8d9890f122223bc44485030e22020c9fb93ed255a1894a00852327a6010499a88cb002e4a8a465c94309f613bc28191632542176a45fc94309de020c04488bf202e116c46581071df647cc98493ad1f5d232e3888621119522fe411881d207a4d1c81f40fb800a250c255808901f6019445f8ff90dda44c44878911232a222447789671fee13e47f886c527f63bcc3489377258a3dfa4b3cff9091e185c40c881f268214147ff8ffd08b6175c9948f7f02da3e9a45fc089128612ac8d9890f1222465444488ef117e259c82684f9205a4fec7808041266a005c9f89055053e059406f8523032e3e3401e847692cf12ac04491b3122a232437d8065091e259c22d83cd06ae07e415d8f07259614127c3c90f232a11d2783c35703f20acc27c93e120a1259e25592ad23662454464890f232a01944b3932d203613e49ef90150d8a11d42918525273605924b3c0651f56206c10e899712cd22fe4a184ab011246cc48a88c9091e020c30b8505008e4f6445f8fb50bd205cc80e845b1196041c0b68f0126123e3245fc6fb00ca206440f88bf08b60f341e7835703f20acc15d896702da3c1c1a293e120b53c1e7c788471f21259e7dc8fba917f123c9af92ba81f702244a18005095603ec7fc8ff300e6138c9cb40fb8112250c00288bf12ce03ec81b84ed209903ee4ae847309563c1c2768faf204e405c22d92d720723e1c98480fb1df540e6377846300c606f408b803d236a3bec81c92071206241c47f886511de07dc0fc871901de1642813c063265a20849f393ae9e0f3ecc81a8073266a3bfc07dc10701f5259e8f99026917f018c0de89430956022445f903700e6138c99a8099205a3c049c9802b0086029c2938fb526d23e3245fc0891286259c40c8f07117e4d7c81f48bf88b60f341ab86ef00c612ac03984e3266a026402192d1117e240c48388ff111623bc0fc93fb05660aec9f08f029e0f209430b93bf202e010c039809892cf206430b8063037a01bc8f993d912ce00440218163277e0df49918f06a6833fe49a08ff6a81740dc4129016a77f4aec03188250dde405c7c184e3108e40549df902112021c6415d8782a813149490353e9a7221642813d0271fe613b47fb502792ba01bc0de8063204e13b49f49036a04f018c0de904d26463bfa4aec95d09da409a4aed03509c640aa3c1c90312ba1e0a9a0c8251fdd259e0a0934109c640b44128819103e259c80a5341a06e209440c9017268240faa03d2ed26123b8a976c03925d950168f993d91dc600aca01c527266e11daa00d1b3245a163a9ffcff31fee3fc403292ad1f4e17a4249890f1222222447793fb1de605cc0b68fef26123dfa9fec19701be0a7c23a86cb209d4fee08393eca7a73bb49d581731196116c77b4f759eea00f423b85230a4a059414f8fb6a5df4f4c97753f98f764882977ceed25de3dd29fbc94309f6140c815871101064ab47d685e902e6405422d88caa55b01bc95640a58f9a11dc2929399209e029414f80fd05660c029fac7bb0ae54fce28b854ea7e314943658474a7df051c0fc53ed814e00e429380cf0b1e063c9f5c67d036103ee03180fb028646d29f4d3231df540e6291852502ca0a7c81c53e188ba1ef418251b588c6018c0de91b481f7029c07d92f2a7b301bc04c48cb96422db411588cb11f2111a9d6c16d1f0d3ee64238fb8a72f3fc499a8ef3272e041c05392f300724eb4483867d1116033c230818f03714eb67f88ef3272e4eb29e9c16d1dd122fe48088bea7470d142ec5393a7263c02991c463014e4bcc01c932312054e4e01c8463014e4e4a9cdc29f203d4da6231811710ca4da29c9c52726464da64818476a647219408a815ea5a33eb47c2c16d1f0940960b98fb4917f4bcc7744005928612ac10980050a0613bc128872104a622fc7f78ff7103a4d7c7ff48bf917e3cd479e8f39104620747a28f470fb64f8440848bfa012401480093232049001600288bf20153e2633185da917f00147998089128600147c488bf1fda250c10992d0a04f13e481352d180c212ac968535f908e15ca45fc4ab09da138c7f690090426206440f90230dde400c8099011269e1c2c45e895106ae22fa968d005128a265c7fd502f88be06e27c4c0051e6602244a1800504ae3e247d4902f1fd9410e4a8934ea05f12ac817809504264b441ab91cd200a40247c091b309f2243c801919520854b462559307200940be1098819204b404c0319005132e211c8074f89812a084c25584ed09c640bc8128f2b1e7a206440f8f471f123d12817cfa71fee206440f8fff1f123ff2812d0090dde018c40c881f12ce1b14811871f12a625448ca88ff120207dc7c093691f51408e3d28ffba01e211c80949679f5a40c47c4902e8d83) (q (ReplayFast.packedGroup 6 0x44dc85d82d3276641ec77c8ee901353be6109821d1def4f848744ee9a17601b40208ee9221213e44a1912e9ddb09344474ee9a17601b43d29137276641ec2b59115096e3b8c05480410d8a3ba489284e909fe44548978781103e209445a8903227243a47b79059007e4834909827927913ba636287a5226e42ec126824321d241642b5803f222a4c1c3c0839f116a0742771c6ef013225760228043008241647d28f2525e603ec48587a5059644dc85d919b05a643a412693e08d2f449488486971ee6257404b80411e4a0b240838ded8a4e2c7a4aed12f2176250e9c1888f904a43a2446c03f25691a5e10c821d217641648748045270516f6377821f03e9124e16d83778e1246c2107c2db239d03ee9ca92f2814b17242de40059286001405280fb1e7201c41078f2b09da3cf41bb8099008605b4793437784760dda107c4ef1e7e13b410740fb814a001403889430956022407d8099002200ac02380411e6e3b8c2938f3323de3d0c37984931e7e140c79e84771206484424884530bce49ec79544938de64bcc4819211226201a4795901902c63d1c1bc881b1e69114e034919281f70294002848f01f50dde0b98f3481f708fc11d8f3f1e6a03ec2b9420fa0923d7a052c00500e2250c2558089014a13bc11f870309f608341599335041e041c9cf80991df63be46f6802b0de61a644878911232a258423b92b50b061a5a107c005014a08fc03893350e060834159894309f613bc28184ab01123c04032888d12ba0ddc1078eff014e149c01c888e841f01c411f8703041a0acc99a837700ca3c1c9d58eed1bce124c4878911232a224407e816d00063ba495c8f0502e63bdc1a2820f08a60f3a783c065014e00e407e93e3112217a4488849286ef01941bb8f852692124a446cf0100ca022400280a5047e01c499a8703041a0acc4a184fb0a0612ac7fa9019111a3bfc82980a70dee4d32446cf0724be223477b81791dd12236032888c9e0f019477c935120613c0600280a5128613bc038857324ea40124aec943014a13bc2b94377a05617a47d640a5800a01c44a184ab0112029424780651e0e08ec945933506ee415c78086f7020e029c8988911112203f415991bf0ae50dde04480a500ca250c2558f07000a01c411d933506ee13e44ae93d486ef01c42478505008e4e0c1bb4f07814a02240028071128612ac4ae8f4509f23c1a7c6c2931f171cf446545918072149c2c845e38d06233c49e45918b22249449191952422178a446c0a70072149c4464f0780ca3c1c99e93d486ef0ddc8044f4592ba3e2c8268f4500093e2e4ae9009000a25741bb4f878f4a403a4aec0a5091e0014038823723de15ca222c31306950456386820c814b250c08a84ed0c2e11144ae8005095602248028071046e47bc99a903b1df61e9408380a49f0b3eb477c8061208d3e0e13a86bc9eeb19342b84115800a04548048f4586ee402a49bc43b036d1e0e28b851f254504560028071046e4d4c08a845b266a06bc8ee81a3082e0f3a08ac00500e208dc0448115020e3e140028071046e4d4c8f789430112502c271870f041a0acc3c18f74822b0014038823726a647bc4a18089022a001403889430112502c95d84e30e1e24dc10682b31e8a1e0e4129021202a3e0c37587a50f0624027c2d3351dfd3dd699a8f00822b2574222811520693d16812901c9e830de40b04f319036404a783d00b20064004376881b2262408c90890429e0719442b74ef38d561db26f6c07123de4cd478149678e82232e0558276888b111481b85032069111627684ef2099045603884ab09da402411b91ef266a414408a8efe86ef209440c90012516404a08ac7a5014b4bcc29393e8800b029479980a51fda250c46584fb0a0612ac1bb80892366243c8ca80a5000a045480490031f5211149cf816d02e6010499a8f812002005c00c8197254604fc291834520221b3c23a444586ee029404489430956001408a8fa91196140c80484fb200646cc487919525da3bd402093350c4a005c9ee84452801232e052894309560ddc8d989151192402c0328005022a3ea49969001121e4654465900909f2400c362869108be4b141e781b9027a3e02465c0a506ee402c247881926be404a45fc45f10d719f40db4115a366243c0de806508ca01bc8f98ef5014e497c0af8f81022a4b321bbc089128600140529005095613b4277807309c64cd4804939f2016400c77a92f30a4e241c4778819204616421b8c6fd0daa1ecc39540ef8daa1caa052c005128612ac04480a51e620dc479c886b01de3cf428184f91e7e3cdc1bb88ca917b06bc8ee81a286ef149c45f8ee281df250c1b88f390df612ac04480ef1e6a0ddc27d8f37280a3cac2f48497121e46540b694071e4d0dde79f881926be3d1a1b8cded09da13bc79e8f3f01de206440f8f351e8e3d1422d870b117a0f3c1bb8371271a21540db48cb8d8a3e1c8d948bf8a4614940b2829f1e8103ee40d88471e8d03be4128823103a3cfc7a293471e8d029600289430956022407d850309de13ec9ff894301f613ec2778503000a12ac04488bf206a40ac23286fb2366243c4888915232a222447788c927f63bfc020933523e6005c7d99399014a03bc9fe8f8a81df465403181bd022e00f4434921301de1b2c0fc904f06b61f1414f92712035029603191b31222) (ReplayFast.packedGroup 6 0x3d1e15081e49e8b065c0d84f43a24a442436c86029e73106c1544f2b8dfa4f1a783c0450135250e369920d23164ad234bc7030db60cb6939820d03d60b640f442b18dce07aa121c3eb055908de15884ab048641ec11b80a28563090c83d93b3226e01c41588f73065a44540328699121e24448ca889112863c940538697224a041c07e82b323ca44cc9799109008e4e1234bc24320f608dc34b912f1ddb13fc0514697848641ec03882371dda442434b8fa512863c9401a82b11ee64ecc89b832d222a1a64487919525be4ad489986bf0e0614043e7872c9ddb011c27a809c92870ac47b9824320f64ecc89b832d222a1a644879195046e01c434b8fa5008202744a1850109fe13d4899912f120244224a1c24320f60ac49d9832d0ae5223e37381e8865b090c83d823700e20cb47928041013a13b4277912f128644ca196c24320f608dc19684e901450cb6121907b276644dc11b86971f4a0ac47b99125020e028c27184ed09de442489791331202149c3d293e884873bb419686971f4a223c8998f0700de3cac884803d048614042779125222a46cc4879195256a11dc35f86d30a4e41647928045052e07a2783cfeb0d2e3e94783816d225d223e7768f07225e1a5c7d2888f0432416402293d902da3faa74fc117014e00d42328e9f08a5223e783912f111e0ac47b986971f4a0cb47838eed1e7241648978f6f1e7f207c89c4f398dde44bc031803b0d8e3cdc8cd893521d209e479c895111fe07d41598f3d88b60bf279cc71f0f3e49c279bc6ef116a46ec47f895303ea1c7c159879f104a0c1479ac45d21d13bb67838eed225d3c1e19686971f4a090c27c84ed0a06442488a9133007a1b147714eff83a241624b1c279052e416410c89348487028c83990e905623dcc03186971f4a084c128824322664164377919b116a23fc1d581f6865b0ac47b980630d2e3e942558963224a3bfc83990e9065a442401e8f0720b21b4c10a832903a222d447f80a304a244cc377932d096207d47f59115057621cc38391369e0f12ac783432d89560cb482c8f078486028a196c6971f4a12ac77f907321d2172c89c832d05623dcc031803b0da208540e888b511fe3c1c97591329e0f4814996806f1fd53bfe4b1912509560ac47b980630d2e3e948978eff226612ec37784c7222a44240398047013a084c126824321d241648cd88b511fe07d415d855f226d3bfe25592ea92c712ac05184ab04a244cc25b84c3222a4f44884469792c644540398697225e13b49b549638d2e44bc021938520f6258c9b580a320e601bc12890e9072644cc77f84b11e0317348844eff88c2487a4b1c697225e13e48848503226613fc89282b11ee6019437684ab2262243c8ca92f31e4a2454464804312c602540378feb265a43a477f821920b20a5c1a081e49dff01943769131122a23240fa899705664f8489b49638d2e44bc27c91090a0644cc27f912505623dcc03286ed095644c4487919525e63c9448a88c923761b14021809912c6084c12190e923da41641cf803f03a11a5e02186971fd601bc04c8eed84a2093444791329dd346ec0e846978c2e010c158938520f63ba488a80730136138c27784e90d2e44ca774c043270a41ec1588f7300c21bec774824d08b6028c2558453122a232496b824d05623dcc0fc82b305760c143de91369dd305cc874495d89de0272158c06d12ba084c158938b22110ac60368ee921d24e0c158907b1dda12ac4ae802b008a416436982191e6e44ca771d33725690ac677490e91dda12ac4ae821300da03a415882cd22661ba438782091dc644541bc8f251fd601a4898890f08b6465418292f30b3e4492774c95d1dd24164036895d04263bee02280989ddb4acc4ae4ee98446085489980e920f5257677f825122663bb4884895d098612c4783495d9dda442477f824320b209448998efb049a43a411b907b1dd2257402191251f4a466c45a87811e013bb677f825122664dc427c8eec9e0f3c048924eff80da3bfc7839109008e13e404e4f079dfe3cd405184ab09da140c27f911522664494376895c9dff01b477f8fa51e0e44cc074907b1e56442401e8f35008a416436980a309563cde27792b5266e445279ac06d013a12ac7744f2b808e13ec04e4f07a25e01b478390e91e56442402393829e573bfc7d28ee31e4a00d477d84c70d8a24047749389121601143cf82cb20b2483422e8279060d3c1e412912e9e0b01b49c54eff80da4d4a77dc6e90dde0ac483d4ee980da026404d8251046e44cc83d8ee31e4a3ba4776ceed225d3ba627f84ed224a4c8488a4ee380823bec8928ee91e0a3b8c11b824320f641643778f072212130c77f4f0780da4bf436386ef00da1c7c4a88781222a138c04d4ee39e0a3bec8928ee901520104036809d09563c1c82c86c71dc6442427191150dda1c7c4a8878120f63c9e16681029dc73c1c82c806d008202742558f051df644947748ee31dfe41ec37482b09e0f01b4020809d09563c1477d912501520a5c07181e90d42120415891091dc641ea782cefb0152010403682131e0a027482c829701c607a406f84810ce64fca782c06d0082088c9c190e89df701b40208efb01353c062b091149dff00fc363871f12a646548dd9213241a148c13c929a9df7010427f912f00da250a77cc5430b513ba6020806d0f4a))) (q (ReplayFast.packedGroup 6 0xdbc792802d191203342e891250f9e181c7b98561222a4964481817b02ea44bc7d284fd0d1e17342d491090a461b4636992128c0f1bd401681052041174689b8479047241ec37a824f21d2091482c82371dc20dbc792802d1912033473c810b22be40b480f809302de3dcc88a88811fd601e48ca91bb22f6415c30385672212194c36c91531f4a0ca40e886d10ba244e28c9c6d103a111e623c930aa06312cc8984479a06241648af84792249457e25582371dc20dbc792802d1912033489b810b012622048ca905722be442282bc6d3274111e6255903120b208dc770836f1e4a00b464480cd226e13cc2739109222a1b4c37991b524b222d44818479241940c611b8ee106de3c940168c89019a1b6c81890572212464c3748701222a407c892901b09fa44bc92c890302ee4ae40bd8fa5227243a4027834503d5464e36d9193224a1f3c39551b5a26e1bcc11b8ee106de3c9401680cd2481464e82b9109046e3b841b78f25019a15dc839c10b0a4e0b2458f5057a0621b6c1b78f25019a44dc11b8ee120ae41cc892810b163a457e270911522971bcc80f50738f9e416e279872ca0af40c41b78f25019a08dc77086e90e02445480f912509e6406a80fc02d0216490280dc7cf0e61405e28c87429e8b0c4c1c84ee38d9e3b8a7a1d03d2229322611b8ee100ba016483d80e91ee50dbe644836f0f9e08dc7708f4321d2410c8978177202d3d0e11b8ee102f605d48978fa50d1e3d12644c0cd226e08dc770824f047243a483d805d02de05ec0ba84491fd644bc7d28f7323e2012488a8f43132d0dbe11b8ee1224a0dbc12790e9191244dc1b7823920f608dc770824520b200c412790e9224a03348168f73089302a411b8ee102ea3e94024819727c90dbe89282371dc20dbc874844920f603a47b98109203640d411b8ee101d23dcc02c80cd226e407c8848033012621fc9088699222a13ac985501f846e3b842e681751f49406e11b8ee1098a12e4884933f2229112687480cd226e08dc770805d0dea11247b98109057607d4461889101fa000c8168c89898a133c3e6c17522123ee48974449a26e1bd411b8ee121d2033405484490f9a322488a84eb2069322689b86f5046e3b8402e80cd22624f3448a8feb119201d40fa82b302051f3605482371dc2017487487cd191201d4081911505664b92644c2371dc247c481a47cd83de43a47f5839306b63222224c2371dc212e4224911486df116c1b7901f20f50dbe11b8ee1224a40c43e6829720b200c406691371cf240b47b980a920363fac03a83cd079e040c1ba836f22b9415638084e12531414e11b8ee1005600c40f49058a06f1b64884502d8dea017408490218576024c91a81f4819b44dc11b8ee1019a40b48999053206e3c940259059042e08848105053a176084c818505184261cc281bd0372175413680a8feaa06f40b4899802b001a084c11b8ee1206e41ec10b905900a6013c8848fa52072445482694032249413e8ca8476a09b08dc77087cf208641260bb912ea08713f4398503f922644c281ec5611ee540ee38084eb0e5d40e611b8ee102d205dc7f591f1225d40de11b8ee101d247947b982b300b2029c0829301222a1c0c11b8ee11cf240dc7f5816f02d243a47d2914b08b64caa81bc2371dc23fd48f890e9206b05ec897502d801a084c11b8ee1043e089c112907b21d242ec82c8053009e012c8848fa51e4a132c816911500be40d47f5837904120acc1668f73014e04149805035846e05a4770502d846e3b8411390e9043e41ec10992e91f5f05a47f540cda26e3ebc792902d019940c625582371dc21cc422487cf222a12e4892502d846e02447704449846e3b8499f91eb22121314892433f846e3b8425c84b3224a44243e79284819b08dc770802d042639e4043808d019a44cc16390590376085c110907b217643a438180e91fea3dcc7f580a702d205c47d2912f0b9a116c88483cf08c60cfc8a5807f222a1a64487891110d222449ab42c7842608dc7708e790db607ac0f4841503ca3fac224907b043643a485d8289058d112603d8696858f07947f58e79066a0fd422483750799079611b8ee102de05a487483411f49033611b8ee1011a00b41098e79043e089c112907b21d242ec82c82c7003201fc03d8077222a3fac7b98169014e1a647d2890f068222240f2813f04f2063c06642c7852a452c35081eb03d20cd414482c707ea0dcc1044295852a0cf40f2502b89c21232813c70f041940960f581e9067a408e14483f49f5f08dc7708faf20b2089410b82212266408683d90bb21d2407e7fa8feb203708dc7708169202f4c247d24f43846e3b8425584b909663d0a3e6c7cd060d3ebe10982371dc2406c874901720f6087c7d7501b842608dc77082271f5f42ec89982971f5d405e1098e7921763d1e7a3829703d24a0435086a3066a452c1638017041609dc1b983f4a02b05a47d24f47867a3d1a443c865110e03427fecffd1fd53ffe34786309ffb05ac7d24ff78bca18c27f9c52322624b6c90947818f0241ea7f8c03d06520742033c06706b607da7ddc6c32212172c89c4fb98b9a3e927dbc6e503d53ed635081e89f6710548b94faf8db607a27d6c66b26f93eae01f86d3256a0ca47d3c90b0596074211bc23721753e4619490e89f1f175c89c4f85a37a1c7a7afc04527b1) (q (ReplayFast.packedGroup 6 0x3f41a384d1097e14e6892855f22290d1e06682cf0e1208dc77080591cf217f4792834720b200c40498109224a1efc8f28feb00f645c48d890e9070a0dfc0ba829b1f4a0c0c99991c8868f03341678709046e3b8473c822d009608347a3807b21d205bc7f540fd819a0b3c38482371dc23dcc02c887f24220d1c82c822d01f90dbe268855f22490d1e11b8ee11ee60164018888123760d1c87485d12272466c7d285cf20690d1e11b8ee110fe484406682cf0e1208d407ec20d00fe445425f9360819b03347b090ba819b44dc066836f22660d1c29c905901fa1b1c375871f0f4a449411b8ee100b2017c7a140fd92b23fac1a380fd1e4a44dc1b791330dd6033411b8ee112ae4a7c2fe8f7300ea3cfc02e805f207a41ea79fc2371dc2033407e8f25068e255c94f85fd1ee6254489b836f226614e482c86c70c063cfc8924f61846e3b8489b80cd06de44cc07e8f25068e14e482c86c70c06473a2fec02d00b24d9229cc347046e3b8407e8f25005a0dbc8998fbb1102465429c847b88f6442229fc17521d114e689b836f22663d843d291251f7244bc34689591fd639e42788e1d0a7e14e42fe86309ec33ee48978fbb253e255c7b04fb99f723eea829c4610609413611792e89f7725647f5834701fa3c9489b836f22661bac06682371dc23eec02b805d00b2017c83d8f73207b44542b091250f4a03ec884904d207a44ba826c60109be461281ec2371dc205dc0bd8fa521d20de48d64fbb868e08dc77080fd1e4a00b40668093021647724acc2371dc2256482c816f03ca43a485d845b04820f3a7dccfbb1f7244227ddc881232a0d1c11b8ee101fa3c94016836f08f644ca7dcc36f226642ec3738053104a207c87491391f6b09041a181ea9ec30d1c89b836f22661bac066871f269e3eea79fd211068e44dc1b791330dd61584898911492b30dbc8999137019a0d1c36382371dc203f4792805b0c06477234cd1cb2175180e01686eb02161e944ac8092868f0d1c3018fea868f03f4792836f226608dc77084d1224a12fc88a84d3225e0d1c89b88730e1e158483d8f7300ba0aec053936720a5180e1b79133046e3b84269912f099644240b48fb88b8b17ec3294347846e3b84082903c81fb0dbc89982371dc203f426884bf09a6132c8929115225e442430186a10b9a21cc82640fd86de44cc1a390590d8e03f489b86eb019a08dc77086990b8a220443f929f237623fc4ab893503a21c7c13c83210f3e0ed485d90e908ba0c0c79f83ce8d3308dc770805700ba016483d8f7324aa0b3485d45c581fa033411b8ee1012642ec1b79133068e416436380fd0b8a445489b86eb019a08dc7708f61224a1e94084871f1ee6254c4a88079237623fc49a81d104f20c848148fa502d205d47f590e924aa4dec34c4f6186de44cc1a390590d8e03f42e29115019a08dc77091e51fd63ed430191091f4e3e940bb8f61225d3e9e02481970eee0c847d392b4a3cb08dc770816902e205bc7d2912f21d2065c347845b03713ed635082371dc221cc897817702f63e9498490e8868f03f42e29115019a08dc770804b068e3e949348f7300b247940bb809302d205d489781091fd643a489290bb048221cc14b8fb4a3cb49a47b991e5217549a602585c5222a11b40e18079015200a41a38fa5046e3b8473c90bb052e494c9348673204204847d7526d8d863e3a1a3d0bb1cf20a5c0cb933320520d1c19d83f5089a06ba8f2c2371dc20164025836f226644dc43f88ff24da41ec829c2bb0b7903f62e2911506de44cc89b82371dc239e4000802b000600c4019802f20b244247d286e70c0644948f2927b1ee642ec14b9053045a41ec15d80fd252616f2940c17b21d149ee2b3926aa3cb08dc770810923ca3dca938c28f07e9180e26e8602a07f065c08c8341027d171611b8ee100be44dc1b791330dd603342e2802b009a012c024910920b23e9436292d9226e0dbc89982371dc2017c375903f06de44cc85d879f0d8a033411b8ee1118e22ec7f8893521d209e422e830706063cfe11a8699856616f483d45c5846e3b8402f913706de44cc37580cd0b8a3dcc4cb869920f6243c48991bb12ae3cfc85d926d20b21b1c49a81d10e3e09e41da879f21d2116c11a8306a4db0dbc8998e79052e08b40f48f470dca43a492cc82122713cfe247857306de44cc11b8ee1006200cc017905922123e94373860309e2175c79f912ea3cb065c93482972175171605482371dc239e48f2910924b244942a185c5254644bc0bb8fa4a4b308dc770805f226e0dbc89980cd23d61afc363905921760a5c0f48241089243a22e2c5c50b72157432951eb8dd64afa8f2c36f22661b1411b8ee100be44dc37580cd25821c7c3d291dda176473e8e59124a37f416436992b486df0dbc85d51bd8da6484c906852304f2494a8dad2591169464e36c84f30c05457e20881a2a2a700c49204603809a180a780c2371dc2133c2628f01225d1a5e1198696a043159c329501f832e49a27fec04901bd322612486db0f9b0d040f545d18656464a23cc6d70e510dbe0669137046e3b84644836f1e4a11e4127823921d241ec37a85d10f9a3dcc053810524d91f3611b8ee10f9a44542b09125098a133c884912f0b9a47c47fe47cd846e3b8425e84b30f99174689b8479047241ec37a824f21d2091482c82371dc2) (ReplayFast.packedGroup 6 0x44cc06686fd046e3b8425c8f4312b1009e06780cd046e3b8401384ab0ad6445425f84b92266449437e86db058f1ee43964027819a033c01381e58ad64452013c2c7019a033c107907b046e3b8473c81e522661b6c17f8fa5005e14fc01382dd1fd6174c19a8343067a44e434d81e90eee4ae4884846b24860fd41ba815c8eef08dc77086fb00ba03f448188ff242247b424b83570bca059a34dc2371dc200bc0298ee32211174e0f291330db607ac029804b1e4a442406686fd01fa08dc770872b0f7241cc89242dd846e3b8417f9014804f14fc11b8ee105fe3e940f291330db6033437e80cf058e070c73c801103d60cd41a1833d1f5e009c00f81210fc61af43a083f505ba040a29fc2371dc20bfc29f8fa485ff079489980cd058e033c107907b009e322417f853982321bec11b8ee100ba03f40af91ad0bca0d5c969436f819a033c107878083cb08dc77081e521d205d47d2836d24b1079606680cf041e41ec37d82371dc2017407e931703ca3fac1b791ed03ea0d5c159898486df0334067820f243a41ea163c2371dc2033c03c8075222a3fac1639133097e0bfc0f2931685ff0334067820f20f63fac07e93cd21d10b1e06780751fd6003436d81e503d503f606780cd046e3b84109820f20f6085c07e9058841f01dc10740fd8426033411b8ee1043e44cc85d86db27f1033e11b8ee101fa41ec17f80cf042e174c0279058819f033c29c82371dc23dcc02c82c7221200cc79a809310fe23fc07e907b06de07dc85d83570d3644cc362877708b60f223bbc0cf0a7208dc7708f7300b20b1c88480331e6a024c44091bb05fe0c841a08efe8d3703f483d82371dc23dcc02c8539058e44240198f35012621fc47f836f03ee0d5c85d80cf110246ec17f8f47049e41641e586d3064207421b7c539046e3b847b98059058e44240198f35012622048ca86952569033e874869b0a7208dc7708f7300b20b1c88480331e6a024c43f92111102222417f80fd20f6063c0cb8f25014e033c2939125019a157c1b7469b8a7208dc7708f7300b20b1c88480331e6a024c440919505fe1a6c02791be8d3714e411b8ee11ee60164163910900663cd40498881232a0bfc34d8f3f20b24ad41a486cf22711a6e29c82371dc23dcc02c82c7221200cc79a809310fe23fc440919505fe03f483d87771fd61a6c95a4f359ee608dc7708109224a1a4c7c7912f046e3b847b990bb020a3c9417f8197046e3b840bd8f3503713e3e7b982371dc2041479282ff032e04248928f378d1e06c229cc2c72212033411b8ee1098a12cc29c42c785fe01442e982c70b9a44ba15bc6c700621bbc02c888110fe46ec47f893503a216f40fb830b08020ad415b8f0191da234414145d385fe03f483d82371dc2085c10d821f20b243a46449132858f0b1c79282ff1ee608dc77085d32266464c89281091e023e3a2e9c2c71e4a0bfc02880fd20f608dc7708f7300b21c442698fb91f1e042485d9125032e150c95180e5003e09e414b9059006224d479b825b027e0f042e94f8f9f1e0b1c79282ff00a208dc7708f7300b2024c0b8817b00623fac874903f20b13ee693682fe9f1f3ee47c791329f7321fc90882c71e4a0bfc02880fd20f639e436c9193224a3c048d99115205614f49354f8f85fe207c7c742c785fe0b1c89985d722723ee440f912e9f73173417f45d3846e3b840bd90e908b6207c1e4834522710b1e7b982371dc2041401682ff00a203f483d85cd225e174c88a86fb097a490410b82c720b1174e36c82ff00a240ac28b82ff0db201442e9902b019a02d47b0c55f0aa50bfe11b8ee11f4a0bfc29f4963805e132495a433f809607a217fcfa5046e3b84824833f226642ec11b8ee1005e03f483d8f7300b2033417f810502123c94892845b0d1e1efc23d910909961b147b084e5222a46cc4878915237623244b185bd05660c0a7b0c0cd0b52157c29191151df34cdc909447b89e23be217fc2371dc205a47b9833f226608dc770802f00b203f483d821f05fe024c37792f5222a033444091951fd601f4300932f09be11ea19fc33f21750d1e3dc9284867f08dc7708177225e40e488a80fd20f63d8482c8217019a1bf40178f7300b2093c3dd833f068e410c049810922493d0e3dc9124868f03343dd8f43019a1eec4409195068d0dbe8d99114868f08dc770802f068e1afc36c836e9ec3033436d824927f242ea7a3c04f19113d0e25587309e7f1b4c446432d8dce014c1964ef780f60de4939436fa56a442217fc2371dc212fc17f911486db013c372834903d503f607e90ba85ff033411b836f1dc10a560498289a702220207ec0cd0e1208dc7708e79059e03f4109820d0416005c00682ff0f7644cc113822521d241641b9836d052a0fd4144845d8e8209da17fc0cd059e1c24109820b046e3b8479f843705fe44cc36d905904423bda17fc0cd059e1c24109820d001a082c11b8ee11cf2089c11290e920b20db422e829520460bfa79fc0cd059e1c24109820d001a082c11b8ee11cf23cfc8998227044a43a482c837306da409279fc213068f488406640fd819a0b3c3848f7301fa44cc93a82390f7601fc88a8959068e22048dd9221019a1eec11b8ee10d7e1b6c36b9059227200c490681d1065609e4874845d05fd256611b8ee1095612cc81b872c81fb03347b982371dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d471a532da65a37f41a19333197d4cb6239932c8123192c32884730aaa37a4720852b0d961ee401583e707e60ab470b93691baa01540488dd51c2e14ac36583f307da0fc471a8221039e319c45d825f04aa24243819213096613142648e391c7638f443991e923520e448d840918a562ffc365847d12160b2c0e78091042e336c714914f1c1605240b88ce50c5638f29b4ce1703122ed401580431bfa04bc9b3c1d313da22ea9b2d3411cd94d7e9a08e68a6af05d4728535182ee39b29a4c047268f010c2ed534183123cda99ec64b0c9e176a99bc12710c94cce0c4812f17694cb6325864f0bc11f563ea8866a64313cc2b6505b86f24a3a527c679115127b6484847c8f7327b43dc4a43831a040a3dcc7b907ce0fcc156865103160fb4325818d1c8237a47218e17149e09ec2aa846b005207141708e2914860aec7b0c1031bdd1ee61f383f3055a19440c5864b031a39046f489ed1c2e09ec52785530aaa11ac01481c50d5238a43dc82131ec2073c71c88b50df601ac47f81f513fe158c6f780f513411ee60e28e290d621aa451382191c7e1ee482d4a4f9c2e09ec0c5818d264214a42958e3b1c6e11ac01481c50d5238a424684f509e6375412c8217144d27b66f48e4107ce0fcc156865103160624325818d0386471c01485551c6e14ac52789ed018a26ea995c18b031a07a40e186a700514c8e2138440a643062c0c68a4d149e00a27b0c6510c964c2c7b0848ca617138c2708258a61312cc9204a43831606345218a4100514bd60a481a6865b1c3c03f832ca5df0d0c0f352ed81960652974c6df0dba1762972c44111d623e296cc73f0ca54b5e32d8efea5a716b431585daa5a3080c12c52cd811a044a965c65b25594b1632d92ad23221a0a960c687021e226e44d8946a57f03640d146118c9a1842454c1ab050f22a43414281850e0f5414052bb81d615d2482c9050ae94ace2cd9312a55b101c0628194a54743dc76a84b322193ae625684c51d714a4e1008392a5031a8435587750fa549b61fd9108a4d31b940f642e78f3a0b8e17383eb05c549660fd8392a4571b6c0f651338fd610243a98837131e264447288d522654876172823505d11ef684587bd20014806386820aa3cb196448f51dd84c6261a091c5b50245473e03b8208a3970e7c81251c98a3e02ca8dfc0b504f9460637081e89e7f049479f51718cba20ea8a9c2631e01453e1bc807b235944e63f0811a916322c446e51378a6618fc33f5133839a09fc897c3dd066144960fd82e0a22b1d14884c2630505064e32e8192a20f0f5c19944a7894e15ca874cc1d0fd60cca85dc20524c141ee43888dea0e71ce436e876ca0b307541a5504986260d3a81fc899107140f63a8843f2073455c41d50378f7e14b281ac719105540961859023880a3be441c501591d622b27f5c20b1e761e5c2b94fbb8e12082a7dcc5b102453ebe10b9064930721ec4c14fa5931620e27c8c2a70dc207aa7c7c7190f613e160ea834c9ee716b43074f4389461af279fc7e5069d3cf603b80289e6b1d4441a4f258b06436277fc12f03093be68c083329dc7262c48f4ee187de0aa2644c63f0a6525663ac8be08b7716ec3294889829a0d9a3dfc8f313251ef637281e68f03264448d85328eef1b7c34cc2a70b7b09c43b6453f8bba176429cc05125a9124e36e87f90d661db222ec1fb05bd112636d81e687bf032407a81ab24020bfe44b88ae851b10d49c382e884b713bc9d342378db20a320f2c6d70d31033e36b86d9220d033603a914e804f033c06682371dc239e42b48027006600bc884926b1f49009e06680cf0ad6445411b8ee10ac6449425c8027217503f637d81f4804f0794013824f21d2033c074907b01fa033411b8ee10ac615ac89291150df6490408584491e49079606780cd04b6079208dc11b063d096e11b8ee1226612fc12d82ff20b10dbe22e83f4860301dc24942ffa176009c06782371dc2090411690e920f605bc0ba8feb1f4a01d429c425b804e033c11b81cb05fe01dc12d830104b10b763638031110221fc8dd88ff126a07442de840104c60b72180c0cd019e0b4c03a8feb046e3b840b481711f4a44bc22d85cf0f7a1a4418181b910c6106c0cd884485ff08dc770913305fe445425f86ed006203f406780cd0ac64904892810b1e4a42ec05482d302050bfe067856b01990b76377805d0b7a0b740fb4027819e03342b5802685bb0c2c21482c311b60f7a013c2371dc2009c82c8031019a033c07e911505fe0b741b788b5241a074413c8321060244940858f25217640a41698fa51e7a3e42180d11505fe08dc770802720b200c407e836f116a483413c80cd019e14fc180436f86de445216ec2dd22291a6e37d915285ff0bfc06680cf046e3b8401390590da61b1c884913309ee44bc85d82d30f760c1422d928085bb009c82c80cd019e083c83d86fb05ba08dc770803100ba03f491546998dfa1edc39542ff819a0bfc89987b705fe44cc34c9125019a1bf4067820f20f61bec16e82371dc2009c82c803101fa1cb464d86bf0db2442492085d38b063be229fc0cd0f7e42ea17fc02720b21b1c11b8ee1006203f406780cd05fe0dbc45a920d04f20c0685d82d306010dbe16e836e85ff009c82c86c7019a033c107907b0df60b7407e879f1f090b7606780cd046e3b842b59115097e) (q (ReplayFast.packedGroup 6 0x20fc2ec40d19bd206340c58087011600a42358e37007211b471c86b50d72024400386d507e60f9c3e187b91c7a12bc06882a71c2e1dc436985232426240c47f921101de3754441817b1c9238d43958213047a458471440ef831606240c6850113ce292c06289b081a338f406885011baa1cac124817b1c6903463968249049638d40bd8dd48117021c0488007011638f43dc808b1c7a0f9c1f981c3054e1adc00386d51bd2194432580d10aa21f043b840d18386385c1f3818907e217346fe85cb1c8e0d4c19789db148a03144d2408b9bd2070c70b803707ce0fcc15386b7038a021c04880070daa022c109931d09561c9c3b8852301a238ec907930b09f638e46ea805f01de042c43f809281a312ac0e18e1709e6139c71b8e390da603bc48192128117021c0688dd50116257471c408b810e024400386d5011612ac25a872d0f8638ea045c0d11baa37a40e18e17006e021c04880ef1206022c71b9057257238ec72385012531022e048808a81df0714714806b0df6070c70b818b11fe484422992c7092e382c72485e502ce0df41ab8e35042a47b2068cde90386385c0e28e2907ce0fcc1538189042e289c4e780c5133d02460c5818d12c9021e00386d51bd20fcc1f380871c6e02441098aa91baa034471e84c91ec21f0c0f380ef0d561dc4153804f111503be3e180ee83cf1f0c36a81e70b2e1cb20f3c3f307da1bf438187011c8638a41708e3900ba079c5218def014e0aec9804f618122084c0038f611a971b5498c40d1955237540488213010e38dc6f480070ca2352c71d810b098a03442758e3900be164437e856c8b231b542c8879f0e55034600380911a96084c36a80d11ec3194437e87010ad9352e1098c998f86410a554c0910426021c0038aa91c7a140c64c87c30e61326600380870122084c5548e3d0a0638dc0228e170da6010c1f383f3054e1b546f48e3b241e149c9b481cd207638e425686d50c96193c6a585e10fea4a6435587749553010c325864f0c2e176a194c05f0992220443f919524224be49638e470fb63922048c0911c7a021c71b8de9065237545548e3b1116042c264802b009e385c82b890b110a024c0bd817100ba38d4632ce0b229e38a2554c0871c6e024471e83291baa132401580071bd20fcc1f387c31552013c1538e170da63194440919525f2484c7238523107e1dca632ce3d0316193c2fe8def02f605c42b08e351c16057c8d6837d0c192aa60488e3d06523754445c1771bf90ca6048808703c7192c32793468123021c71b802b1bd20fcc1f681e30dd21bf4381870105c238e41948dd5008a010c9a085031c76483c29384ad01223262194c1e72611078e0438e370056001c6f483f307ce078c021804f1baa0a9c70b83291c86222c45cc7b91c75222e08584c52296415c71c890b23e22214705805b01251f5625584eb09fa38e48a58e3a86531b54328864b0f661ce43ea877109fa15420f1c0871c6e00ac0038de903c61f5425584eb09fa140c71c8e3b1baa017c08585270126413c44041e39bfa021c71b80071bd2390c19480451baa1ee471d84c52296078c71c47b98daa1f0c27e87288653021c00386d500aa140c39487c1000d024670b8dfd07e60f9c1f683f1031a08fc12982e11c6a0d2c08183291bde041c5a84087800e1b54029804700a2385c6ea8dfd010e024427b87b9263d1f5636a87b30e511ee66fe8dd50dd21c0c3808e291c7201740b48e0b039e1794947835723da0d1e46389130931079e0c681051ec1073e0c5815e81a31f0439640878426088410b8e351c523fd43818e0b010e05b471e408789ee1cba003c7b9010e38dc02980471c2e375404880070426089410b8e3f1c521b6427b87030e5d001e1f383f3055a1ee47208de9010e38dc04880531c2e09ec0288dfd008e375401581cf117222ec445929f03ce38fc1a38e3b0a52042c26880d1000e024a1a3ce3f1c2e073c45d929f04f606ec6ea818909e20d1c2248e3908ca017c25f80931766049c05b8870889321cc05e43479c7e37541f68347097e38e42af870b10990d1e70b827b1baa062c632816925a2057470541e780a6385c7208de9039e22d447f80511bfa011c6ea8013002a0d1c0f181e71c721c0c71491ed02d20d5c9478e0a868f37a47208e1704f637f41f383f3055a194432583f10aa638ec29485cb1c8e0d4c1978cbe83cf1b6470b8e41039e22d436681bb1bfa078c71c834708ca3904328864b0c9e44f472186bd0e6a1bcc3ea41e3a3e202f60b48e0a812301446fe8047017a3752043cde91c821ee41f383f3055a194432584730d9614ac2aa809104f6385c022804f1baa37f404380bd82ee38f2043c04f008a3754239802b0c96193c04380bd2426240c47f81e303ce1b942f041e3809e37f40228dd50316084c0b481751c1638d4947815f045e0d5c3008e2923da38e205ec3f307da0fc426584b3098a38fc71c8e3b0892157c8f491f10ac2092411991a91c8639241cb8def1c6a38a415d835d1a05021e0228dd503b6078c04384cb096638fc81d8e38810f076c0278dfd008a3754231802b0312484c481932d155232645e78087017a4cda996c04f1bfa01146ea818b031205a40ba8e0b1c6a4a3c0af83bf0c5a06ca048c64b0ca211cc2aa8de91c8214ac3dc83e707e60ab40488045009e37546fe932d2667) (ReplayFast.packedGroup 6 0x39c2167c073008e376427186a90919033e07585770ca202d406782cf006e01fc2b742cf81d615dc3288571059e3944067802d016a1eec34a8213045a08e42fe8e231ce222048ca91bb20ae17448cd8e5d1cee319e2eb8e048d2b47bc03d816f1c250b3e06780eb0aee19442b8823501d615dc32882cf204e15ba067c02d00b2041c05385770ca2192c05a85531c6206f434a8e13019e086c98482171ca239047118f470db638146338117277a11942318e63263e3972067ce3100b2041c05380b5247639d43dd85fd246a033a3ddc5770ca2192c2a984b909a213147318e711cba1b64815800d000e1a763dd8efc819f029c08380591c6248ec73a86951c2606f401685770ca2192c05a855307da0fc42fe888110fe46548dd92112366398c7208707266e07dc94b869d1ce221a43dd811726323814728838d019e388c12282371916149c72e40cf8aee194432580b50aa6415c2e88e5d019e0144815533786c6211c013531f8c96193c1208e1d00a61b9c26f8fb503d60d042ee53198e0e1eec12782370e56397435f93a08d2b38c4016805926324cb42fe888110fe465490891b31cc61a5447f81f706ae4c7a34ac6950dde1be47388e79200e13849d08e5ca65b12e426884cf1cc639c48f88e6ca63f21fc908818b2366398c03e815ca4770aec37a923aa63338c407585770ca2084c98482171c82388c36d93f90ae1319e10982bb27f239d25d3cc67018a2e9a984ce31043e39c2980c18d00da040a968d39124254b3e10f9296a58f1944813856ca573086404452b78ca2028c276856ca46f1984205883aa453451c2204e598996134c72c502780fe409a907c189035d4696714821f1c7d453e039856ea09f12e48a5504d9c2640ee0b78e50a05f062434981b49ec305b46e64dfb831206c25dfc6d50e59126637d84988d7305b46fd40c1806e015c1f983e703120fb43278de90d7237bc08281071baa38ec037807100e64d047058e2905be38e471e860f037a1bec2f481b101822e7406280c71802312c15685412371030623280a701ea12645df890f028603044344e0f9c52382c1f683f11c6a0e341ad8c2f01ea341235cc06d00ea375470586b902e238f26f3ce0f1bce12c42638e5e9c1f395472d84bb1cb1379e6f38e6081171b7c02384f50115379e2578e6a9bb3062c0c6846b008e00a2597cb7515e2032c5974b1595d62c7c0658b1498cb070c0228028979f0fcc1f6818d020615ac17049658daa1ecc4b24aaf812622048ca92b724252aa632883710ad9292e381872a946b06240d94a31a34a1dba4f3c94903e9276e018802d1bcd26ee02f92291105259637e87288f8f1f1c26584d11cad1f1e6ed84c31bb10e2e700816702d2383a032c065269902f63da876e810f0df40ae40558e7248da01bc0871c7e00dc02a88251c69015601b80871c7e062c02a815d06fa20647244055806e382c02a838b0c2e02f4224c18b0312192c32793a3027d0e2e70580871c7e00dc0b68dfd0bae207c72342479c6e38ec077c6df0115015601b8e0b00aa010c05ec16d1bf9015670581711ba900de0438e3f1bd238f401b805501de38e437680bd1baa011c0228e371c2e12c41118219268238d47148e3b25164bcc82d8e491206382c90880690bda125a05ec225044e087c70b8e351c52013c6fe905b017903be02a8037010e38fc1238dd5044a03bc70b804f1bf9091e02a8213259e38f2077c225044e087c70b8e351c52413405e4055810e38fc01b80551c7a001c1f983e701de091c6ea84cb09a212fc71b8e3b1c72014c0288541054e37f422486ab0f8e1dc2123c0471c6e130c9a08e3a82cf062c300815e81df021c71f803703ce00ac71e8de90ca2062432580ef008e011402193411c6e385c6fe8e3b0aa24bcc293890b059607440978ba7012e2f3a077c0871c7e00dc0f3802b1c7a37a46ea80ef02ce1ae404941e78d8a1b1c71b80531c2d059e44091bb232a00ac95a8e3700a6091c70b40ef8316017c02e805b1c7238a4705860102ce0e2c1bc8e49103638d202ac037005638f40438e3f1bd2001c35f86df0dc21b7471b8e171c8e079c0778dd500aa132c95a890b110a0b2c2e88e350d72024c02e805b18c91ae60c4810b1e6e38ea077c64b0c9e03ba0f3ce170c96193c1128dd501df010c2f04037806e38f2068c213044e089471a87cd1c2d00de9a08036811715042464037810e38fc6f4800707e6062c1f3818d1c76022c01481c3038a1aa435b82a71c2e38a401b86c70dde086406880ef03ce1c7c4a991bb048f07442e685cb1bfa0cbc72341e789a212dc6ea8e390b96243472388131c9103be00380871c7e06340c5808b00521aa435b83e707e6070c15381c51c521bbc70b821901a21c5c71d8e3f0386385c0e28e29043237a40778dd504b2042c4cf40ef9c7e070c70b81c51c5208640c484f91462095c348902e81a338ec6f486510c9638dc2a884c301f61e7c3b8408b9c76021c71f8de9000e19441f983e70c9611ac23686a70d6a38dc2a88e390986149c557850901161e7c3b8876d054e20fc72380d1048e208471a40d18e3228d2045d2f3232a254c37684c3271e4d3a043cde9000e19440c5864b031a021c045802908d611b471b8e3901a238ec2a88527095a2abc0778e3d0a06375408589ba81df11ac35a86d50c96193c30b87c10eda))) (q (ReplayFast.packedGroup 6 0x221490992df0a4639b4072895d0d1e16a417d81b4910b02fc73485431cba242c16588851ca23904483c45b205d060e07d8e71017e39a40c18e630abe39d4375846d0a863974362818b0312063406f89e70052158413c8e31038637dc7118063057600fc10c890692c72524906418381f639c405f8e690a8639743628189031a258c5148a3d0a462aac06f8279052e388c01f86d112160b2c9068213044a060c6f04aab817e39a40c480410092378470281771e6e39b251ec6ed017e39a42a18e5d0d8a06240c680e101ca00ac020804b04f23784711805f044a483430188b48a8701342a14a29817e39a425f84b11bc2397402085438a8649224b1c0fb1ce202fc734895d0a86397425880bf1cd225742a18e5d0a4603ec7388963258637824b1c6c50dda00cc34e921292bb0fcc1f38189031a0384072804b05511a7602f89030c07484481840fb8d3a180c6f080fb0305180e05f8e690d3a464c72e803312ba180c718805d12c628a473184b30df646cc5f49241122a23240fa82b301ea49546fb4a299c62258c05f8e6907e6062c1f383ed07e2063423685610abe1c046fb8e7505d20aec51480290096012494c8e231c0a39dc1a9832f18dd258e10b8e411c46012c14b932a8c07257405f8e690d3a464c1f983ed0c96193c381820d0c0611b48d489e70f9e01246ec872c8c07180c720495d8d3a390410980bf1cd2464c72e8033031208e4122824f1c62388c728805d110a22d445d88ff121248fc73c88b705ee05d47028049249216640da48b7817e39a48c98e5d0da600cc0c4818d01be039402485231c0a1b444b184b31cda47a473148858da606240c6920d1fe209e47fe8e048d3b02fc7348deb000e1a7473185610abe37dc73a80a7116e37840828059110a084c11c923b1c61221605f8e692036001a34ec0bf1cd2001c3e78deb031a123c3018e3100d61bec34e91b3122a2324442905103ea0acc0818df70bfa257234ec69d12bb378445bc0fb01451a7600380bf1cd212f42598e6d1cba173416982b68c07194407492750ae90b76347937485a71f3c1279042856f4d5c70241838082027207dc3f307ce06240c6824b04a200dc154804101bd02fe328857705a615bc30180bf1bd6013407d84e3279d03ee05f8deb0c06013423582d31bee0b747118dcb03063784018810900b239044ae88b713ce38c407d8093205a0adc73a869d1ce1279e0c5818d038a01fc014495d85a619442bb856e916f084c16982dd1c4615dc32882171c8238c403f87ba8c0715dc32586510a9e39741698df705ba388c05f8deb07e60f9c301924904f20aa400680411bc2042426280590d8e084c10b8e310f7747bc2b846c78da600fc45b920c85a70b7471180bf1bd615dc328864b031a390430182790f7601e436381031cba153c15982d3059a00fc36992491cea38c402086f51bc2085c02e890793ce48323ddce4105ba388c2bb87bb00da378403b8e31042e398c2bb8e410f7601b46f084b900ea384c0c493cd254e39423ddc651031a040c169856c8d8f02fc6f5804d08d615dc720860305ba388c0c5818d00f2040c014809105a60b3417782eb1cea38c411b8e7104321e9451e46958552180e32881890c96063407280df009a153a16ec0bf1bd6012c0c4818d1c820a5c06f41e382e238142e68e6c81f7378426284cf265a39747368e13019f17340b48e04817f15dc05a80cf1bee078c07d80bf1c6201dc003822d059d03ee0f180fb1bc215dc328864b016a154c25584c51c3a397205fc0fb1bc202fc10d8e511c82054e22d920e817f078c07d8de10216033c6fb85770ca2192c05a85530316063416e8e71017e001c8e382451bda397205fc02d00ba024c43f921111fe22040de86510c9602d42a9818900f201d47318e13209a119437d91ed092e09240ab815317d62e4c05f886885bb03ec6f0810b005a0174049887f242223fc440919503c6033c6fb818b031a1bbc97981f71cba471c03c80751cc64f5c70941e381f63784016810b019e372c0c18e2303c639c426882250d8e1a54718805d0c060b740494695819e37dc05a818d00ee3c9c00342cf859a01dc8f792c683c7033c6fb80b503c638c40748077006d078e71181e31cba1a541f980b507ce0abc07d8de1042e0b3a34ac6d908d603ec6f085770ca2192c05a855307e2193c25584b9099e1eec2468e631cda44f400680130e0247a42e592ae859f03ec6f0805d005a042c2bb86510c9602d42a98189012621fc9088b2f09c246cc73141e381f63784016810b019e37dc26290571c82242c07488851c62017410b809281f7033c6fb85770ca2192c05a855307e60f9c0c4806d2602001c16982cd1cea38c42b6846d059e3974293858f055e388c07d8e7104a21a5410a8e512512257416781e28d2b2e9c58a40fb8dea1e94261821901f5163e0c5818d18c9033e0678de101d615dc328864b016a154c1f9818b07ce06342b7857108da01cc00382cf1cba149c2c78695155600a402282ae8b1f15dc328864b016a154c0678de101d615bc1678e5d0a4e01cc0038107031212ac2778e7125e6241c477858f0cfa4dd2555c5770ca2192c05a8553019e3784075856f059e39742938073000e11b42b8810703160624327818d0d2a00a40218aab1ce2155c6ecc6d70bc12aae2618b2e8d2b1aa455585570986) (q (ReplayFast.packedGroup 6 0x15c03680710892020405f86e1010e07a415280cf1c0605b473540cf837a1bbc6f78de91c7a38e474f8dfc817f02fc0b68e1f043239aa05fce03043237e2043c2992301020635c8e2c800f020405f8e69000e37842748e630a0239c437684ff1cda12ac0c580cf1206484422988191c2639e4412806f010e3942067c081019e39740958e230da600fc074c4ab2569001e0c480071cda06c405f868f1cd1001e0a780810106001c06786170a16398c02f8e5d0256388c01f84ab051203a434d89bb01261b1c7188e79110209e403d9019232a08e445b803681d302040418007019e185c28580fb1bee01d407481e281f702040418007019e185c2858289020a03ec6f542898256388c10b82211c623fd472840fb819e39740958e230da600fc04084ab1f4e03ea074c0071cc6017c0958e23010212ac0748e31042e1bec51441e38256020405f8e6907e60f9c0c482a9006e165c0724007819e39740958e230da600fc04084ab017e39a40c484e509ce39b4738822503c638140b8817b1c2639440d7807d1f4e116c003423789560a220f1c0bf1cd208dc040412b810202fc734812b008a013c6f08e0503c6398c11bc4e526a1078e09580451bc2033c72e8081017e39a402f81e31cda13f473886ed046e180c43f4237810202fc73481e31cda13f47388237025601146f0805f009e381401584ab01264c2411381691ca2416c7094237825601146f0800d0096001c6f580cf1cba04142b18df683c704ac0228de1009e03ea095c081017e39a40958e710a0213f46f08e6d03c63d1c44241e3810204ac73880bf1cd213f4736850101f637820c1c0e1018104ae0678081017e39a4325864f0256378427f85d9010202fc734812b1bc213fc7368f6f1ca2060c0bc8e048307062c0c48349027d04ae0e18081017e39a40c5818d0256398c23684e5005239b403e814f82e2384a095c08101061c44067848f147a142a07dc1771c09033e05f8e69010213cc73884f11cda033c40f8e76819f319c05f8e69010213d46f084f126a1020607d81831cba04ac0408df700f201b403a80ce810304ac0c18e5d01f602fc73480811c2601bc03e8de11cc612fc25e8e711cda173415b82d31c810206040812b01f602fc734814f00e64d047318e6d097605cc73882531ca1053e6f081831cba05a40f140818b1e060c72e80bf1cd2020408285431bd502060a7814101f603ac04180810306397405f8e691c820b7498487010f9e08da16ec14f028203ec0758083010238c405f8e6907e60fb416e8b170abe0ba216ec0bf1cd20aec4d1414f8256060c72e80fb00fe01c403d80cf9cc6378470984bd019e39b2095c0fb025601fc731846500f6384c03b8df7120e378416e81831cba015c05f8e690a8637ac01681050bfa029c58489af163a22041008869029e2d72095c9071bc203ec4d88df700ea384c0b8812a936338c44838de105ba060c72e80fb017e39a44d88e1300fa398c37d85431bd600b40829240936303ac718890701f6050404089071bc20b740c18e5d01f6015c05f8e690a8637ac30389a38abe39d2483c2dd01f6015c05f8e690c9e01b4038807300de4d046fb8e311cc6384c736860f0df617a42298c4316ee245407a920285bb084c16e858f8146378216ec58f05ba39c22c7c2130306397407d800d017e39a40c4864b0c9e08941138e231ca2390437381eb1f6a116c1a081b50d1e177216ec213017e39a480d8e40830739040c180fb00ae02fc734864f05ba3784036807100e601bc9a08df71c62398c7098e6d0c1e1bec2f4845316ee310c48a80f511924fba16ec2dd1cda163c442c17b1ca1163e05f89071cd10b7605f8e6903120b720c1c0fb017e39a40c18de1099612cc2648e711cc639b403e8e131c820b4c81d418381f601cc73184af025728f473640fb817e39a407d8e71110a397409584c726c904ae0c18deb01f639c400388851cba163c2b18df7014e1b1401c84630c9619442aa83f307ce06244d18de1020a2cbc57889af055e013c0ef8e05169e04ac95a80592739268e2c788850c9602fc734864f26824d1a2b1c0bf1cd206342b181030ac239d41668e630dd638c4258806b1452087c10c8de1008a388a2c7c8851cba060c00380fb1ce202fc734818d0b1e15840818e63059a1bb42588e3100d628a4109821f013a37822c7c8851cba060c6f580fb1ce202fc73483f303160f9c0c68df7136212c42658e631bc211b42af80290b1e0abc4d149b1830637ac0c5818d1362041404d8de0934737dc0e28e3107e606241f68e7505d20aec4d189d7018a2902442caab1bc2221404d4aab81f639c40c6818b238e388c23588850052071471882190dde060c00380bf1cd201745558df70ac2398c25f8a28955706340c5846b110a00a40e28e31030637ac07d8e71017e39a41f983ed01d604144d884bf1cc6157c73a82e90576268a442c48b110928f605f935e945306345144885831a062c8e38e2301f639c40238de1044a0fcc0c183e7055e001c6f58189110a398c37684bf00be2cbc0828df71453040c15982cd226248cc7184885808e37841f9818307ce06340c591c7055e37ac07d8e71017e39a40c485611bee041459784d31cda060c00380bf1cd21a3c3e885a8830703ec73880bf1cd206242a18e5d0d8a060c01580410096378471184cb044a) (ReplayFast.packedGroup 6 0x4bc40b384bf09961f1c72c8e550a860034024838a85bb252449a416781ce015c00384ab25e2396c2628e6705a6132473584b31cc200340248e0302d2059c70840e781ce38fa165c1c3009600a214ac54d2491079e1698e3a81cf039c16581e7052a039c1658057010602041f983ed05c238a471d8e430a8601240258dfd04b205dc71e84e50ac20b74639454385a6001a14ac0e7059611b402b89e70096079c04183f303120fb471d856105ca409c79d825f078606ba0f3c55f1c75039e02b82cb01ce163c0268563010238dc0f385431bde016414a45438102001c0c485428ac702040038189021238dc6f785438ad6390c37587a5269e254c8ca91bb0ac6150c07245fd979e37ba2c7c05701ce163c0038189031a037c2a1918b0ac5163e924805681cf0b2c23680570106001c0c4818d005600cc018802f13ce163c2a692f101ce137c1528e1f1bf2175c40f8e268b1f386c70086e1017e0a940f6834104b90b2e02b82cb1c71158e29185470a9a38ec9038e368a8702040038279054a24d470b42cf8312063416742cb80be001c0c4818d059e02040038189031a150c07082d301be148c2a68e3b04f20a9471b92071c2e242c16589348a871bb404081890096385c2a1804d1c6e079c3768ff28a87039413c91b512690b3e0158033006238dc70b854d054a039a02bc057059e38e22a0c84707e2193c41f87e2859f38fc167802d1bd10b3e37684bf0182020492040878d8a484a02bc2cf006e01fc0438079001a0204003855f06aa015c714435589ba03ba02bce4313b600dc02b80c10686231c94f80931c7e132c71b43438dea07d416ec2bb1bdd021e01b807900fe015c0408007059e157c0438e431c6e38a46f78e3f1bd2132c303408789ba021a167c03700f201fc03e80811c5237bc71f8de91c1638ec01684d1205a17f4721887f11fe4aa415bc8471c9103468cf883a810f150470e4081800e084c04382b70102469416780bf006e01fc10982b701020b3c05f8037234a01dc06842cf9c7e089470b40d1810219440688574810302046ea40d1856e084c8d28709059e3bdc15b82131c1638fc1128e170dc202fc01b800d01a205a46fe42cf9c7e089c71a42b78426194499d87010dfa0adc64c856c856f4cec38182b704261b5405f8037001a07ac0408dd5059e0d0c7a3864f0c961772167ce29043638d205fc04b017d0ade04081e30e064cea0f1ce291c2e085c6ea4087800e0adc1f681e3010e1de442641e38f8a1b541099342810f084c1b882cf010e1b540f182131c66150c7378e7d04360a6472992ef102a39ea167c2130daa1f1452540878f8a1b541098a4b0102078c6ee82cf1b9e3d8404082cf0f8a1b5410983ed07e2021c2ab9343072e020410987c50daa4d0c6f281e325ba378a167c08104260b3c16e8557010f013c04342dd83c61f1436a82130316193c9a182dd089200340af860d0e021caa16ec08104261b549a18de505ba378a1a4c07d0c190b3e0f187c50c96193c16785dd05bb084c32890550e620dc499042cf83c64cf215bc00702a6020415b82cf05ba158a167cdd70692377a15bc08103c6084c043804f056e375c6e681791bb90ade15b8e6b02f6393a15bc2271bfe05dc72641e38102084c328864b2682054c15b86e1010e0a6402580530aa2078c1aa82cf0b1d078e3e2896d03c50d561aa8ddf1ba608746eb458f8ca24d0415b8213010e00343dd42b782a64d0404082130ca2155c167858f1bae0d2415b8dde8b1f4d04109808102a6155c16786510b1e0adc2b1458fa682084c04081530aae0b3c32882dd056f0adc275856e8aaf163c6e88dd3042a375a144c189031a0a222a1ce33042e3892229c55708a6377a1aac3550a85163e2c78221043638522c7ce2b042e38622b1ce4f044a386216ec22705b9155e2ab8e2f042e38822abc21f044a38522a1ce4f043e38aa229cdd3043237421aac227043638ba1a4c223044e374216ecddf0442388215bc7c50e062efa144c29f01bd02fe37082a503d10206040806f042606248f98289006d020605f82130102010c15b82130146084c28084ef15510a2623081ae81030b741098355010213ec99e4081842602fc04085430daa19449e1809d00da01cc14483491c510a26144864f0c1e02fc1f883ed071a0fcc1ad845305be38f471c8def0bd2383c5b044538daa19441a4c5570ae90a261098e09042a382c1448e06810302fc109834908a602042a1ce0d1bfe05b47264453801a010401b8703129d020602280811c3e05cc7034081842a02047044349801a010401b87c50a061cc216ec0bf05ba01141a484531c9e388410a8e2e88a7114c111821d1c29114e70c82191c550d260068041006e084c9d984530a8638346ff816d069239322a1c00d008200dc9d980450426088c6fc834902f2387a229ce111c0605ac7274349a6824ada16ec0bf04260ade15b8e4f1c7e0a247108215270a38ba15bc0bf04260b7415b8e29043a38d215bc071056d0b7605f821305120b741118219270a38aa16ece19043a4e1470a42d38a8e492205fc0bf02a60b4c0378e0a85a7054c10982b7a66a00da144c045010d078e3e286d50ee102fe05f8041001a483c22d8036817f02fc095938e829f01b4781412b8ca2033a07dc651006e033e036914e817f022c10980a3013212ac27f850109d2)))) (q (q (ReplayFast.packedGroup 6 0x1b3e34985a88d8f04ec0d146b988161984451898b030a3cfc819469b83f64982333c5170b3215c2325c3fb08790b4e32f82d28c0f1c2c30284a88c074ea42a845fd862a14ea2fcc6770cb61a0a2c8c3bb088d163e7b881a88ac706ac17f81108a9319ec0a481a888bb10d422e454387de0f8c0ea82a88a770b8417280a91e79112620a8ee106990d66330819486ab145c2cc8552848b14ec1ac843306aa363c21c8d0d186e2da407a84371ace10841f583e110aa212c42488511b2611242a18691016a36445b4869326fa362c2c187510192429488c802719a60c1440c82af048a447a224c4491125150e6868c3716d203d42a1810f1b1615dc28b82cf0aa5150e5b48d910a83160c087453b88660d546c784391a1a30dc5b480f5086e359c21086550cd219943338bcd1b16364c063840b032a2284224d14506d7051c0d2435988660d546c78b690e8a0d646c5836b0caa19a43338bcd1b26031c205838b832a229c4ca883a86d710e42198d0d186e2da407a8421086e359c0a381a5115a3d944578877112e22ac4c5836b06b2362c3a283551b1e0f8442a8d91021e02d40638bcd0346049442887b11b26487c32e817d103e20d21b5c43306b2362c1aa8d8f16d2160c1b4c8551b210d6621983551b1e10e46868c3716d203d428b86650b320d62167c2cf0ae10d661f686530b5610cc21b8d67186e10848e28d8d0cf6055c42581ab0ada22b4400848f231a17e21aac43310d50d0e43e81aa8653166c9be42d3818e0652167d25500f215b2165c34b0266490a15bc3dd084610f41ac82bc852b012c15281ec851314ec2a4865284930dac1eb836883cf1cd43bf41cf84b613bc9e281838cd6145c8e2416780de47320a7c6270c4a18846d5412b831606341654087a32a021a07dc241069d03be27885a881cf165c93f408b80ea040a02bc015000e01241444015802a015c6ea4081898e4e2202bc0fb000e022c255805701ce00da02bc08b095603ec02b8081000e193c039809500de183c07780c101cf49242a680e681df2bf459081491c15022e02b80070c9e04ac01b80c100e601bc30780ef1c7e38e47058e3d011617a45bb408b9bce022c71d84b7099a397a077c12b006e001c4b2807301dd039e00380e702cd04ae07d809b01f6001c169812a80af060c02b807309da073a02bc18300ae073c9a0814e839f4b0c01b4057830613e427f805701f70034020803680af073c0038189031a015c07d41cf81f612ac0b3ce171c6e00fc0b34183802a3752077c65100da15d2073c189031a015e15280de8057007491e4015802a0204003802b1c72039c0778e3b0306073c7218057006e211c0f34057800e015c0c18015005638e407392f11c6e059e04080070312063407080df0a4609e41528e170da6059a0e7c0070306015c0778e3b002a00ac71c80e700be02040c4818d0de6452c92091311bd2042448792f101be37bc8ca91bb1c6e0a948de8e16830700b41678de880af03bc015865100ae211c2b64167a426462c906405781de00ac328856d010200ac71c805f000e0054073816701de38ec02b84f71c6e00cc0f381cf1c921bdc0c19241021237bc16d9254839f392437b818b1c52251470581cf0bca125c0ae8247922a0d5c46491ec83cf39240f381091bde01dc03a8e29128a382a0f3d3031c91060e02b816709ee38dc01980ef1c76001c00a802b1c72039c02f86d5010219441f983e70c9600dc0608de90aa2007400d80930faa149c440887f1c86465447f87390dfa488c90986bd0b220a9c36782490466391c71a8e290fb648fc724416781de38ec0038015005638e40738083010238f42838167018237a4016914b13760adc7214167800e005414a40ef800e00540158e3901ce015c36a80810f8603bc71b816709fa0b4c71e80331c72017c32780370182024c4dd887f0652392447f92110dfe45843958e29040201ec307881082cf001c02b801501de38dc019802b1c72039c02f808102ce148c2a380c1155d059e0038015005638e4073805701de38dc3e186d5010206240c681671c7a060c01989bb22fa39220b3c7c3071503be27980ee81cf12ac25984b9048d00ae00a800701ce00ac71e84cf099238ec1aa8e368057039c255802b00f237bc236801513ce38a402e80570102001c4b28e4306860aec461889102ce03048238de882cf1c0497d8e37098a22e2073c02b00f237bc236801513ce38a402e80570102001c0738e3d09d6259472186071bd20b3c81681e681cf00ac03e8448805711b400a89e700ae1c0404080070316063401b8029059e4bec71b802b01ce38f40b3844982e2382a0b3ce370386385c369803702ce38d47d58fa71bf9059e71e84491115039e71483ed07e247a48f884eb1c920e5c7058363150500ae36a84ab098a38ec3e18728802b015c003800d006e013471b8015096613142648e391c7638f438087b8802b003401b80491bfa015c00380150a824cca00ac1671c72003401580570102001c0738e291c760054721902d0bf90056380800d002a00da0b3c00d006e01246fe800700ae020402f81751c6a15040b386fd0029059e7148e4302ce265c6f745418e064c6a1c5c68f0b51059e1f983ed05c2290a00ac013002a1b5439c87b30d7a15043b680db0edd039e38086d50f86139c39440578106001c02b80e70956) (q (ReplayFast.packedGroup 6 0x7bc10592010412473c381807b191a31d46838c13011a0e9c0a38e92991b323472180f522e230c272ac415223d32366468eff1e5a39541af8f5aa25f3a0c73f81071d6143ae28b85749ea701c48974e439d0639541138f5294774b9c51d81d504aa095c0d881d5082a390c7f881c907de0c542a189b50daa1f0406e80d30eda1ad43558029012a1ca27d5cfab1e9301bc0ae4e238ade49fc9bc4a3b9e9206c420a831321d528e620a8313031239dc51d8a39174e202c402898d03c2388c36e82aa9e934b9c7a4918122c2453c8998bef233f051c1d58f4d130a3efa8cdd2210e56464e37f884ca30b02bc92a82aca30331d46839171811a0e9c7565161991a456604683bd1d593d26973912f00de01b47a48c751a0e304c1d381471f7d3d268a78f4d1e920ef46464f499e9a3cb41ad8f48a29f3bfc07a91331861452e24d856ca26707c41d3905ca25f10549a993350132077c1a583ef054d3fc60ea8415008601047f8511f83c21b5c1a650eb931a2f3a86ec06d013241e600781029e7f1de479f505b8e2e1eba82bc589022141562888532a0a322941ac504d882a077c09c834aa063035c818504780820a9a821d04507e911260f08448a0770c4c1a5813d036140c620a819701a6382c1a5502f9e1e3acc0828f50a05b01c4927437780e20dda2e9c6d30ba51e4e21c879293cf19cc4f3502ba51e4f624a7c761129d406e06b82a69ffb051c1b34ff3816a2f3a554caa913293fc64da83ef06953fae1e084151f7307541898e42979f19bc5e74fb580f624127d6d2a10c1d2abe2118aae9f570c5408c834a9f4f0ffc41c4f85901a21327c1c8f5088d26360c4898d07e93dc607581a49edf394413e4f618f3247d23c9c7990f26382274fd26d07f6234c74f44a78f3600a473084a69e8f1c5c4164f3f8ff621323a1c51d0f221d0a79ec49b0a0d0d868a280f506c219040d54e319c620b4a0edc1db06953cde0ed83509e4f1fec24a4f13907e0d421f5c3eb055d3c0e1fe82d2988b346c07a8c449dff31d407a8bee9dfb126c2b945fd87d20fbc2fe4e9f91ee110a73ec1c91c1539ee2be8db09cf3262c451866106b220ec05a87451f6539de13883f486c3061c8a288d906c223b26f7cdef02210276036809c9ce331644b88c02932f105c41788d310de265c1848e711b7938867108d2e9c0303747004e759c62456a738c34b0ce6072c8df81a29cdf01b412a4e6d8cc220ea734c42d0355398e4c5883a9cc3040499c4e5d83160c548ae4e498cc2102c72481849cb720341c84e5982724afa72acf4d239e4172729c25700e2097a728c1cb0695393e07a842d165d39368e78fea9c9345e48194e4783be492a721c13d069539063ac80c91e2538fe337846e931b1054147898c9c7b0b3c8ff4e3980f6083271bc133027200a23efc1890a2e19cc3ef856c9c6b451c0d24e3387de0b82718d16b088538be3358c669c5b451c2214e2b884e0eec91485489c53105c92b4e27a28e06aa712c41507de0cec1534e23882a0d341a781e1033611bc35e4e2181ea316270fc0b51b99386e21b884c9c3305340be4e1587de0f941a64e139afe05246184a5394a6295c35e4adb95b62b7c35e4e118ea6339a707c0eb0221383620a813d0cde068c15283509c170c540144e09882a45748ba83170d79381e335847f145217621b0c2bd06c20692702c7db0929380e8a281aa9c0319cc0d14dff817e0d4a6fec7e506a537e67b2817e974f202c5d34df787ea09841414def90f223f26f6c66b0a9d37ae326856c9bc70b846f182e49bd3105c0c483131bd1146628c851b04ed1f7e8fa86530e161f7c30288109bd310e440588051bc9379e026850e9bcb45d47c183f49bc701dc9394de1a2d6111a6ecc7e5106d375e18a81331f71375609e83529ba710e48d14dd1862e0fd26e7c65d15851a9635286a1102126be4d783529b9b19bc0d14dcb80f625e26d5d22923f9364683c92b92241326611580b503960aba633c47f0a9d31963158f72866b0cd41fa4bcf827a068a5dfc7990d792e9e40286bc932f1d644cb4b9384e2405a164c59705912d762118898965f19ec0d54b218b2e47fa58ec59726f92c5620d80dd05592bc606e8fac86d703d41b54aaf874a1102555c3ff0326261c4ca83d9155321ec2214a8382ae19ec0d4496b8ea2160c4b589da9497265451ec87b0b2128a6326854e93cf105409e80dd0345276e3a8917093af198495649bb924219848bc92ac93630edc22349af87de0aba4d1c2ab055e09b4182499781920a0a4c6c197069525b60d180b5021925960ea825e929f105417781e104da0aa23c4c0c925991e1e3c387890d790f7e21683de8ba716242e949458a024f0a4a1c4b723d5180e28b8602926b017c818490b8cf64bd2483c3b3226522e62018efe916f10547c2478380921e0a448c07502bd20c601f89428e6f20c439b431183820c42135c1bf04d514562338514911f0ef44c647c785d61f1a3ddc4070f750d66205835886ab19941aa46d1807e1b4207ec06b01f9222e26492f8910b01bc92f488187fe456240dd0eb1026206c40c90dc852b1b8414a446d88da279a43fc053111d212627d93c48fab01fc8c247cf80a647823e3c4390f3207fc8bf47c58cae15fc34247c3a25e09f23ddc65f25d91ee632f844122d64bb23bfc65b08061894341919125ad) (ReplayFast.packedGroup 6 0x11aa304c273239100760d88133062638a43f2813306260d8421881b1082e062400e885707ea09842358a5715be3fcc353446b892a1fdc6f441e7838e07141704139840a42ec03a82e282670d8421881b1082e04cc5708ae51b0e316c0a381e708d60eac7df81610f3a1254401813888d7361c62d81471956453c1d38ead1f7e3d7c7d541e782660d840d8879d06c210c420b8d8718b6051c5728ae103120eac7df928f02c247d43ed8809179e1fdc2fe8de482670d843ce813306c210c40d88417031245d43378bcf027a38a47c5846b0bf904ce1b0879d06c210c40d88417031245d409983ef062e0b8433787f7092a378c237870d20ce20440edc51d238904ce30484090fca0d8421881b1082e062442b9175105e0acc00e930d07ea098413986e503b604cc3b78bcf0fe202d407186a715b22b7462c8adb030e1ba40ff82e301d6375c6c283ab0856051c0d28fd91fae22ac0f3874b0eae21bc360895e9baf060c0b046a788121d4c4b89279106d04ce35381328dcb105c5e7813d232518261b08431003a300c6668147075610ac304830907de0b9417080eb03de069480a83648c1300741b084310362105c6668e0507563c0452b818922ea0fd430482730267076c20b91710dca04cc73780288c1306c400e8ccd07563c040ed83610862105c0c483f504e64c346018a5722ea1af43378bcf03fe038c17180eb14ae105c0c491751cc218246eb4f01980633340a38f011e6d44be1128eac9cdf07f473782e2a13b20dc93c8284a0cf105c0c48dd105c207fc35e4f379d5a40ac7df4139a0ce0fbc18a82e51cc204e479b5067882e06240ed930d069e0d3409981dd1cc21af40ff82e285af0b5c1c74bbf85aa49823cac795177d410e355876e9f17012402583509edf0b9416f870924e53c3633591c49e030234634420da25e083408281091e1939c638887b09cb319cc20b8e589c434d4c99a81a286c34dfc1b04889900222226ecc5ad0bc2177431592f0988b16d432941db882e04e40ed436186c206da51cc3fb0885265e0f7838c86c3214c1b048d18fea38a21b0d1a506c2218a1b5c8ad1eca05f21b0c433003a31140d88417031211841b08c5b01ea0dac18983f50cde2f3c0558f8b12ce09dc426851d227a1fec40685ab236637121b5d19f1b0d0d860d88433003a469462284171472098c20483610ea60dac468842918620c4c6ec48d1881220bc20b8bcf016a39c446a8991107620dc31d87e522c23c021b5c7530812098c41784170312061c07a842d06d626244c888ed11aa456a1b5c187081220bc41d88370c661f940d588ab11a621bc184915886c310246228263105e46940d8841718b238840c3842d06c223445e7813d1ede265c18988ab06d636121b0c42d030e45141b088ed1c9e06946c28309213a370a51cc1b108c210cc00e91a5188a105c0c48c0301ea10b48218ce70ce6419c18983f504c246a445788db05860af43bc81ef1472182628b86530b5621343fd860919d646ce31091daa35310b407a8e4f034a33ac84ec1411cb5419e8cf8ccca08733c429185830ea21dcc85290871eaa16a42b083ab077a12ac84e8ccd260e0c4c8219066988b46940d8801d036e32dc6988d2f082e062421984612352348c3a98409082e062462283f504c237665e78e291ede49e46ec4c4598260c4c18a8d070756051c7df815d00fa01bc03a8ead24fe3d340478597188946a665b8d311a5e1d4c29189870ee6098484383f507560c4c68351a590ae06da7a1c5710ae614747a15193a2e20cfc1a55181827a45c61a586e5069d45861848e2882c701f40b1515b86122f3c7b7c417016a065c7b75159869a0fd40e5826104fd20f632e87511079453e0468caaa267095c12f80712361146628c83f4a23f105c7f942ff85fe0432844d08121121e948425051816a1d148ea503b88c23e4a818c07502b93fc609b834e9f5f01b404c4f5b8b12044a755c7170f613a9e1de817e914f088c832420b914e082a74ccea71d32088c7554e8582163a12729c0d3053e394c01444718dfa464a235c47108d617827a9c8f1112e14cc08785112575163e33d858e9dff09b417582a89cf339e48058faf1d6939e673c821f044a3fb2103d1c90f3600a410382e8803b00740db4ee5820a3ab273cce9b04323a92721c41503be406a00ec85300390b4e20582d29bf337e445646b58816456a00ec1b7089e06dc22f8e43038a0074176826d082a39e40ea89b503fa0aa40d8903101ba1a9c35a88570ed939e600e81b103120b6400e82ed1c8609b46f1c79d092a1c346f14e5589623b2a721c01d05da388e3ce917e98cb15ac3094a3b881639e251cc31307192636047862702fd00760db845f003920c62c185328d5f20c4044438b816a4142165c40b0cc20e2a105c9951079007697384151476082c0ea903b03aa105479d82cb04be1c0c8d880770362062400e88b70696395473b819705561f043b684790b2e388a00ecf3b03aa0b2c12f8703236201ec0d8801d07de0c5c2a189b50daa1f0402a819706a211e44268c6510210b2e0ea81c5082a01c47f891b10d5e06c481889b507de0b2a106ce831dca042c7a7420ba5ce28ec0d88f5304160c4c106807b0722456451c420d836210547a9820b062641340c49027041a1abc384898d07ea411492181330346323632485748417))) (q (ReplayFast.packedGroup 6 0x4e7e0c98b2ca0df41bc5804e6981ea39a29cec07d09514e6e2ee85db0fee01342465399a03218329c0d37b1d8a4e0476e53978c9a19249a6d34d0bc14e5632686490bb915d697f85748c6f1a1c31b8446a727007c00880e2a70b070c9c24e47882a0aa472382aca72319d4422538f8cb2195c6504bcf882e2f3a9a1c5b126854e36047817e9ff30c5c7fc538b899643d29bdd37b21fe12cc88953899da63f740b48fa2a70b071c154538189623b329bdc4bf099643ba9bcc745002937ae6f58614a6ef05bc7e3531ba6362bfa10dceb1043641829bac16f1fb94dc635c8b12a6d310bc2188f3a8f73101c3dc5365a012418c10b8eb2a6bf105c73e834f069a070c71b454f8ce6153a9abc5db0bba1fdc246535184221832751c1c31d454d3670e8350a68f0c4c21b838ca6870c549ed53418d521adc3ba42878cf20a1c0d35247884e110a837cb3d15062d1280ec7f706993fe63f89246822b01dc08a4ff18cb2195c5c245c7801e003408145bb8b8e16ea7f7c7f11fe13a8e0e282549d3b228c3dd4e4da216445c25f8ed2822b393408a8e1a9d33010c1a94e27886e20148df4bbd87fa0fec1ff8bbc867b19e414381a8866b109c7134225974e213210fc33d06690876751821d043e08641128e98843b3a8c113821d1d31087e74e821f1fdd3a8e7518ff9042a088474c4ff9a0de085c75f4ea3a03a3fe410d8ea2a67b0fbc1f28352a0cb4cf482e9065044e3a9299ed33d1d6a0874756533d843e086c8424f83a28a3e0a302c60520414cee32c865718a14ce632c8fa6a66f2a0c5ad53338cb2195c6cd532da28a47f2705c417031245d470583f4a657455c22350af857642ba990c6490ad92aa61ff8aa91f4d4c7e2168a4ea637064c589531990ae21aa454c679084e22a2984c64d0ae94c1e97c8eb302ea3e6a981cfc71d6605a47cd5301923a1a1a97dc62510554be68418ead02ee3e4a97ac3fb07fe2ce2977c623011e161c26b4def9bde111a976c6770bdd4b961d58b5a856b10b40c382b49d5715ec75552df8ae2194c2d78794a5bb10b42a4474b8e96247a736c40b1146262c1ac8e6d016a47a2780c62102920dac2a44e138fd63c0215ad14511ce23b40d282b506c937e60a48df88d571aac7095235885648d28c1c6d523054b1e1d5817ea57f0ffc8a44af18e8a2bc2909d0450701008e90980230d7941e6036907901354aee37081eca5731f3c0f686e10a9d0dbe00f831906dd4ade36a8256a037075c80d52af86fa0f2208fc383023d24ce2118932a55b0104925402b803e006408140238056008c081411f823e4aa63f0831e9ebf10ac7af4e01883638028adc14722b54a9e33786c78836035c363529f8cd62c7294bc07b235d158e07a8562a51345142a44df7816a37da911c753244509961fc83328173099405c8282a4f349ac2aa52758ea62202936c189030549a614f8302a4af0fe4221524f87fe20ea924c5b30ca548fe33791c4a47b2b64961523b8afa044a91ac8ad11d63842919c263080221ba911c7eb106d2c563b18b149c230c2c1ce8ffc9bc31a84370913295cb2b942b84dbf81ae068a679c98b13b50c964c5883704ff234c437832504fd1d5e3ab8dbf19e61d546e447578eae1d4470847578eae33c245cc3ad1bc222e28e3c1d7238d487e20e83f492670e6c49952138042006c081520d886e47843c8884ca4071df438987ae932f0f741848997057947ce3ce91baa3d70e741b351e98e8a0aaa70cc6211c31478635e8ba70f2e21327ecc40b1fb14736024813ea38f036c15351bf86360e3a198c30b066146f627f825ca3770bac0fd843522fd46d618e83f481c3007c00880e0a3670ff42214e3187fa38c28d4c40513b546861d692c91171467e0e181c504ad42ee1ee83092175464e0a4817ca1d7095c875825c9f0b117c78547ed886e3e123f4c7e90fda1a7a8b6c32304f945863ce82e0a2b307ec22e82e305af0fbc16b4e63a2b21172719d1d1229223dc3198e628d37069c0a092590d36211c719515b8856239c8a28365034a07bc07582dea2b30fbc34d514f8b6216bc18f464b8846192a89ed08b1462421a4bfc98f076a25fa875c04524d142ee1c782bf83de0afa518c6dd1461419e1bf82de858b419c84242c1858a0f6416050678dae1cac35687f8a02b1b6c1555007827219348ff4f378cc23cdc8b64933a5ca24ca4b7c40b0cc2228c4c5896e9c4710c47114ff3808604fa711c26d1c453f66169917913b52a0e2158a829faf1a843fc4e239bc6388a4b7c35912de20ea7d5c26105590ac602982b09ebf055c33d8367202a06a279bc993114a22e278cc01100320262780c6612045082e330840b04160d62772c02100260382737c04b00920d2a702c4950ff60d9a00ec01d036d37a678c8ebb020a3d7207dc0fb06a5375e7858ee51e992b962ba849b0b512b7e1fd828295b71cec2ba401d90a6007256cc017001a038a52bc4190fea19b442246d189561b424afd28f241514c629887bf03251f7e3ce87de8eaf1d646de401d803a06da3a5c6350be51ba62b890eb0b2e401a00ec46100391b0624d8fac803b06dc22f801c8d5705340a38c5288d71acc355881086c318ac2d6813988fe4682099c70d102100760db81b1082e06241b0843102660c4c00e8ae115ca0fd413982d7027211ac71b834e85af211c16b446b95ca) (q (ReplayFast.packedGroup 6 0x452e44d811087bf19e421683df01ea39a41318d7b115e451446d893b05864f6c3bc85770b0e35cc28b914b1b02518430d8a4e8033007c00c935ea8c7202440186bc8bf3186c2fc51658cf239a281cc3ff2072110a4cac9950cba19646bd8d851c0203748b285d7237126561d783ff123e265443d93231865459644f8d8907fe10ec6198427035e0eec71580dd1b0245941aa54618cb2214c6c4545f830635ea16fc49b0c1d04ae13682df22e604ac153545d84da034c07f91c88dd3145c37444d98bda13628b2c3ff088223dc4c5874527ce20ec5e586550cba06246bd94350b5a0a221b5c36b035141ae42888591b1250146b549639146262c35a916510710a8e3cb87910d7900c6018821700ba258c0fb429185220a8c1fa435f86be0d6c8355361a5424a1a916c4b70b1a48b49b0545b8152012406654598fea376452b545780da4daaa2ac7390e0e1af2a29c3ff248d513633092c9289a4f9aa28c48301b21542a27c359246e513605a944b8e8a0d52a24d1572805511e28e87910ae111be9a28810819b11bc06645fd88de17f2112c46f04494eb623793aca6bf11bc9af53b388de4eca73ec46f1cf9382e2378e0a9c6f11bc71b52df88de4b7a8f0c46f23c14836237920c8f2b11bc3ca420788de081a7a1c46f1e85394e2378e529cc311bc73044a788de129a3c9c46f0f2538262378e089bcb11bc6f24ba788de2e9a0f3c46f03cd015623780548f0f11bc3c351a788de469a921c46f24851af623786bc805311bc0145445808e01cc27184a92483060c246432d82124902116c22d0659407e024901ea6bb04649ae5443a4ca176a6abd4431aae32fc3a88cc49aaf1d643a98d56a887356466387551ac95106038823f2579154e2a987c10edd50fe04d8043034550f695e92990bc150ee023920aa873166428b879d23ea1f7c333856d1016203408084a8a86f0eb4a0f54358b5a18a42ec453d8346176c2ee804d0dc614f42465433a4d64ed2a18c06505514a36219884ca2030fbc1f2834a9e430ed41dd8c7c825711bc370805480cb11bc09580368007019400192409e37004494645299e4214a478e85251e3514a6294852b21e93c8688c8f210a4e440283dc1bb0da600fc83d542f87fa2aba31bc58b0c6d4f1e2c8858b278d50b651e8946914f10bc45354278c4a509a71fc43105da45fa237c46f1c7e06c2a14c125030947eea148992914f0efc7a2422188c2117c8058eb50442421210cc46108be097a10ad1fb04320854453437386260efc71442d585aa0dcaa15c4b709a23b0210cd05d04324212a14c91d27b5509e8c892d69e5b03d47965425884e28e2a11c8530ed94f369e68686a44f0bb491351b3884e46ca7bec1751ef950861ff89daa83f4e8c8a39322a83b19649eb53dd8cb20ffc8fc45798af215fc9ee541b897e3b0aa0cc68112362502a0bc61b02920cf271fc1891c7d3a7674e893c9dc73b8c49e5415a602247aa09d14512764f6a2b1c42d0ac550460c08f6511f21102a07d3a302920daaa06d1572645502e4c1882ca813214c0db5407883e068aa02c3ff1c5540fe20694049ebf0c2c1cf88011ebd22de1ff903e8a87150c45b540586260efc1a7540387fe2aba8c8d1910d0d11be237940190b206ba8c4c2ed231111be0c4866908dd42c68589098a44f10c49135159886e4562980d30113254dee9bd84bd09a6132487853ff895e12ec7634949807e25229fec4c71d9d39562658e54a0b30c4c20a9058a2f345e43dd4343885a0d0a9fdc661206e48da9fcc40d06260efc35c51eb861647aa9fbc6250d054fd63f281251c914e1e05a82ca9bcf01046f350b1a16217b47e3437386e64e1a9f8c4ab0daa45f202cc0590212134404953ef88121d4c32c883aa7db1b7441f9266a2bf457c0db471d8e3a1c5c5f853e980a611b419653e78816226491b534f81ba06c298ac0710131461ea0491870dda1e9c9a752d1823222424bbc6ed12691f3602787cc8d3f1f2c39842c78dfa0b1a0dec1bd0fae0d8c34f88c903f1231636284cb26291b2e4bb88c48b2b149436592d10b294f96371914ca7c715fc3a880d086770cec5c8875917050cee3aa87531709046e19d811aa76f19ac9db85e0a7bf109c1fc830b087a0ad447a506787de419a1a1c58b01ea0d0a8fcc4270cf247e29b3c4090ea603421a1c6790cb20d0a112c4350449470e28b91c292931b4c9b3487f8086482a050c94901410a5e14b887e865f0cbc7cf41d3807e074a73ac3ff1ce9369e32686490bb12dee09f85de8af3369c5bd85791705369e2c385811b4d4f762c2858b16e94f6e3128686a7af051c215833ca7ab19a40d1514d8cc618a48a649af882a07544d7467f8cc219fc8c79032a44b4ba4912876c8bfb0c5c3ca85fca7a70ffc3a9903914714f363d6887712814f2633e8dfb03054f1e98088fca02f1d6c80b47658eca1fcc42253c58cee186434153c390f6111a96bc40325ad4efe07f8608a77b0fcc00a874507ce0ab294ac031011114ee2e5929483cf079c29d47c388021f0a068c65901a14ece20b8e371cfa0d4a9d7c3750c214eb6243934300514b261fe92c8a36b062c8da44498dae1122300c60127394eae76284c31db942be7a890af20c54ea62048838a74f4e542b652c9a59206526f5c6ff1bd54c7e07a931ea2f345e40c953a3884e15229d0c07b24bd) (ReplayFast.packedGroup 6 0x37c4fb80c51e1e18a44088ad510023c5a170c88d07320b8405e8323151a296432588f910ea0ae41ef8f09038a004c00d81c90386008420b8bcf06a6038c3f28829105a20043888ad504b216b404d81390c5e06da191c2e107fe0ae405e888d073207240e18323148e111c47b88a31316275c4ee841706a61f947d388370cb22a2442a801c86470b841ff8aaf11f221d447b898b11ea45141ef888d05724d8c1cc81c50026006c0e481c30b4e105c1a987e51f4e20a441686330cb2200438891fd003a096404d8a190c5e0c8a2d3c2e107fe2abc47c8f6511ee262c451842307be22341cc8f09038a004c00d81c3004206e406f85a70326275c4f491990136278c12c808f271a1c447518ea48b4f004c01080df13a64f9c80b874506aa29322a9c50704a614122a7c41727a90f7e15c83df0c4a00721efc6170572004c0e481c30042198c1ef8353272a177c8a6841708320e242a780df0aa611fc9a08e410c422af22a9c6b70d621aa40e280130036070c04d848d04b21ca42d3855287bf198c30b93630d52004c1ef8a410b5a49042ed4a418c4217f63138ab08a9f188456a43df85721fd430b8f090d6e1aa400980210bfa19342df83df01be038c2d1854f10aa1dba2fec2b91e12004c010813901c60f7e5e781ae8713188452843238cc607140e3801b004a07240e185ad06464b4a170c2b9017a0b82191d30b2096183c1c483f485c33c2453f8013038e006c0128021035e057450781471c1610e452d81031e590ae605e888d1e120f2205ed363111a3c2435481c5038e1aec1e083df149229bc53884371cde2a943fc87eb0572296c17080bd038e07240e185fd148102f635b86a901790ae64178e6f08024d8c35b86a9038a071c0e481c304c641a48088e4507ea06740cc8e7f14823e74904876f0f6a0c8c4c490bd057223b2538cf0914de292400980250042037c4ef813f018a04bc77543df911a0f041ef4a419cfe42e22fec19d07e90f7e78481af26c60e64354801b0d76008421b8e6f25061fe497e8427087a23d41ef894f0bfa040c52080f51eb10f7e78481af1cde4a0c9b186a90d761fe497e8427087a23d48a283df033a45d21efc3df14fa4e8c5558a75030629c21efc427038a07240e1946b27462b54406833b072e0f7c534546b8fd639fc44052fd9cde071c0e481c313fe281c51187eb088e23dc1fa898b033a39fc9044ea386c651aa446cf0925fa3a8c44683b5075629bc53f8f0926c6071c0d793bb882e4d12751c3bb25fa2236751919f038a004c00d81c30136140c27d84ef20fa41fc800905d21061b4c37d806b0c424eec44652fd9d46004c00d92fca80f19d4a03546b8882260c4154e7d82d63e02536ce7d14da0eb453f546988124f8a1afc36306be4172784c44f1e11519e3f58a6ca8cb1fac5034c678fd629c22d2c5a518cd517e31293d69e2b13d427f85de9e131164a2f4a89951a1d4c5444e7f9e2a09ec8084217838a070c7848e7f042e3bd2a2fc1c703924d8c1fa5379a0023ab410b905ca6c7004c00d80210312037c01b4ae7838e0724207938526f20fd253dca7b0fd62b9a53bca770fd62b82914c9c90fd626928e0ca1513b6287a8d0c76d270915d68e08574a2bb0e6c2234fb391ee3e2e451898b289d3dbe0c781ae9e2723dc99144038806468273ec39d074629ba737c189083e45d2723c8f51c4b18cc9b1494f948a1fac52c4793948a04bc4e94335866a111a2fed1452746294419dc80d0929077e21a826d05ca062420d83f506320c6c09580d301ae00a207fc33b16622cdc3a88b3881b7036c9de84311cba09b420683f11cde519206dc43104da10348ba915d01fe036c0ef420b84163a547e981751ef5082e1058e8d02de3e7a105c16b02d23aea06dc4311c4a03fc13680db0cfa082c72e81e701ae4faa105c2a506a21b7441f87390f6a4d3c3b640db81fe389406d820b054a3c4a105ca5701b703fc218915d081a45d413680db03bf450c0f0804b0bf9036e07f843104da389472e82a506a21b740ef80db0f26079a0efce2501fe0a941a886dd0fca1d140ef80b5086209b472e876d0e72079c06b820b10b20072105c859171e082c57b41df81fe02d4218826d081a37448ba8e5d10ba21844a78787003a14dc0f380d701b63e2c7238b8f15ee1f943a2820a81ff0b64218915d04da10344da82a703be3ecc73e80ff1edd44be00e8b789f67103413682a708623ecc3708dd122ea1e5429b80771c7d3896136840d086244bc71293bd07e944be218826d00923974a324223a7fe3b02110c2212452088c89752299d36089c80040e78936039a8fcd22903514666331847f233218bc32685daa02f197c06392c8932b109c7168e6884eb09d480b4019803226540db506b8b0e1a1a721c6570b0247e24cac99510a236224cacc33132a41ac6c049959c8634f45b280191ad606244ca8ccf1556517a721c0191ad60ffc619842703120eec2208e2b11ee360409e898b229a1f947d381830cba35ea1efc0f50282069200ccc33035a36145b28e43199e0f7c684867908be118422788531b12189432c8683127a262c0c993a9123e35ec3f28d3d1cb200645e78e2907de5192721cc33035a361433c8b6508c2113c4298d890c4a1964341893b127a45144c58e69123e342469e826d1c8639745e794658f3a079aa30c79d0a6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ec55242b985f60be498584130572115c230833714b5115e17d930b038a004c00d81c314fe116c22b82f71562155c516433788264c2c17c82fb057211844d58a0f01ea104c98582f905f64b9c15c8461141e1aec35486b70d62008c4d58aa1003600940ae81af0ec6051c349884b1e5e160c3338a9485730ae419b89c914d2288c54680f5134344fc0a38e34866f491415c843b07fe110c47a88f7228a262c19b86330cba26944f383ff2382268495f49a58d761aa435b86b1004629b43fc83c907423d8c41b89a10e8a037492043a1a8ca47f4a33433787fe110c47b898b248a40e455487450fca49040cb80dd066e29ec4ed8c6685f74c2c17d845b035e062420d8335886e45d217dc1c5003600940e48437071a0e3c406815e85f34c2c17c82fb066a28bc52d89ab0d6e1ac435486bb0046283c07a83a103e229fc21b92d70ec7062420d917487430bec4d581c50fa221547a58a9d036a16043b18a94866b4c2c17c8413248a062420d876322ea108421b8335074226dc32e8aa920721f943a29241134a065c19b43a188264c2c17c9245083606248ba8437066a21540c4841b22ea10841ff844311ea45143b18dcf155240e43f287452482065c19b8a770742297c7218a0287434594a324335939229a451f8a23151a03d41d083350cf221545704dcf8cb2373a3b1c0dd0ec64902985c46125fb0c0c42a92e6a5af21540da52b38f164aca515c7eb155111360a38e4685fb0bf400981c7003600845178e0b075e28aa17ec44d08720bf2941c58b26cd499e8a29164a453004c0e3801b00420bcc21c8a2f1c1607345374ef9882a4d121ebc3af07fe220490483d71df1155e04c8556934b27244d29229075e22da920c1c70386106c15752239102269290cc659207147860e281c326f107f60fe810105c5460e9b69398a17b09740228256a1770e141bf83f482470c64091469780fe1a5a3e6c6e70f9942e60c187d4865b12e419650698b5e470a298c7590a61419e1779172a09719643f59219123d3fbe20f939085430a8414783808d1b1a3427e86309f431024995883a9c8f109c51c8e4727a517e62fc92d69f3b0ffc7164f5987fa23d447b914511461a240b681849d7b3e840b48ebc85af10dc16b45a58cd61692796c67328a13c5e33694589e270fe4a1b4eeb897a4ffa72ac4c31ca93a961f490669d471ecc8c14e9f80864f6273fc663286939be024935c8ecb140ca2046718ce21d920e9c6d303a5394e36b9266979700645e54b938ebe2e4a13fc40104fd391606b8e52932f0f5c4cb4e4187ae42ea103c6b1040d0ade1e982b686df062c1b74de38872378a70cc4251d3d3846200922292670fe44994de1886e47826eac6d51bc122261d5888899370eac70c44a78d62129a18bc3171fdd112636a8448977b10ac7084ba988fe4ed23f1c31b0fc52d762c3858b19352c5633e940895cf16b432dc62b05bd09d624a879d04ea2e9a30cc67d036e196432d8ca70c322fcc593814915ce24ec343858b10ae32b2573c6590cb6329c5938bf30c6a18cc8a2892922ca17cc7938c788cb7196432d8ba90312060c9c74abd84da2c52558c1c7039210cc1fa4a8981ba4912542c0b501ba0b2c4ef4a759e6e29ba538c43907e9293632f92c8948f1ac4354872a94832b9c784441390a2104c20e8a4122ea28d42308ae69483113c50a4a198c9a159430644138026008420980df1cde28542268f08882728544288413089a39bc0d84a1590a206da505c49b26c127be34892b093d30d141e449e3884e38c2209c1c70386104c1538f0893bb03d419a49d387fa197c0c249bfa48a29ba4d3c1c9038610541a545f9914624f42fc45fd8fca17f24d0ca5f142a03d44db4983882a260a19bc1c903860cda10bc0c5042d260e0e481c3069b0d349fa834a911b0ffc5ae88388f7319643c9c3ff075e503448f464ba31e4f121efc67923f904fe3108801105102f605e888d07be0f044d389a11e1226ac09f87e50c962724a0188f511ee45144c593a90c6647f44cd464b87be1fd409f43df9e1204fc44686a90d760f7c3fc83c9086e39ba1efcf09035d0c8e15d900e8573109c2118a0a827f04fc05e899a827f0f7c05e888d1e1204fc19183c9057206da2d3c6790c4a0e2632c868285730ae421383990712507c4df4389934a268433781c3229a50d4314819703320e24a3589c8871306240e38e6f24d6498c9d74323827e105c191413f911a3c2400d8025036604fc1e0815d10a20f7c4468399177a507c99188f511ee23e48a288a31eca0e242d389dd150a1ad42fec1252299169e1ef8427111a0e640a385a714a227bc3dc944d1579169e33181c503864534a1a8629024a3dcc0be86b52616189c4f14389951a27dc56a91fd229a18cca1441918c42503a09fc3df05720094009813f1e1206cc4468399229a0e240c8941f13dd0e263c98389281e29420c8d14d084e169c09781910c2e18842fe85df08fe1ee455e45a7a83e29d20c8c1c50386503c2d38181010609640c888a31e2506468a686b10d521eec35a8191157a2b5405a919910b61ca22d3cf6511f24c8a1efc0bd1e1226aa191c1c90386375215cc3f907f6291205ecf09057202f409e81ae817b0ae40e481c3017a10643fa835285c320a44c18446817b0f7c05e8f090d62004c35d80210646296454682e10372) (q (ReplayFast.packedGroup 6 0x48942c18751221d191642c8645135a18bc1ff8427077638ac8fc89c10282051c958880d1351191642c8693035e0624322892d139239a448591fd14ba2a6c19d8a80939320bc0c388ab115a1dbc8c6865d152e060c54d8621130524b6417818708d2119423380eb01ea297424a879d0ff615cc333849b152e2a6c32e862112591916417862f030e11a423383ff084e265495f80eb077638ac22088f50c8a19744e488470f3a282c53049c98ae6199c24d8abe93870ca42ee89bf8dc64b4a4d5c46308ca27c44d585ad1cbe43bc3068653090a26de28e83289357126c4f849a78ea248da4d2c85913c1267e3a893fa9337200421581570b1d260e2348465029217c24a7c08d076206024a6c40d24710d8e1b18030843f0a3c10f47f9803a2dba372cbcf027a105c372834b851e0d2a3e8c7010ae51f0e343889b25991e5652b87f51bfd0cfe189904906a60f0419f4787877a3c823b7c46708d2233a068c40b01a10e2e3358e49206604944c9838b27711d8e03c917a8d7b0df4729885307911aee0c1884888bb0bac22e46b790ee233444b8719011a4b341de8f8f04f608aa358c2ed0d53117c06d45a58b3249fa2abc5eb0bce3f4222bd12f1a99112e0bc8e88882706e417443e987d245da0e4c75103910e862cc9310872f3f447ed85e71fa909d639c8ada8027004c13a43378026516a19ac01328a90a8e00982a28653004ca3141df8026077a066c01301990896009822485fb004c9d642fb80264eca17cc0131c6d0bce00992de842f004c6f041e3802648320e3c0130f2907160098f428387004c72241b9802639820d0c013174d037e00987868053004c8d3402380262532010c0130d79006e014801381be008c10982f3038607140d080130036026473c83cf0d621aa43978d4b148e06e401081e3032e0be2010c6b10046084c06f81c3038a0684009801b013239e46a581c705e60f3c8a192450041078e011821301be0bcc5e783ce8373037c011821305e6070c0e281a10026006c04c83cf03c6085c34881b9082e0cd210bc0df05e6008c10983cc81bf008c1de80130036008c10981a101324782010c0130042037c01181a1149226ac10b89de85f3070c0d081c72286004c0108bcf05f2038a179c1a105e50be62d2864d02710bd60e687c2817b05b40bc8fbe804b05b40bb8e908047008c0d881a10386071c17a80bd08360a9c9c2802308260be43e0937f233d008e428885503420bd405e81c50386009417c802304aa0bcc0d7402383420bd405e802500460be60d086b70d52106c06e91a08047068417a8023248a0be4179c44b148100960d082f5017a071c0e180248047068417a80bd0d621aa40e281c70386095c394850309f613bc2808023004b0bcc153841b035d008e35482f50342070c05e86b7038e008c0128ee50eda3ce2012c6a90d761fe40d082f5017a004c01280dd16f5008e35886a905ea06840e180bd0d6e071c35d9143134e1db40cb924505f2036c011927e85f3104c4ef82fb154226ac2098aa513be06840e381c305f23f644da9143152a1d1454242fb94ea2a9217ac41305fa062451f89fb05f628bc1ff84270342071c0e1899f088623d48a293a3146e0ca451382f5083619741538a8914650ca6555818314650bf617d9245145d0bee0d08f09081e070c0e382a90e8a005455842f587fe06840e1903908861d1447b93851cda106c4e742f38342071c0e1935b1e110ae631291f6853747f48a3913e8393197481c41a185360ae43e482f510aa28d40e486b10d521aec21c8de505f60bbc35b81b50342067419482f3153a294c4e18aab15850bce14d82b905ea215451a81c90d621aa435d84391bca06d40d087c9033a0ca43e882ef03860bcc4d58a4924522a542c0808885e70a6c15c82f510aa28d40e486b10d521aec21c8de5036a06843e4819d0652071c010801b0026382c17d82ef08260bcc47b898b26720cdc4a742f385720a6c17a8855036a0bbc179844707720bf219bd3390326319a17dc2b905360bbc17982f508261ac43548013038e006c35d81c9038600844e48aa5147e296442a843915c228d46f287c90fa20ee422388f711464b2c4fb8e0b0342067453e81cd0112161c2c08ab9163a2b2214dc4610536104c431429b88c20ae420986b70d621aa421c82fb05d61d8c395924513be2a84552829b1c12054c4c1429b88c2104c3b19245154a26ac4ef8fd9152a0ae41758a2f0e321a4434986a9038a1aec0e481c30ff226fc3f58e731c92364414d81250b12401c54842fb857210e423084130d621aa400981c700361aec0e4802105f206247058de50ff2066417d8aa5144629f4789914d15a90bee209846105f2072435882b908721aa435d81891bca06640ce83f7038e008400d80131c161fe418386b70ede1a4c19b82fb1542287c715914d159d0cde52489ff148a3c4c8a68a5085f71aa435d84130ff2118415c801300361d4c17d833707324e0c1e483a1072e29bc3f58f231dbe042c891439787321d4c21c81c5038e07247d08e470c6605048a4839701d6211c90e43a1941e281c22391571c210cde3a986a90d761fe41d08337140e51941d690e6874329bc1da87eb21cd0cde3a981c50392109c723942527a6050447a88f70c6649848a2898b074220da17dc9ab1336109c91142f9a48a277c5248aa11356) (ReplayFast.packedGroup 6 0xf6e09e8f17280d0ade0738421056e195c004841f07b6214c26b8a97109e2b1c1dd86371371135e210926d01cd0f6e32b818903062b2a15bc4210012039c20f84d7144a272c15b93d707b62a3c527833b133d135e429846488cf159430a44638c561772210c00901ce107c56b88531536270442793c715a1107e26a841f159a161c50d441f883e161c4ce841f0842284426b858b0bc6282432c846308ce2f3c05a93db127a23c44c5852f27de285c4f38a008bc71964a0a4421883e06241dd8637084223f448e86870b024c640c18ac688430ffc21d8833155e110421085e3101a4c6454545e389aa11a6426878b10c5107e0c4846909aa107c54f83ff143a109c4e2801d14f20ebc44c891e883f135420f885715b9107e0c4841f08d3060c30f441f89aa06244e2801d14f226cc0c18ac4856f11a423381870cf2178a073c0e713c2107c07389e10c8a13544f989cd0cf20ada322c4d513e6196420f40e789aa27cc4e680e713ea161c42789f88b0f19e42c340e7939a109c26a89f30cf2039c343893b128e451443d81ab284a03ac4ea89991cd218dc4ec84390f3a46ac1dc89d081cf273400489f109aa27cc2bf858513d6279407380eb1152195431589aa8c3f135432c865d15890ade41782b68b0f061c2338469105e1964467893d07110ade2348467030e178a004c00902920adc4e6452d8cb2192c48f42b78c8a002415b846589aa06da15bc14d0292050433b846308ce10444ce8a0d0cde1dbc5e781a3141204942328a170cae160415b8683019224f449f861f140223c47b2802904de14b44a7874513fa0bdc15644658cde10443b781a3024a2f3c504846308ca161c34389410c3e245c01492ef0a362c8450945878aee161c5d48a128edf19dc05a82b7142e035406c876f0b16135a3b7c42f08d2119434387c3127627f449483c325da1fec1c883930632080400d461f88d2119449d893f12523d94976894f0ff627f41e19292856f118c23386570b02187a009c2b706cd0026322800908ca11a433b85f1231a24fc34186590026289423284690cee17c48c6893f0d0e284442e899d0b162882009c6450cee119423485f1147a24c2004c46508d219dc2f88931116624bc48b8187001206a454183db0ede195c32c801313c2107e42989f8802706a421681a701d6118c232801312564bbc4298a6b1596467455d4013954e2a0452e8a97083e19c4009492b90a6272a322c4d5143a1354004867b13062a7c4958931131622cc4e28e4f1216007453280eb14f2215ca308add10a629547088ae28c3f506429744d790ae288226ac9c709aa191442c8a931536187c4d68a110cf605244c1892f1262245c45984d7034e15f42c480eb152e4acc55149c78c52271a4efc4a50135271e42c84d5138e2a5c4ef84d50c8a189c54949df89aa191454989df0afa26b24efc4d5135a13543228a93011e277a4e3c8590cca281a4d9c40514051dbe23484650edd246623887288bfb262c45186b50bfa40ca26ac6451232135455686650876284c4ff8a071565135634884d5133a13544e388551441135648c84d5136621545634a078a2e483c8e249b390aa145c33284d5087606bc0c486270012194c2d68ad089ab1a4448c864509aa26e43138a0689ab4c3c26a8627001226640c489b289ab1c5c23184650b1213524e3c9190876191450b8a130b32162404789c7035e187c0c481831435281e047858913bf1a4c4e3c46308ca277a4d9c1831381246642a891913661a4c3228ab708c611944e3808f0c4e15f44efced322164f4487a465f891a39fa201c65f0805135e2318465011e135a4d9c8550c52185c48c8ad1001228824cfc0f514d524664d9899f08c6119438b84d58776189c26a93c31231267e4d9899f0c8a214455d499f88c6119c4cf49b38c8a26ca004c67b130600249d149b38af6160c4d9499f87fe19744ef46458b3a267c3228851144910f6883843c933f18bc4cf4a0388c6119c2c189df8ea240dc4ed499f940e280c4cf83ff0c8a0eec42a8a21088e23dc4c589db13bd280e5078a02943f1c6404681cb0455281e5018a07141f19141c58a1710aa283a503c99f0c8a286c1ff846308ca27340c4866910aa28841dd8621088e23dc4c589db142e11fc87791c30a2e4ed424e85b11e5a035400d438b88fe0e2c3f28e071b4e1d149c391fe93bf16b44cf83ff0c8a273450b89df02711dbe3b7892b0be1267e4cf8a038c8a26724d4c7e510761d14703499f8b3a19145038a03144a26a432284630c5e11844308a21133e285c23f838b0fca39fc84886211435283e510899f88c6119c2c1899e940f217c501c645142126a632281ad13991916428864510b22a9c2ce89ff13522b5a4ffc67b27461884456918d130526a632285ad10b22a9c1dd84270c5e111c47a914509364a1c7b98847028226a24fdc13d229927de47b945293bf11fc73f87e5032e20dc3a2927c939f01cc00d492d87fe4c8a322c92d0c8927262d689a5901a4a1a496c18f2801191631786450c6619ec4968859035e167421383ff10aa18bc4e489a52072145c3a28e2e9393109c56883bb0b5a126c220860d0c1e23d44238141228a26a67b88572934b0ffc2219039155223dc3a887e513162afc8a6891f027a29ca496c85510b2269454d81890cd2167424d89ad154611940c185ad152e))) (q (ReplayFast.packedGroup 6 0xccc092816912d904ae3f58405105e22ac457898b11b6276c7088837132e36dc675874510de03747d540619bf606c407b8857062a19d40308461037a19e432c945f0456162c9418685127a262c22f82290cf219642c586851282225c49e898b250610c4208833f04da0b641fa831b071602340898111016a03ac095438b923e31fa19fc611067d08ae32c84110c4a3604341893d1316247c3258d5c837b19e432c843128be117c0de858b25061a1449d893d228a262c0e182299996247c06d8d38838707ec1c541bd8cf219643128d810d0607ec8ac893d01d6262c143891f02824d1c6ae40619bf606c4230800918aa03dc2c582b303862fb4046862527b60ef438c8941127e225c46688771eca21d4088822b04523e3c8b7817f25f620b403086cd0dea1d1c0de41c38b16070a33acc571b8e11842c58675194e02349ed83bd0e32250446688770d6e08a43d78cef03de1de471f46758cf210c49ed893b228a47f46c185e383f60f0c1c5d15901d61a6a18ac857036237ec07b838b062a118432c84110bc6517c2d3893b127a45144c59165123e341467d864b877e18469a283130dc9178e33c86590822517c22f85a7127624f48a2898b22ca247c6958cfb250632d40ea8d0508824d1218acc5508c230442c581c317da02349ed83bd0e32250444b88cd10ee044411482bb22dd070e219865908224f6c49e8941131621dc9f7891f180230840ea83c5088226d41fa82a9062a1d1473881c28883385488087e5032e47a441a438b98ae34b46e38389a2ca162ca09434d81ea10b43128a4e867f33bc660833d8cb23b8c2d342cba46a47f207bc0f716190a6e2c2905a83c310540ea83130699045e2079345077e06840f08e1481f31d1494f40f7822e2e1c33c80f7022e2e1c4298b6d053603e44278b890cea2dfca1687c4822f03e4165829a81f303dc428864a81ef0a6c07b8679170e03e41658af481f303dc33c8b871716045c5b6833d171203e44fb433d910e03da08bc85d01ed03e6205811681ef2e2c14d80f7170e03e4165c5e3035a2db207ccaf50cc203e45c4885916da109c1658b45067a06ac075879d0cce40e43a88b7e867b102c71642cb884e19848e8903911ee1d447c58b7e822f228c4c589db289e2dfa07cc857035d03de5c580f915ea062407b8b450cb20a6c31285a727ae24f45b0898b05b2247c5a940f9971619f407c886301f22db4213840b01ee2d1414d878d05de374c0758e03071103e620580f7168a196414d840f05da215c4b78b89127a4f8c342868307162dfa07bc29b085a03dc57a80f916da0ffc98c833f171103e607b8af5085a196431285a7067a24ec0a091450536106c0c4865923fa169c5b0893d1316247c5a99345114e0c4c1df82712302068207bc42d053609e44de80f916da4c645c48f9d23a21a240d588f700c203dc20340f9881610b432c829b04f226f442b8b8927c62dfc08b85170e8a0b2c8a281ab035203e407b8407127a1e2c34244079146262c3b7433fa7c64f7490c8b7f0aee2bc2165c659114224ec1ac8685016a15dc8ea4117801210b416592371312264c8a288a5035606a435a806101ee045a14dc29b17160cfc4288b86867f19f440281b685372ccc4028b6d084e0a6c319867927a618445c3429b966620145b683fb084e101c2208b8710f62e2451c875327a623dc32e898b16fe20dc3f2927516a6105c5e7813d0d22177c14d8489067e2d8243dc87b08832ccc4028b6d084e19649e9931917110e2647a893b131211041c48823267120164298407035a2e1c33c885717122ccc5c5865927de264c48e93f6880f06bc4298af516662e2c330880516da109c9e98b89080e221e33c887b90aa2e1a203c661084e4f4c5c4840710aa2e1c51c8f5923ed20165998b8b100a217633c885c900b2bd442b8b89100a217642c8b86900b24844c9891d22f22dfc33093670f171a0c1c5c5770b0a0e2a33ac6750ed6227c28b80dd1c02175c2aa476f8012102c33086b5032a276c08bc117006a221a32ad2432391192e9f58b868c8b04d409c461f9d3a1f121c5c6170715178e2f188511715178e2f18b5307fe0eec99188f713ce262c5bf89db0c2321545c445e387fe0ebc99188f713161fac48f92090cba1d145bf80dd06a90e2e1c58b768a6f28648e244d58b2e0e2a004c009031e13540d8412b825614da0abc3fd02ae19ec8fc45878a2e2c8224fc437100a2132232c4251c61118e24d85170b2e15b2004c46309aa00242f1846309aa16b400486170c4e2ad44d284d508c628740c380090c4e2ad44f981890cde16b43298617150e10ac0a383ab08ca1044429843315c620bc2c38125027a29e418587eb080a0ccc47088e711da47ac13087fb07ea1844306849f235d161e23184d510a62b8c0048627156a161c4e245e38c422b322c3c4d508c600742d689f30cde20cc0048617083e510c94345518b2e38ba297c0d501b2006a26bc6d70daa3fba233cda70aa1118e3128008883f19bc2d68462856f16b429740e7a0421852004c0e70012135420f82b715c62b3450e84d50cea214c54f884f15ba109c1dd83db14f20fe422088f91eca119c213844111f221d426a85ad09ae1f94414882d0ff61c5c55a852f8c564a1a26bd4070cea37647f7446783121354092817d0b5a05040a38653150e108640684670fd9) (q (ReplayFast.packedGroup 6 0x46ec1c08ca705d2023470740c3884e0e8c89f814711ea239c70240bb98ae34b407a80fb084e0eec22388f511f6451444b81a5028a050c42a8dc70a8202ec0648cee817738c45ee841b1b060eec22388fb10ee225c47a88d9086e062456985830a8237bc90180c30176023c046817110d236bc460859d03ee0b0415e877904c221349318691219d03ee21389a0801303dc1468061001203ec09588550452164447b88a30bb6275c5ce8bdb084e4f4c2cc879d0c664c4c07592be845319941ff8c01084e110c47b85990a2e1e747c58bb7031250e40dec6531e5a1e2a095c0fb00120a3403080f707fe215421c849508ca04ac0de880b0b2223dc45188d31316276c67282290c962f4a114c189082e0e2c1308688837b0ffc114844311ee262c4ed8ce51aee1134625412b87fe292c4ed8ce51c22354a07dc061051a002407d924501ba062433285990256180c83481c682573804a2e8667020200a208dc1890836037470083f502360aba07dc28d00c2002442a80f7037a09b41ff80fb0cc2201445c8427025638c4221903905d636e46a988fb0e8a32741dd8415119a023438c8c99259108a62138228837b03dc3ce885507fe06f4213842318aa312c617896b23761c645f641bd892a1fec21c826d0312106c1fa830907fe110c47a88f7228a238c1338c4b077606f46a98a2b0fd618cc170833302da06a20ded2a7087209b40c4841b07ea12543f0945d1cba06f4237426787fe110c47b898b087209b40c4841b07ea12543f0945d10aa19744ed8aa90fd6357472e846f254e06f634984a682570ffc71884431aa628ec47b40fb87fe2f4c5ed8a4b13b500260308855001102e605a87451c31002645080fb051a03dc1ff843b00c20c0c35a812b1a5632d4608942527a61d4c72388f511ee23ec3198015028a050c8a288d3131621dc0d580b9242e03ac33387790b4a1eb43d587070f22162408390690042346456f82810fce1c4c40f84810c5e099c00490908257166407b8899037a04ac5ce8bb70ea6221a0dec0f723a223d446c91450a2e166435a8ced18aa098c07a8e69058618cc3bc9039059e512a095d1d111ee262c35a83ff087609fc60088a5037a04aa13fd1d111ee234c131875312e209fc4438826914b300466e83bb01ea023c2c48dee837b18cc31781bc9143018407d828d08761b340d748999f664742004c00920f51fa600487e890db0024436400b8012002a432c00910c9225600488de912700244a548678012219a438c00910e121a6004886881f7018442a80fa904f02d45e78c2081f70a3407b806101f611944138d2119ca1d4c625888787fe03d471948278cba1d445559039084a32d2232cdb9155633b207dc0f708ca0ffc35a882717b636e462a8d2b0836197407a8aa91456110c3f28d5d11ea23ec09e8bcf228a225c05a81a50f1a04340a38dad011a05a40b880190c5e32947cd831301f5209e35a83ff088623d447b91451316276c5e98d211896062420d80f5132a06943198147155228ac6bb87e51aa63be4189813d179e0a3c1a946b5884e1094608446581ee119433080f70876209c7ec91d11172109447b88fb1aa62aa481c83bb1146233420a87e50e8a4b2435a80b5024a26bc64e8a1f134511966dc84651a550a363e2828c90f716e48e1485d8e2e20aa418c08f20ad20b63a88830904f34ac7ec8d20900b31547ec8c4a8f8b216403043d58ea2160c86c87ad07aa0f444b4478d811e48ea146c28d035d0c360478f5a851b01840d6806110aa0184186828d0bb719a42cc8517287218bc8ff8f2d08fe065c2ed879d0f151dbe06e8e010b8246e2146c061061a1a4c3b7862f00c219a418680f70d261dbc6ce8d950ea2160c21c879d051a335c3b984090192261c88c896b214a3c7c1308711104a0c1c6f39253243a434a146c79d1b3a36542c1818908364a9c3c59225214a09b41758c95011a0ef476b90d312b60a341e6478b9eea16c40dc476f9b3a36543a880f70b0601846c687170c4e1a4488c911727e21252353cde701c6494c9aa430d9b3a0c346ca8c3b01ee34442cc85170ede16246c686750c5e11fc8ff8cd7016a065c13185df0fca1a9a3b7c5170b3203dc68880f50d9a0c0c7a789810d223f14850862702da36347cc901f23fd1b3628b818901ba380493591b8861b30ec07b8d110cba160c8ee875119ae106c36680b527aa0494004865d0b061d4436680b5085a03d454c8bcf1a8a10141da87eb123e25ac79290231312264438987150ef60f74186830b228a236444b82bd1296069408888c1259d1b3607a810f112622548a288f1191239a213fc98b105e493c90b863b04fd1a6e1778abc8d13447c4b8467581ba161a325c9d705a63392308c625076a412a1c5cdd108dd0cfe31292c4862b10149f1406180c206da115c3a31b5508a62118c2e837b26a441c412b996a265466b406181ee06c40308dc5003a314c6ad812b10ae370c230845f0fd60ed40de8989131e239c43a822919461c6484590851ca61252114c01d1ab60ed43ce84950ff6209c5de87111afe07ec8dd90eb211506f63f5840513b6384441b8db719d61d1406e9188825701846e280f7003a356c2028c53030e10cc0d884111a5203d421688571b86118422f87eb076a3d344c0866f1f7e1aac0958e690c66247c4c4898f132223644728897132e) (ReplayFast.packedGroup 6 0x1b22105c115093618ac18e411590d6045442b8342822b21ac07380a310a6039c105811510d6215c398899904362d7422f90648437039c105811510d6215c4cc845f0436186208ac20f0229186639886190c4a2484343808f12763b548a2871d0e2e459463b420b81ce028c435885704151b3e63780b917c9082e1058343a7921b3a105c0e70e6221ac22f8999041615e45ae89bd24fd082e073873110d6117c4cc90a32102082c1138eb084172664435845f01ce214c840820d0cfa06c410583ab13ea32446478c7106862f9a490cc7301722fa20e2c1d7208d039e0e280e700da19f46fd81b1020615b6058923e81cf071433e886b117e215c6fd81830b5a0bdc20780e70c5626944e240e7836219bc6fd85ad0b5217842b6880d01cd17864ef894f00ee01d44dc85e11bd624824a7c9df134249dc38485e08ca31fb44068c648adb37ec0d88075129e040c4ad80b10ca217842b641c5a79207124e4c5ad269227c404d41c5838a2724435840f0cfa27ac04a8097036205644e649eb838a272443588bf081e19f44bc81b1254e026c100892a92f327d443f8dcd036107164358857038914ee04a91ad235e068c1fa828f13e6095a0e2c9c910d619f44bc81c50c5616a46fd866d0b5a0bdc329862b0b5a27ac28e81d70082011c021853b05550716435867d117e07144e44979939221ac45f867d12f127c603780731ee525e620782f7089e25e40e2862b0b5227aa4bcc04112f127ae905809b00e6275a4bcc00d03ae25e415592b70d3107162d681c5008225b4037809b250e126c423831d15ca323427a878325a5071620781c50d9e025404b81b1139b19bc32281a2838b113c17b831d00e6126c4e681c4939321ac33e89c905ee4d3c0608182939321ac45f867d13d6215c17b89f10c5627224f8c5a913e208324fac15b02b127c63f68159040217824f5c86b117e0bdc33e89eb0c5627c439389aa93e73cec2d6935093e30bdc4dbc62b0b5a26ac9438725108e26dc57249eb90d6215c4f049e5982e479460449e190d6113c45f82f70cfa16a44ef89d71b96097423889208f230fbc1388391100e0082309c7ed101a1e4415142df8936184c16f88472611277e79d865093b30e4c1c882331dc1275e2b992a113ab211c30a49d18936458a0acc1b102470e2c0cb8159024526ce0eb89b325ee0aaa4d0d1b112411946490870104b90c762b9856f108e4bfa0e2c4a509463cec4d085710a3e19446ea8729038a095c4d98291063a006a4d0c4a51341273617b89cb258626824e5cdd50e72508a4d0c9a10555248612e892104a9178612e82550db63caa29dc53b0bc1271ea2185dc938b261416f421b843642024e0c58b1b81251e3af8946937b409c83249b980ee01b412e49b383ae095a4d7d1b50041112e98392f902f6112a4d6c6a11de526ae12e849b0b5a3dcc108928693533acc0b98e908d331a6415546b38e7615c218fc6b3063e113c73b49a183ae026a104cf3b239e3eec10492011f69260e7cd908302d63f1a290c271003614844c1420b841a065c10542758dc20ab413a876c933f15e4105499da4aa01d4252861293331184435499798ee02e45f846e1855a1b84153498380360e2c059496f8cb2195c693496d85be277c30749698b161604692495b82b2490c85d494f81ae171c106494b89a6131c7614947882a459a498c8c7037124be3238a288e17108c2128b3c8dff1c2c37f850c925720341c949218db61ca247ec04725a9237e2b285c4919b0ffc1fe8afa918f062c62246038a2e15b430182a2916709c415648a984da29c244dc89b1c0122961dd92e4914301d48d6489b831219cc06e851728650d8e37c86d306c521f61dd83ab10f9221e0ad81590035046e3af811a90fb0ed469a4869a5a6499420f475f8ed21d7c010483184da0bac1534827a2961a1a405d2a31caa506c876480582e2433a158c2b11f6e17623f0c6871136044a3d5c26d05d61eaa3e2c043280d1eae20d901a8f2316cc943475da392006a1c5c0d307151d3e18c921e8e0f09b417782a683e307c41b246b5816a41522dec2a705561b542de468983aa26d4155883f1c29195618c81b88c97120442980088c8b04d432a80288bb7168c23f862f0a0d136e4288008894f160c38b86271d56023c186852b09b5120650a800888df21c44634465a77e006a226c8d307f21094131916d24650e2e06b801a859f0a8c16742c38b621912141c0c90eaa0a0a15ec08d076205fa13fc7670eba0082133c68d237908a638a874f0f6106f63bd87490f59051621a9124828745fc099c3810fc204ca095c3a52435030e438889481771964342918f032502e633c887d22c900263e280610176002433285990a2e12543ce856d0cce01e438584a9035e145c0c481bc8013018442a80091a5a03dc62b80f5018610ec6e383bb088e23ec44b88311b5e06bc05d8009018634b428b80610b3219940c486530ede38bc8ff80b919dd030e00487c51b3d004e21383a3028e069445788ad228a236c47588f5002502ee00487c51b3e315c07b8dbb00c202ec2138dbb1c622f7442a84391b8e160c0618cef0ee60324a12875511ee23ec469889710ee1e7456f8789021e1e343d88261194e03ac6d78711077648742ce925c818710e40c48427083609b41fa83090186360c16c8d5f24ae23ec44b879d092a)))) (q (q (ReplayFast.packedGroup 6 0x23c43bc85330a222b92105c65704150b4e10480b9162a1e345a5420981724c640158b1510d62ca465c8cbb1fb21d445d593db127a25044c5887723ca48547c78caf0fca317c1e285ad0cde04f420f934c817321ac58a93190f2200ac16986250cae02e4343894110ee225c06491dd18ba1d743248209093616ca169c6570f2202e40158773180e18941698687128221dc49e898b0cae02e4602875123ca4f347558bf70ef22ff424d911f04050b4e3128687127a2504451898b0eb221dc1698bbb0ea21ec475592151f1e2ecc4108ba5078a18ac86d4795980a3f645ca479180561dcc07f80070056195c35a878d17224f6c31293cd127a1de44c587ed16ce4f5c98d478da3f6064a35ac02b0cae2ce459b93db127a23c44c589a723ca2bb459585ad0cde2f3c35a86528f032e440c98b368ebb4774064878d18911d664c588a305a647945d6472b98ba064c602471d8c2e1b02384d3d71a151aa620586a88dcb064c65646a9880a2e5a34bc3ab17f119263a88755180d18563a8875519a117865e587bb199d16f6230825c8b671de41014575982a4f5c684456d85da388a0abc42b02ad14f632e882c883310643ca435f8ff60d7a110c45f04410b7e32682de8a77062491f44218c9a1082146c833051914861f786e4894b10bc4a6437f86fe4a5a251c02b0c95117627193d0873701b499a439184da11721bbc46d0d2d036e17680da863f0e6c9ef422188c2088218ec42723f10b7e324853c840f06e4103413f875604fa15cc4ad230d0ab62128427182908ce32c823284eb00ac598423387fe0ae2118c49b15ce18ac03a91ad1386183210dc4210ca5082e05d81930eb218fc3c042098eaa1eb2101c93d1ea625020ebd3cf00821f12015c86b10ae00aa08dc62b256100ae435802b05da1aa408d41c5802a1c749de411b805619f44358495081e117c6fd811b1152047c573402ba63200aa0adcb4b23ca2cea0accb0323ca2c4a08ac7010c19039e86e8a0a815f206c894407796ca4f5c588402b805601dc2d68209204e1fb43848e3913a901de015867d1bf621ac227845f08c2214c05780e720ca028c03b862b13e1039e39884710e562b9c31584490c32121436b8e6f0bbd02be0c180e7164a2c9c58f86250afe1d44343893d131648dc8f2921515d62c643f2923f027a024620f939680ef3bec99a82ad042900ae9e4802a80ab4d3c30c402b90d60bdc207867d005610bc1e18091022a01dc822918524aa02bc03286e123ae01543f6411582b201b408180af00ca04520acc1d704a904562b681b0812321ac17b840f00560f0c217867d0122056c04b80951bf6056408a8231054e0fbc4ad8e5a822b0bdc20783c3085e02540ac8097040607140ec849b022a203c1c7845106321d7208ac203022a00841388274838b095c15585bd0e4209fa0adc09102b600ac406820110d60bdc20783c3085e082c1c883ef038a026a105c86b081e19f44bc4203900e46fa0adc02b10d60f0c33e815b03af076406bc0d70fd9056e17b83c304ae10bc23881d6812321ac015867d0122056c17b849b04061c94119840f10a61fb415185bd0b661852101c2f7078618ac4d5415b8cfa00ac048820310d6056c8a881d785ee103c1e1842f10a6203439485bd0daa27d44ec415b8cfa00ac0488201040621ac17b840f078610bc10c81d903ae01944ad87910f060fd401083190a4206c2048c86b05ee00ac1e1825504ba07640eb815b0121045608a8807004209fc4594115a37e114408a415b87860bdc12e825503b2056c27e861282b73bf406bc8471c4e078a048c86b085e19f48be838f08a20e4c18c89f502b61d72015c09101ae248443582f7012248c40369255136a103c45f91851baa19f42d4820b020602c4435840f015e01948c2802b09460b7c18f876c81af086c06b42dfa30a019413f88412491086e490809084170bdc2079185139649da06bc091117e21ac17b867d0b521782048c8bf10d60bdc4cf80d71e760ddc118823f205a01c489986a10416025c0488573191a241427f8574841701c4435840f0cfa026c02080430362501c34c40d7933e035c45f886b0cfa06c46fd844f05ee103c10d84ff0a02082c29d82de8437126c04a89d1063a086c28191ad235e266412b40d78cfa16a44cf80d712be275a06bc86b0cfa267c45f84a509460bdc0d8809b01ae26ca4cfc86b117e278417b867d136d266693881a292bb3d440848eb2929f499496949278dba0d4a057c0af24aa0a9a490c98515cd185640386148f0710bc8eb461593ea1852197c32b065d07fe1368927238e07fc4d781b883bf0bb4913820503bd1dae03a91ae81830054060871d8e8a2572073c0e710d65184080833b04da215c218840f0cfa117c6fd83f5235e2b9c08dc86b05da036c19d8495081e10c4136867d1bf60fd489c9461020246bc71181b10f562024401811b013616a44cf46c98b5a271c94342ad88e21b22105c49b0c8e3234423928681cf082c073855d0cfa37ec91f81b0822b09fc15640e78e3a0454073867d03622b9c95393d88e3b045443584610cfa37ec0d886250b5a18ac337923f250e40bc28e8783272a26fc19446c98e56186636a901486db1dac44f836d05550d0e28685070db2488210dc49b13ad082e10d80e721ba082a10dc86b089e045407388570c56126c2868f3d08e2) (q (ReplayFast.packedGroup 6 0x262c49d91451c9e505c0a483d102b61c241df8ef9037a31e40ea813d220106f60468ea682b7195c9f188390aea1f9408b4143a7d606242078433000e056c13682ed11521e740a1849482b7215c32b84a30c36160433b8681128221dc48b8897127a262c21982d313ca056c62e8c27076a1ad42538bf318920bdc0de8161186a05348db41bd8786420c18a908082b7195c251861b0b0219dc340894110ee24f44c5893b11ce056c8d493e30ea206f450283d107a63e3c41a87b11d56480c11488890d9e1f9c4108c1d18320bdc1e188932106420448784e509fe13c483f86151d590b4e32b84a30c36160433b8681127e3d944a08877127a262c49d9145081e19f472794170292242c54180ed01e20f4420c8d331a16340453383b5057a0b4c9c68c79024a04a4098866f05ee0f0c0d1886504524204841847b12064ad483e4419a7c6479467f415ba3ca3092001c00310d501de189813d179e23441e084188007000c03b868910a6195c30d86770d0624f44c5931b10ae195c30d86770d06250443b893d131624ec8a2941707a203fc3c0815b107615fc3c683bf03863e3c59341c388660bc40e1415982b21d7430f400380ee21ac00380f710a6195c33b861b0d0624fc43a8f65128221dc49e898b127624a48a2931b282e0524115890b07a2215c3c080ff02b615fc9f18b59092a1fec7c783b525f617dc0bf87130e2e000a0accb9503262e8a03bc00702b21eec03b84810cae1f0a0f8c42903e101de003865710ae03dc30d86770d0624ec8a28077100e41bc06d83c50ad9201e30d86770d0624fc43a8f651276239c20a822b160a10a464d813f10020eac97d8889024a1f9438c830906a6075457e468d82fe3f547e980830d1a25923ddc1590cae001c3dd80f70f87186c5ad93d7160d1eee0ac868910a6186c32b885700ee195c33b861b0d0624f44c5878d160646a4589478d8c3619dc32b941727ae0f449f18b6682b319f40ac878d0eb228d416c478d8cae001c3c681590d12215c3dd81170fca214c32b861b0cee1a0c49e898b02b62c4479a8b12822f10dc20a831303120fd41378e77077e413408b935f114e01ec8e947bb82b21a244298415077e215c32b861b0cee1a0c49e831302b61eea35ac3bd0d691eee9b88ae882b719dc32b941704560f445a593e31691056632b800702b64fac43581df01ee03ac33b861b0d0624ec49e91451316242c42981588f2b0ed45a6415b8cae001c0ad878d81ee2cfc1158b0682b7195c00380f70c3619dc341893d1316214c0ac822b02b51ad649f8875128221dc38c916f1e7e4bea34bc8e711110d3e1f783e5069d1a2600380f68d0b049416941f1874e07c230ac97720f902e60a680b8862b139427884ff0d1a41fc83e8ead0bc6421205dc0bb062a2fda2f1c97725b6231220fc2f70d110b4e30d9192850332e40c98d32845710b4a0b420b8846109c61641ab884e08aa003c67d000e06da05cc08d074e05fa003c02b10ae001c05c8c4f17fe2c2c312858b0d0e24f44c593ef083d02e642b8007017206ac140858b0cf200ac00393db127645148fe820b067602e2140c00701720b4c31293d706762d7a105c20b25060a020d5c1ab0c4a19649eb833b1af516ce2d3918f27dd0a064298d7c84172ffc8fe8cc881df11847c240078cfa06dc2f18581000e00ac42b861510a6192407780c9041618942d987c30fc225cc46b8bf301061ec4140871103960862077c67d0056001c2f188530172215c30a85810cae18949ed893d1282262c43b833b0d2e1dcc32487bb180e3e3c3ca883517c61f941e290d321b619bc09e80ef232d18562c08c050192082c4298c5c8bc7001c33e81b70056215c588857f27b624f44c588532635001e33e81b70cf2195c00385810d0a250443b8897127a23c401580b90cfa215c2f18807017200ac00385e310ae0cec42986790cae1604342893b228a47f44a08877127a262c30a8cd11f1e1d749f18315106a1e3463183d1197a1f941e281a9028216b4337813d15ce4d322f1c8570cae19e42c0868506761782003c67d000e06dc2bf86790056195c42b880f27ed001e33e81b70cf2195c342893b228a47f44a08877005602e442b880f000e1d5405d885308722d9c7c78b2705e2178a003c8570056214c3b980ff000e1ad2407c93d1316214c3c0480781921d54299810f0f5a1444075877915c91f169cf8b728f77301c48f8bf68f232fe405d8c348bc324ec49e9145114647f42f0461f98ba187c603478d979651a45d7475d8c4a45e43ae8c050afe4c044d3475d9e6e102c8bc86250cae19e42d393d727c624f466293f9199d1d661df80da8e3b1fac8e545b38cae2474479913684131d544ac40b9817200ac1048cb3168621ac98c8d2512d24f6c49e898b27de214c69342098412196405c886b263206ac16988530af3162c319933b282639a2169c8531fe1082605c886b26321894104931f05a6107e4298c5085a74c7c0158bff189e09d62c5930127dd08265c1820910a62e12104c27527de264c48e85a7161506ae4298dc08173195c58a80b90aee15fc2c0820904f24c642bc8b490f0226244c99145123a2c4433c842d035606a434180eb02821c72104c0b90b0215fc435802b10ae2cda05ccb15263202e410482d30192082c69987551a66195c33e862527b64b0449e93cd01d6) (ReplayFast.packedGroup 6 0xdce0a683ab06db11848db436b824a10b433b85e50456052431a836b0b1e0e643fd8f452742474a003c0070c95045e08b8ba0850b31745898c070e6e2e8a003d3eb24da001a13ec461210108ce4c4899111da23541848e51050907a6054801a822f2e549f78ba280c307a442b8061181233fc13e8cfb0466340432c85a70b66505c49e8caf07a2262c41d874500c2045c335867d0a2e06c46fd8e0101ba49e213ec06119fe30242f282331a0216cc2518cae8467214c0f4c061181233dc213867904663404427806119ee18941dd8cff0c6e2cea030c86b10ae02ec9f581e913ce0db433c8189081a19f43128bcf027a02d493680610292107c1ed8313077e129481f844522e209843f287f1039609f431a8659169634cc2c593db12760dcc0f1427d8cf21a0ca0b893d07a2234c4c5883904fa32ea20fc1490c4a10a21edcd0b196216cc684436d982e2c0460a875917e907a633e81b103d2380406e841f08c20db20f4ce590312103433e87f514ae19c41ed8bcf027a1d6c227845f0a8e3e342a680d506a2382c6e885df03d2008431884a10e420254284441f878a037420f46ad8d5a3f5a3aec5170aa11d6631282748e9f095c85e92ba87530ea481a474b8b86470a3a4c14d100217ca3a1c5bb014a40fa0eec1dd20391cde2c5919125951cae2448dec8e13128c59546e583061202311c62320d51b3e3f5882912f625f4494898b0e950c96202882f06491b2e28b866b23aa496c9da46b5884e19849e9468d8d4a1a32358c6a311951a96352894b08f51a9626084cd099e3b1a34cc24f079d1a5e76a8e4d09763b2a346d3ab1da51a2603e815e839b300c0e68c22804b4c0c0128f7702e23a22340c7670fe63fba32bc86712ea1fba321c6cb0fdd190626b9220839b07345f7461f8c3a217230ac8b124dd06461dd81908bdf23d4320932c84e309c43a144519c8223b215fc261057e11422f0c2a31099144e1848dfc84d3144c3bd874904d21cda0dfc1bf038223b22eec40912d516f62bd87170f51160633185dc8aff102c4b145798cc245022bac1a1109915b618983528a6f10743b386d71089129e2b282f288f743dc88b84c91da911ae3cd870f0ac20b8a220c26d086a1d3a111d38126f6088a20cd16b13a50e463f583b321150a1e3f6880d0a6d0a0634c83ef124d09260a08229901a27ba105c7e513f5080e0c4841b115105661c887ab037102ee435800390a619f40db81170cfa001c03080bb00064fac0c782030386186c10581c30c364f140ac893b127e0f144738f6510ea20041d5824925f605fc0f78711010616f2101c1c30c3635f461686590456169c1438d03127a03ac4c5885728c2080a105c63505024cea101cd7d17964fbc6644117822e214c1054117800e192c05d8003022d056630d93d7278a2c2c5f58159127d045e30d811704063d7c114420b800602ec003887d0832186c0e1820b1a6e307c214c2810c6a4f5a105c42904163c4c92b8c2d11ea0c2c34b442998723d7c6b444199aee312c6a98d95028e19e41fc831c83bf19e43bf41c3829a052461641179a6e307ca0e8d58817721ac0ef93eb00ee077c9f5841703124d1498c83bf000602ec08b8c51189e4cec9e2893d13164fbc5ff852105ee07542204117a632000c9f581df077e02ec2148117127645142a4842d0cee062420b93450832070c29044199a4e34942d98cb2822f045c3ac87e5083110a630d93c50d0e19644e08ff0883324ec49e9145131615241e8842d12de20e469341df90d6214c0ef4315a7262b640af41df800e000c9f5831503be19f443141df8012077c32c8dc12676052431a861b0cee3fc42bc858b12de1a1c24a893b06e71fec8aa41dfa78a24fc7b2893d131624ec8a2861b0cee080c0a494170456242c1e880eb03be349c5c281bd19420d2e1e181c283bf20ec2968d5703be33e218ac003000e215c1a583150cb24cec9998f131ab10c569e2893b228a0c54101852d2746350a1a5cdbb1b2a312c3dc8d528407080c60f431598a24e8c6cd42d3885a4a22140c42b1002163a114c52d1af9080e2968c5082b705340a48c2882b33d9405c414387460922001c0030876195c00384810c3619dca1686828177001c0044003800619f40db885310ae195c00380090c36160433b8681127a262c0a1815b0e56056432486570c36160433b8681128221dc49e88f1127624a421987ad0ef221343fd80bb180e032429982030c86123c2f740bb8c92195c30d85810cee1a0449e898b1276239c05d883b106a0f441e987e511120dcc3c8415b8cae186c2c086770d0224fc7b2893d1316234c49d91451c9e505c0a48a8307b20f440ad845f04520a0c9f18cd1037a070c6364229927e3d944a08897127a262c49d91450bc2070c11487890dc908a60de8c6a82b70a0414193e31975050e42981430d62050c00393eb10ae195c251861b0b0219dc340840f0866056c1148c5d0d6a2fcc17b83c51f72058461a814d075646da114d3eb000e215c0a186570946186c2c086770d02250443b893d131608a43a888350fca045c21993cd0f621de4426845f08c211ac352876d1042421a114c1890cae128c30d85810cee1a0449f8f65027a2f3c11481610032053405c83ab132e0bdc1e2868c8453103c18983bf06963be20adc1890cae128c30d85810cee1a0449f8f65127a))) (q (ReplayFast.packedGroup 6 0x12a2115d0b91c3908962b385c483ff15ec86c40af83fe02bc40d90e3103a44d20ffc7e51272206c895882321c907f634686a503fa11ec26290fe83fb13449c541df8cde19120e6cead2102042c78541c582123d320c2c003039904b600185411cf50076001801c824f000c3fc40f38c3a3d1a06cc7530ea2335206ac67b1329034617883c31cc5030e2e789f1005102ee99b8b06810b10540ea87c70ebe3bfa015c4950f3a0fa2003c80d0235000e4358007000600aa030c2ed081e12543ce80851c7e071409988a88057214c05d802b000e215c03080c30cb2034424a875917ee19e42d38625127624fc9eb91451eca32f41a5880d18c200240a481bc81a300ac42b80610186196405d8007184a189433c85a727ae24ec49f8d3d228a3d941a58c83037a052419d8008818702ec00388571aca309c663858b27b619e449d8941228a1adc1ef8c85069634fa030c0bb16ae2c0c59585b316b100ae429802b000e000e0428002805700ac00493c9000500ae030802b0b16163c030802b0b16186c343893f10ea3d944a08917127645142f28321000e030c2c283b50d6e13645f98c4901a2058461a814d06d9034617883c303f64204133908281870ed448580eb029219dc2f280070cfa0db40b0834b25ce0b9a015c06127d606240018007018600ac29685770ce6062406880d481870184061858f1625030e2c78679000e10cc31293db1276250449f914510ee21d41ef8b6706962c9c38c854680c34fac00388570186018400480d90cf2125419d87fb0596006206cc1fd18b9018600186730312001c42b861b00c24f1434386230cb215dc6da80d18b0e1e749a580d90f15018642b80610292186c33b8007127624fc3bf91451eca0d2c15e81fd1959030e19e8b90816f0cec3ef408584da0bb4207843328c212543ce81011c7e2e4c0ff8de3044a484c3b4943080c314b462e400790a6001a015c1830011001e0158061000e000c42b81df0cb208ac1a68c250c4a162c13a868717ee250449f84a310ee3d9433b9203010a02dc70080dd024a326c60c86750536307205bc6250b161a1c49e88a3140a19645cb86a901a219fc0c283590e9a1d1c3f3812d024e02dc0614085810a03cc413422b83be2c0c5ab822b0b661c220efcd6516b20e24613402b83be215c142802b0a5a0022142c02b001217e430d800308020a142c586871276250449f9145122e3d9443a861117460ed426c8675189118462fc9165178a0ed43428e00850b2f84699828518b9100601580090bf22c4c5a58afb050b10b470083b5024a3c020efc1df050a07f60c480030a5a07f219ec33d16210a160ef800310ae0a14308858b0006062431283b527b624ec4a0893f228a245c7b28875080232ec60b86b707be31e468583c304fa165c68f84d903f910062c593db127645140019165180e145c19f84010b164f6c49d914522ca24fc43a8f651282245c49e88d3076a189426c8c490b0e1d7405a911489b3023c4c6871709b2187a308c85700060a140ef8411031210cc59c8b13169610040c38679085a189428b861127b61a0c2bb80d50c7238bc2c387451f1a02d41fa830922a518460018517127645142a4833f8a76192a142ccf51a6631745c886791cd21d9c31291450ef224ec31186870a2e36d42bb8e3c83bf215c19f81df050a162c2c7d1fb23c90a1679b8aed0b662ba20efc1df0b1618949ed9427050a24ec9338bc483bf2c4c0ef8afa867f215c19f849f0b1e1de494687fb0c21163e79b8bbb17421d9c5e1449f9e6e2be219fccf517c231745c88679067d0a6e28b87170cd60a6c3d887790e8a2e4c24f858f0aa908ae5818b590cb208aa1f4c13307d11dfe49d893d228a228c5418bcb2596333a3bdc70307251d9e8b280f5085a18523adc06f02bd1d26177917e8e871f8c10b4737982a305ca108c0e8e430ffc81e46e98c421d221ebc7eb07ad1a9630b86a48a3319ac28c444183161102364c06119f9001e19080068d73106c6e642318b5a08c20ffc2eb03fd19c633788688c8b18ac364413387de04ca31bd2a70c89163e24482168b0b2fdc2968c068767060c2d442f587660bd2232c52f08c915464f688948a8f0ecc3d78f3f105514660c585b1269512962d6939a894349b432541fd8306192a06ac58b0b0a2df205dc0bb0cfa06c41908007036e10c46fd845f08c22f3c06a8e590f3a470c2d8801b03ce07f429044298a2e24c2111d38104464dec77593fc883f12e488943db92ba42821b9c0451d310ce63fb83391bc90dae7fc8020861b1c84392802085cf125480c82e6826f04dc00d427384e64e9208bcf7d1d2d001e003886b00c2186c2068117085a052411586350b1e1fec186842f06260efc1b5917120921fc40f1430d822e215c30d842d0a92451449d868704561964429841f1b12162c5b3411790ae0f6c32c93c506e60c4c206893d077e1ae405d843310a6262c4a088970852045c189865903122f3c71493450a3202d43f28f8d2752301457f830d0aa22ff21b9c5e502c20dcc214c0bb13ce4faa1b9c659278a24f44c5842906e62fe2214d3ef06e630ca1edc853017619f41ed842913ce06c2214c85318ba186c1428853077e0c4c219840d03122f3c09e8e29268a146405a917116261fc44b3858b0fc24b040f1808301d61d0c374846100490f6e2f28161186a) (q (ReplayFast.packedGroup 6 0xe74185843310a61ebc4178405025e23b415a826109b211848ad412f8436128c42987af025e11ec1908989123e0bd415e412f8946086c097812d08020e7418588531c261eba251c4a309b2086c352812d0802108c92b88f511ce1c247938bbc89471a94384821b025a0c7c200421b84360a6a228c26308a1108628f888708410af632e87f4825b24dc352885304360a6c22f812c84370074114412d864204b43d78f3708f61fac1da83210c7217542e7843b0f5e06242518621050e0a32096c43b05360ed43d7845908c23cdc23d81890cde1c2411482bd03460bd410d80b50fde162c32e891f131226448a288971052242c14687ed0b5a194c2ad85690c8a04b47ae482981d603d48ac84d889471ebc14d87eb076a128c31cc4612115128e14d83b50b9e0e26230908285eb0a6c43182290e1210cc1da81890f5e060c004867b0292188436787fb109a12543bc84d901ea10b47278f01115e049446d8e0124de18e215ec22910c6007414d83b508be40ea10dc229003a0a6c092812f08f619bca0487af10c6086c3f58411113a068c46988e3131602d417a891f0c72197470084a2843708a400e829b025e11ec0c4866f0f5e218c21d84330e120e2415e81410292051c14684010b5a086a1c4c7af053604bc23d81890cde049430b86270c420e2414686710b5a20a442643ef87de2efa177c2ef23451a5e1298730883f1a5c422841f109e3b32420c841038635da45fcf872015169e2d3868c877b0ed41de8624916742cc3d190b491633cdc60e45a78cfa1d4c14d458f8cca4d2a065c5a70f52032c2c745a7819203142d3465f8e024a02028c0510cbd229e37a9372912b18a430740bd930602f47bb81731f25014673f80512299224e33191c490d7430486384b31d7521a62be85890fe919b620d8dbe8a6f0cf43f583de818f031c06485ee85f319b429b42a7832e4efc17c4281882a0aac14082a690cf0f0482c4865920e188a157d225055d21762138f830a9120167e988051d75213e42284b71db9211634b841f099a12d4767441f89a2133c20f480b83420e3a34bc6971c9a134c25e910c8adb10542b645578aae43322bac4370ae90fae1f083ea8f731ee44058e55285521060e18147189520b641683b7074e35a2416cc930746322a413c2bb0c451ee640587b9098a12b476747b99d8e12e487844a38f72366414d84a310be37040d68f3717ad1fd625187b910b236620d5c67b03551ee625188511b820ffc3dc8db91c56313a3dcd30f17ae128c62787b91a4a21441dd8dc1125a23d4473833b092a35ec3fd8147177a0c74105829a8f7308a4251930f17ae313c07a86290cd2062407d82871af5127e1fe8e2a84532c4411487b901ee127c7898b708f73209c5b8849f84521fd45c887b9035a127a413c7b90fea2e4411483ad104e2d9440689ef02821fe2413c2290fea2e441d681470ff31fac18e47f590a21ee2114c8270fca0a6c3dc882d15f206b45b883bb04520c743fa8b90863b0ffc496831d0ff223da114c7b90282051c0a48b65045203da416c7b9261e21645b84827905a209c5b8482d8f7221445c8829b0f720ffc9878af91c5627ec07b48299432194a413c8590f7117e62138e2d165d17be2fc924510b22ec218fc14722ba17bc18f481b9e6e0074364480f8d42410a403c66527e5185621680f50c2a393a08bc807022e05ec0bc8e86900f3a4c7ea81771ef119265da875317b108263248bff0ea63142032cbbb04122f5a01bc03700ca1a561f983e7002a1d1434a42cb88be3ab20ffc1ff10a6151a0ffc8570f721f9c342839d0d6e051c202830b08561fac0ff81250666409471288e083ff1a143f586b7080a07fc94687fb177a0b2c47487f98c663e920ffc8330d0a3d7c00485ad031219bc32984050ef2145c32287a903fe0d2a3dfc7b90a8e1d443d4477f8a7a1efc8d446838efe1d3479b83e8824f0eec1da81270d0519fe0a4861a8b2b13643a8854088af13142ca429b984a0a6c42c867e8007000c22b47f3800648b22cac0030b291aae00186aa8eaf000c3ab47ef8006365a3f3c00316c51f860018b468fbf000c65b47c78006304a3e1c0031a611eee0018a628f73000c5c647af800637223d5c00315811ea60018b808b27000c2c9479b8006341a3c8c0031a751e360018d788f13000c6b847818006361a3bfc003173d1d9e0018c4c8eb3000c618474d8006308a384c00318b11ade0018b0e8d53000c6c746a580063682346c00319851a1e0018d548d0b000c5aa46838006351a33fc0031ac119f60018d628cf3000c59a467780063332339c003180519660018ce68c73000c678462580063202311c00318e9187e0018c688c37000c5f74611800632aa2fcc003177116ce0018bd08b4f000c5ea458f80062bda2c6c003193d162e0018ca88b0b000c5914567800616322a3c003171d15060018d228a5b000c5e044d9800634ba251c0031b7911ee0018bde8803000c6c243e98006316a1efc0031b650e260018db0869b000c6d2434b80062de219ec0031a990bc60018d1a85db000c66f42e7800635840d6829b800635242138d6116ae21446b283ff077638ac4968d5d11ea23dc47c86290cc617f48a28f65178e06241438d3d028e06944c680eb01ea353c67f859d0f3a3bf2142c62f0bbd09d64048f6084870f84121426780e6) (ReplayFast.packedGroup 6 0x4f52087c669016a0e2c3bf8511118e15bc997857081ab2144042945d04da19a4153866d0872382a053c8510026362c6c98c37010a517420d866901d6040401493d5016a0e2c0538d4108723972053d1a90efe26242889145118e242c00440858026362c2c18d9319a60324204819321b226443bc88971236043c29e80eb0a221a4c2b8403590a206b40098d8b0ea2364a009d245126e021401a8425014e0eec22388f7002603540aa4013814e0eec22388f5228a06240428035084a10ec9d1848100262df40e4818316e9004e1dd844711ea45142128013126d035662480d513ce06ca06ac0a71892086c5fe4035806a303449b803501aa214468f40d5814e00d417889370b22145c47a88f7228a3e2c9d1833f01a9029e49b885503160ffc21d80a7031204a41dd8c47283e1b920c5c93703160992053c035126e029c49b8855010a03540948937113236d2094c18b188e24dc42a8129006a06a43fa418b90aa24da094c937016f215411440a790aa347201ac035126e16640c74035814e109c01a8191025202dc2bc80d4816f064421d80b70902501405340b7816e063a094c191126e215401a80a7084e08a472393d328a605040c5863311ea45144f791fd101a04a20c8c937037e063c053803507f610ec0c88e2b016e12020c8c18f126e00d4053842707f603543ce8667228203ac3199148831f24dc42a818f032209964288db48323063c0538937032209ac0dfc85116f906460c7893710a236a20c7c93710aa00d4053818f0cba1fd4723818b028e0cec094418f926e21540538427006a4f4c1148aab0fe9029e01a893710aa311c21c83fb161202146248753137603542c888f511ee24a4469898b1c2220ec90b8c1d0c6618d43f2826313f604a43748c42810b214449b4035926e021442a803510a2338a01acce117fa24dc4198035014d02160c7893710aa214404280d504060c2413282751b6a06440df87f4832310ec0c48e01024a06443724275926e214413a86cd04d636a213ac42704060c2421d83ff088623d48a288e7092a4e8c3fd848107760cec7fe812884cb311c62483ff0b2223dc471898b2842310470080dd024a0eec5e790e8810b24dc21c885110aa09b40c78265188e31247ec8c4104ea105417a8be905d626d40ea808522d21a546e842f584ca24dc4288c49031e21546238fd918823ecc4d842759892198445c8c1c84cb063c21d8265093e1202132c93710a209948d988f7114617f4781827510a209b46d486650f3a12543338803128e10a2132c937092a0cec3fd8129285e23d447b88e70bfa2ef46a8418f961224dc17a8851031e215421380a716fa0ffc2218203061224dc4288b7d10aa08a447b88e3131650845ba8e0101ba04941dd8bcf169e1fac13240a799c2338ca2988f511ee262ca1080a685eb24dc42880d507fa0bd447b924716110bd606a8b7d126e21544c58937045250847c58b7483c30f040f042f1968209ac68b42e7803a0d2a162c5a9076a160c13e428387620e9c69a426b8f3e06a421d826b036e109c71880d5039210ec42883bb088e23d447b914511ce234c2a484810676125409487fb028e0d9c1ee830907a60a0c1018ce284d704b44288db5037f19743c9829b025a109c21d83bb280a405c24080d50cd22f3c09e8629094906a621389e301aa06a409688511b6a19743c98aa9280a0b9c3f289fb0c9506a621d81b70b06109c0e488511a3e0eec07a89dd088e03ec6f7867b11ea04a43259145034a05040b886930d2219447b341559892072462041518cf6052431083b50d9d03562d9924510b22f32009c0f5034a05044f787fb101a004c09440a7a28a2ecc66d93a3094100d635a842707fe07242218fb319b5002e330867b084e061c1ff882f0bf207242218e7520722aa447a88f70e8e45140df88a303520d640aa8151014e00d4005840710e221b406a826b0a2a21bc46787d9064e0c42131c1890626105c6fb8bce8437262c3a9924f0c76234c1ff842504c6442419280b5179e30720d9c425183a22c4440821b1735062e21d9405090104a60948d6710b21e22094c1b3031635d41ff8c2b02522f240c48e2b030635ba0d9c18b1aea35b40d98d7310aa1e220d9c1c9084e30aa0c5c8510f1104a68d98fb30f1103c69f2848c81db3d041bc89f301da0de403d8f4101e24a3c8d6815d024210e472e818b003e09d4939822f025206cc17d841705e904a60d7854f0b1e038a078c37908660f146e582751ded03b622f83790791026604c80a300e61412065c857025900ee42b812d064203b40658461087620cc3e3803b04260f2c07840ed90ae1f8419084050fd60ed440d852d01da1f7c22f812d08c220cc84581290e2e0bc433a8595051b124c8434129906604b4230896b210a150433a873281e304b441983210c461c64162839081db215c09683b508c21fac419832110ca0f0c1cf403b8f861f8400e86c90fd6101440d852d03121eec3cd8f5f051a00ec41e81830a8100ee0a3830b08560ed44c4898f228a239c47281a5177a0d94198833301e203b43ff81f5007604a4237439f84f21d4c89e41ff83fe06c219cc45f210909f622f827c85eb1fc419c42bd827e144c444421b8b322bc2065c79b073e1b22063c0c701961962097c42b030e23b4130915a825b04b42008709028e10ac0c384a30436))))) (q (q (q (ReplayFast.packedGroup 6 0x652031c063114d0a6642880768523018c45388c312c20aec37a87350f090a26035834703f109d61db83ad074631ea139c4c1000506a60d48804845f420484387a7210908b63ab9086845718a409740e5a16217a42f38fce818f140434b40b39f8642c42f5909e816309b4207843107e9023e047800280a7000c06380e50ee61d5c2d488691e3d00861398f3b016209d4029846d04561374116870f00fe0ddc37380b3053215c4326873b00420c6c28f801b045e08441c382fd052207b2117c31b0dce014c3f18ff90bae07b49e08385052102ce13a80610dce014c331846d0456137c9f4822f0e1e0ddc0598021108e15943ee80ae816702cc029846d04561ce43ae40b384ea018437380530cc611b411584df04e63cec05893e9045e1c3c03f837705121d0439f92d923ce16c400d80b3015e0a841c0819d01c90a2601085af26dd09ce058827500a611b411584dd0dce09cc15a806084e71b9c029846d0456137413a80b1054e09cc26f837705120a9435342898162182413a80610dce014c331846d045a02c415393e9045e1c3c03f801b0b62194c39d802105120f849b4831703da06bc09a86b8851346ac17287cf07ca0c5a139c46d00fe1534139806100360a242db83350ccd0a9e13a80610dce014c1bb846d045a08ac13a80b1054e137415ac663094d0a9e26e82998fa608a4111d251056a22ca058c05308da088c153805308da08ac26f93e9045e1b9c3879445022e014c2368223053211b403f801b112202c48e2422384ea198c0304117822e088a15ad2510f4a1e9c85b41c5a1020714756427580a611b411584df27d208bc373870f288a08b41bb82b504ea0b14225427584ea014c236822b09be4fa411786e70e1e51141168ead210605c47df4275856a014c236822b09ba137c9f4822f0dce1c3ca22822d06ee09d41ed817902f63a240ff82c5832e39bc23f896501c909d613a82b580a611b411584dd09be4fa411786e70e1e5114116820d24f6112a153c5c1204109d6029846d0456137c9f4822f0dce1c3ca22807f04ea02a400d924b033e00a41534117837e045a13ac07f00a602a400d846d0456137c9f4822f0dce1c3ca22854b04ea0a9e0df8117053304848104275815211fc14e41879bd2061c7428ee684d70eec3ca426587762daa122c06b068d05460018787079e028c0a842338c420eec0bf4223822e086e75e816d02e23a2a0ffc9a902f64dda0d4c1a902f64dd20f8d38903e205b40bb8e9483fb1c3c38180f283e33e8c7bd81711d19079e0fe850f0005072e2bd8002839316c44e792a0837f05ac0b9816f1d1d06ce79587d10e5106a676981731d290656129869e832301cc2ac88930951021e2b387f3124a0004043403b80761f0a0c7c1830d0d062e2139410830f04240838e8082a321ac75c8eb7097242fa097c50d083e000a079c5090f72000a048c223000501de00e8061836e018404881b10312105c9a28261077e0c4c5e7813d00ee38a429080b5088a151c3f2885703aa072c07986790812427206dd4492841032e2fb863d0be902460db845f10ae1adc23080cb0fc25024079812d01b60242079c12d0a8e01840d887530f7e279c33c409180c206c45e780b50fce051ca048547012222ac45688d311d603cc3d489e70cf2102488440f3a812151c3f38061036219740c989db106a19e41e987e51c1a07c42a18584812304f40c492dd23fa192c19f8633030620d43f2809081b706c40308bcf016a19bc09e812d28121f9c0c489891322451448d92dd23fa192c31f863303061ea43df85350a6611cc2bd92d30005032e0d8806108c22f3c05a813d0fce0eac42b812d0d6e10ac0c384332812151c417841701b619e420487530196262411983dd025d032e3ce81b100c204f45e794090a8e276c41b87a90fca396428c834f03cd01860db80cb0d6e061c0ff842f0d0a214c2a3882f080a018433c89071c221d4c2c2898913220f0c46c887701e603dc0a887fb092a21343f08779085a1142079c1b10cde06240c187ed050e1ea43bc862b0b7a000a030c1b1254e01843258421067d01864298547076a1adc2f280610fc210b42a487eb036222ac456898b10ea46a407987a90cea000a0aac02922bd04a6227845907e9004e33586610816228c4c5857f032a48dc32690508007004c00181ae81c31d7c1aa401390b2004a01ac0e12399004e0d88003802606b4009803506960554429801d025214dc00183b507be1184096839f05da422c70081890e95055642b80128253117c00940859c221fac4bf401380261aa401a85991136334c0c4858f0b5630dc5b48245010a18840878d0d01ea185479f91da821f145c2cc879d092a0e842b881010c0d02162508035821e004c042803506d1043e0d68085806a04b400988570d5100d601a82e7006a0cf4042834a81ab0c2c0a382b4810b00d41a680130d521e7c1624035835a004c61b8013010a34344288d931b1604a48ee8cd30b0600d4334879f031203d41ea87790d221a4c08790790b8e055496a80d51da6428487a808d05321aba0aad1191dae18840b880091fbe1fb44c2412980262da2042c013010a2da2087cf690d223d9c06ac6210012029e2d69224810b2144042826d0d26029c06a879d0ae601fc21c82e881ab029c34988510026362c6c98085083603546a0810f0c6e) (q (ReplayFast.packedGroup 6 0x400c36286ed000240241d3808112a23e0447f921123da0ddc1ab814d0bca059c7d440358002402401a90050622402c178900310920bf4044859b0002402401a900505fa0224188900b007a0654800403d8002402401a90050622402c17890030db245f480982fd0112011c4a28fed0df601ac1ae803d23da07e4109809d058e0c8c799403d8002402401a90050622402c17890030db245f480985e705fa022402389451fda1bec1224035806a02242ac8e1700b200048048599007a400c1a6900b1126096a01ec047007901660398e1700d212a40c18059201600d404487cb0b510166039800100b24022034c07300024024380900b00b30d349029002807b12343508190806b00048048e1704e60b1480181cf201500ce00086212011000604f800109fe3a6c272900509e2400c01e900b0066027c00084ff1d3600f480584f1118a400a019c6ed0d3900be0cb803480031a440179003013e000480284ed1d3600cc01e900b0d8a0164043895280b301640348001200a00f4805802f20061b14044809f0ad63e1c80786eb074d0166034802f2006027c000900509da3a6c019803d20161b140448f33046e0162043d19501d101a604f8001200a13b474d8089007a402c70b82131cf2089c800806908023cca034d36d06f6409c21a8089041e0b547c3812d0fa611544218468800300bc8018089007a123c0798105000a0004034839b1de901a6000803d2016149c034820f1f0e021a034c03d20164bcc48192110dda027c7f6806b06d1000601e900b0dda027c109806102aa05ac4a9919506d24bcc77a82131c2e0004034806b0572481c7d48fed201a148c956929b08360a4c85d816082d7084c01e900b0dda1b1404f83a7117e0da4034806b1f523fb411d82db2002084479841558dda1b144878913232a255c1d38583070d0416315809e818f1bb41b3402f813e13e474d802f200205d4082402f813e13e474d84df200a022401e900b0b9a172c7c09011005e05a43618fa902aa117c06341559d36017c80586ed04260964196894306f23ccc180900e818f00f48059329018d027e01e900b1c2e027c74d831b069e0b948029003011216e42ac91d8813f055404f90010c524dfa0aacfff007a402c04483310612400c80285cb121a4044063c8132025027e01e900b013e022419893b0813f027c01e900b02aa400c17a80c720090556a1d8fa9073200f41f2807104ae3bb2063c399007a01cc2af900f07ca3ea4439856108d61c3c79982151fda095c413409f8732031c01e900b06620c248019005008e01cc04f82570c521f5201ec03d200a086c74d850302aa05ac04482ed2006011c3149331000905ae347815584363a6c281803d200a0e4480182ed01120d7c10d8e9b0a0600f4802839120060bb4044900105123e040b58fa900de4b0c90581b1001e19bc0aa428984363a6c28186310bca00f48028e170eca0fc40528fed1f5215742ad835b1e66403c15d828887e3086c74d850310fd0e4610d8e9b0a0618c470b86ba86bf094c776421b8436022427e835f011e01821afc0c704371a4401e90050616086c27b90030066017c09680610b060d7c1b48365921e46541c2435f8dee1bcc7fd42e380ee0ef498b9000843700f4802830b09ee400c3cf872704363ccc1718935122223bc1b285250f824032171c6f30df6403c1078fec84371e7c185805f0212086c1c8900d12461ecc908900f0de60da2063c68f011100f6348870123e213ac70b80c707f600f4799835f04b6073c03985fb07e21edc97182e328790fc61af83fb20261c0427584790d2e404440b900086bf031c04491f11f5213ac1f8403d818e02248f88fa909d60fc427587631c2e060c70b81cf20060fec80984eb0ad6403c3788079018e0224380835f25321cbc95e90110d7e1b547c087d7201a00f439a85250f5615421afc4eb23e23ea4129900102d6515c7c042e3a01e404c7d480eb080e094c11f835f07263fb417182bb0f35101e0448e9b0803042403043fb89d617fc31843f19d360ccc0b49003020b17347c040c78f96158479991f11f5213ac2d480610a2e0414063807320020f969b58e7c820b385c74d81051dea15142e292e086eb0dd4993420b84162ffa1efc7130ffa20aa105c65910a219642c888f5228a4e8c67283bb11ee33a433185fd0c5217bc0c482871992051c153831d041632fa1cbc39707be43242f690de87bf17a42ab41bd8c4206f21eec1cb056a1ec210bd447042d0dae09785cb01e506860d0836a87ab4c141b443cb91de0d9213fc41d04fe268a1e2c65d0e410efe882827322510ede849909b05e242aa1d8d09106224232049c4ab01250e9e255871e872312ac2c94387895611d21c2c4ab08ed0dde255849686d312ac8984367895612421b2c4ab0acd000e264800286b31c6c001434f8996000a1a6c4c700050d2e2be8002868f189c001433d8b12000a199c4c500050cc62618002864f133c00143258c3a000a18dc4bf00050c5e25e8002862312ec001430b8972000a184c4b700050bf625a800285f712cc00142f58962000a178c4af00050bb6256800285cf134c00142e589a2000a162c4cd00050ad638b800280570fc40154087896e021a153c3af0ff10a9621b880a854306843a142898df60a2210dc03308ad04ce1f88132837f06fc10d41958a02) (ReplayFast.packedGroup 6 0x1b6436a872304260224013812721a6392c8609081047a094411c91f11d7641b47e981691f3e016c86a82911eba1724031405b908e1e7486b830304f20d8a013c2110dae016c12890a900b6094401388530db608440448723025a00b436a86d70e4a06441a8832f0b4e19f420782a90ea218c41f9818e8323094401686d90daa1c8c2e493f30eae1864224802e80b71b6c108802d0db21c9402d8e4b1d7609148f88fd302d23e7c0c8846104a9064621987d50bfe172446f884c80b71b6c10886d903ba1c9436b81911db2016c8f8816f1fc1064636d82110112084c2e888bb1212118436d821101120cac01388530e4604b401686d90daa1afc0c88751047608dc2248e570d0e24bc8e14191832219f2013c6db0422022430b802d0db21b5436b87250d42084c86990f9224600fc2e888b52422009c76b82fb02de073a013c23f20ee3fdc0ca8817004e443a141c52b04f6082a12bd0c1219e000c75d423da102430486382510479091686090c7047b0bec75d4191805a1a8c3508127075610340c8878084771c8c096802d0d461a843a987eb0d1a049c1d5840d032219da11bc03f08f9086e83e907f05e2420a0dac725076618c20cac06b093100d601a90f51d860c5c8764035806a000c17d910a806b3b2c1788ed2805b093c12982110db21c940ca908f006a38ec8508eb1043647c47e281691f3206d40ca824f04221b641298725006a428471d908f0436084c36d80010dae42a475891f11f8a05a47cc86bf0daa08f483085c900c63d3c85281dd005a429a0dac5650149065622f8723036a1a3c12782530db21c8c39281950d2606d643184d70369086e75882fb212d009e486802684231c9439182110436089e3fa834b04510896348909084371b5436c85770e460844403812c842b1a44856420b84163352108c21b0e4a0cf436c86d50dae018410a885903960cf4030857704222c2c03094051cfe120210ac725067a01842bb821484371c9419e80610e4a072c19e8577042a21445c242158db21b544034211900e2daa0fcce6505ca39aa0fac1f903ea0ccc1988ebe83f3430475d834f21a107d675b82e52185016e02d91111db20bec87d41e5a6da460c30741dd81124a5401f8ec280b7016c879830b1d91016e199805a80cb01942f787550c91073e88c910f0c023f7a0ddc7b70e61065601a909121420ccc759416d8c8e05b20c8c31303ba06820b6d24d0c1905ae15a83251055059e192808f02fd058e1cf812c82bb117c1cf41558ea20a34845410580c2007434140e98d2604ba056c7eb075e502c223409f876e0ec417a834d21310276335846681331b1401c80e8812704847a440818cc6253c8a6406986e60262033c197022d018e112876280bf0a0c643839d18f9017638383e105dd016e76882ed1db1011e023932f2795011e93f80ad0add00ee01d86c8806b00d419382731d5d00d67588003211d00ce1068060805b06ec37a80630e6a230446487e91dd100060009009000a3a6c01682e7064e0c5c001900b0112401480187010f964a12016c0051d360004804817702e205ec7c08fa9200200b480280332026206440a88832016404448a8ff508be0d144648fed13d20f3c1ab821323d900ce01680051d36000480481771f0200cc80580670a1500ce0028e9b000240240bd900102e23ea40bb8f81006640441a286bc8067011c01690050066000480480051d3605c47d4817b20023fd47f686fb06ee2454464890f232a0df40bb8f811116400c22f84f3079a02241098847201e413c0318ef5066e3cca016c0012012001474d81711f5205dc7c0811902f6400401690130c160df40b1402d800a3a6c70b80012012011c0bb8f8102e23ea40bd900100fa00d477a802d10322054805901109c2139c22f8345200602241e785270216084c1c2922f0125011e0028e9b0002016c02e8fa91fda011c0769000808f001474d805d1fda017c802870f00b63ea400090091046207480891e3202500d608c80491cde006c055837502b900160348047006a001427d900b0002402440f88192022404c2eb837d1f0205b47d44069806a00142719005000240240408f8102da3ea427d900b0dda01a448a88c9008e03b47f6806b1032117c80983cd108e084c80781f500c60acc4c28f32810300d400284fb201600048048067903e175c8084047806a001427d900b0002011c8044005807a022401a80012012400c00284ef20162094362881f1032400480890131f624a2c7d48fed0dde05b47c0834527da403429287a700ce084c1d383cb12a9019e0009009006a0014277900b103e404440c9013104a40047d88fa902da4c947c04005a00a000401a803d0a0a001400090090dee1bcc37d9013201e3fb411f928b2002208c0f29010800b40140029003007a022477a8527007200d41b28068800b000401a803d0a0a40148048041000a3ea49ec8553047e40044478fec800b40140348915119200f40008067266a0e6c4f8800480cf000401a803d0a0a084c2a9823f2002019c7f6406980660d9c01a405980e64cd201ec001201200d4280900b007a011e4129000807b1a4c01a8501201613d480184e9200a1bb4000900905c6084c11d8fed00d62064809803d06d2207c4879011232a211c480900f1f021e841a293ed201900f601a84e9200a01ac280900b09ea))) (q (ReplayFast.packedGroup 6 0x167c2cb8773045906161e18f9909fa086412e81ed03f61ac485d417b9e9a05d479441739e36260492981fb0a2e165c95c825482db1184047836d02ea3ddc0b985cf09fa3f344108fc882bb06b40ab801d02c21aac0a7c16906d900be22f815d05ee023c041802f09e2139427e825f04ba053c842907d0bc641fa0a7c1ad00ee05d40b7814f02d30ed41d58790829f104417b81d9254e19bc0c48201029e04d492183810f06078a0a7c18903463ddc14790ba805f0bdc0d680770106053c0b78169039a02d406e802e829f0bdc0ab814f02c205cc0ba836c829f0bdc0ab808302da05d40b98179029e47cc4c04179826a065c448820c82e73f147bb810b032e3bba0b6c2f702ae020c0e291f313023efa0aec1ad02ae01dc04688530012020c33f83bd0c361894308867b080a017c42b812d08be11840e281cd01d603740d3858d19e622aa0abc1570c56023a0abc15d06761184047817302ba020c208849b02f2055c225837d02da26740d141798312066c143404f84aa0974027922a82ef020c22541738106118422f812102bf065c2254121810604820aec08308c2057422f815f032e0486817817b0241057e0d6808f003a214c0ef415d835a023c00e885302ba055c81885b50ce24a1a0abc46102ad057604788a115cd055e04180248067020c01983db032e05dc0a7cf2902123e62090c0831bad017e429818902421844312805f0fd6049c1de846108be053c700874b2115053e1de812d0c2218943f581550b19049e09688530c2218943f584610c3e0ef40ae412188c20ef402f812d0e32023419c87310a020b2a07fc8530e9a0fa40c287eb08be1ef2073c1cb044d039617382c51d61031e75a90a3064e42aa04fd12121f60d3488d405b813e016a05ec0b30ef61ca205bc32705fa09cc76040b38e62000c8be406b80d602cc73382e71bb502ce19382c51bbd01ae0fc8ddc8017002c0598b6a8017018405b80e5017a2d4414c8b8506ae01ac5798b0b0d6a2cc40f08b1f0772031c00580f681cb01ac57980bd16a22c2c5af83a502ae03dc06382991709031e0358af307fa2c2c99188f70bfa0182035c0610cd20624585806b16be21445c2940501ee18a414340bd817a2dac5858061018e2bcc0358b5f10a22e14a0282a7049203da063cf6f017b01840d68af31e6e217c5c2406b80c201ac5c283ff017a06ac26d40bd80d62e1421d835700c222940a3831d054e1f944fd8b50810f02cc596808701ee0eec03088550452214497a8b3915fe24b447b898b0bfa276c2f7926d1661021e0438b2d0167216403040999232000c398408780d62ce4a028afe80d721440304063828e0d1c963405f8b424692023cb17068e4d92021c06b07a900e602f884909de011c109809504a608fc01c8225211a41f482f817902e61bec0358f951f820da412391ac8073017c0238253000602542778039213241fc0bc81731f2e3f0c8d681190c261d6a01cc05f008e00e402140479e3213bc0d6859d008e40ac3ad833b101a039a023c0631f5a15cc3258847008d018e036839b26a6153c1e780bc8087094c11f824b20024174369803f0df601ac1b48087121d00e602f88490cd206241cc803900de031c0218003047e018c0af816106320484329851d0549018e33492d2808701bc33481ad1c42105c3c340398732017c27781ad0b3a02f40218197013205cc8508f0f0a4e00e4059823f04961c9c0319062818f010c0378885235a221c28f91c481330e64277859d1f8a3bbc2938039013202ce98a8faf105a15cc4238392813308fc12587271f7a018e00082650ba61fd202fc0991092018c051805f04a6086c0bc8173016621fc7e082f11f8502ce7cb82f11f2902663348099064a2724325409f813e09cc1a690a2813f423c1629092813342ac34990a106620c24112845d2131018e424909100be426417686932141017e039825b26d6028c04d92c304a608fc9ea80bd07c60f84947860b071d016e84890ab013e0cc42b090a0805f3c2c0178f9280ab4b0ca1f405387f222747b288e311f210f2024c1bb00063caa023c0e5016500b613a805e804f140487084f5218a13fc86d80270c4213a48658501018e4382013c90f232a026200bc33d06961fd2001c0270d22009c34980270dae1b5401682110db61b643918725002e000c403885101fe434c89188232231000e13c86bf0e4a1b5c36a86d90db608440168027100e02243508e7f0cc6369c2ef85d9008e014c950825b04ae15c442392a10faa096c001907121fa3b0c37c835d0061000e001881d0091014e10886d90e4a1d8c955803504a21862024d2a10ae2096c4238eda808f433c87a911b0656252429492ab2542096c9ce81a8802f201c044805304f2015486790f522360cac73f85df129214a402492ab053a065c00b804680ab39fc19284da80a7216440380891cfe136c0478325223243d47698283247a3c72013c725005a084436c86d50dae1c8c013806100aa016c03188531b4e37b402987570a76053c88c4063824e018a02dc055004e016a031c25704a2420202dc0610db21b5436b87231b4e177c6f682f910c60bdc00e802f0c31015636b87230e4a16a402d889f10c60bdc02a405b8e461c942d4866b0e461c942d480270db21b5436b85170aaa177c030801d2051009e6fd8723036a1c9401682110db6) (q (ReplayFast.packedGroup 6 0x48a027c0090056013c03f807b0b5a2252027c13500ee00ac20d81890716035c02791ef23e9013e03b841b0276013a06bc26d0e1a0e0493940d1a522045a058c59d001101de004802b03f6106c0c484391152453c1bf849502661e748d58691016100ae015802f0792024c03b841b031222a4068811722721252068d14f02c2047c1a491ae81871a4c00440b1801219a40c490210c1d026e61c87511879024689c88a880ef024c015802f10fa00ac13680770872458203bc009005e106c136866903120bac1e380a31e3240ac710859d00da01cc360857309020b441fa92a9072d01d6314800880bf1a3c0a8403390a20022015c02b006611040ac4033801200ac2208435031209b490f885b083619a4019805f27aa19b41c593d900fa01d475282e9053e19047f7869306d5017e015802f0882062413684350836475c953868103d6002442d826d2522017a019c0090cd21b1c004802b10b600bc20d8441031209b421a91d70d0207ac019805f840e09fa019c05f005e0f3c1c9826d086a00cc7d7884705d100ce004841b27aa1a44033402b886a01dc0048033005e47cc1e7841b27aa034c334866d0056221c495402b8012106c0198189005e19a433691f3079e22a40488093022e3ebc01540938d220022048c00906324f64344838323ea1a4c34887990686009c0974017802e039c00540778f1e1d2202fc02f252100ce8f9813b0065012e8dc8008806700bc1e7803303121a6c025926d026a017c1c98e9f0d1200ec398806180121a44021405f801203740c4826d086a106c8eb870501c1013e1368f9122e5012e1e7843504da0ba40258119019a224428d8f0c809710d432a838c808703a4004403b8bb60022019c02f079e062413684350836475c948803b00660e4c1c68319108e104a01dc74901be1d84833403380123a7c0178787079e10d4019873100761a3c2e681f48077046474f802f252209b40c4803b0d122244097809105d2156c93540338012046474f802f252210d4136862f0076224401982e88077002420d8669031216b415882ae80670024344859d068500be0d6800980120182013c73100061ca200fc1490c423f1a009c01311ed00268d28008803b023c19e8112801306dc0d880270012009c00f81610d5600743a68759073a0db200fc01d003e1d34013864b10a60fa4202802f08c200740968621076a1fac01983c3073e19cc7569083211618c427f85030b9e42241178e0120e500ce42983e908c20074096805f0c3603fc38c827d12d60cf433a8766804f01dc01381b710a604140c4874d076a19bc8e2845f005e11841f487eb025a0e7c33983e9025a3ab4845803302aa1d9a019ce010a36030a013c1b1036e007e004845f003a118401788530312010c0b48033028e00ec013819f003e3ab41b680931e924d2c9c9401f803e080a013c85308c2010c00e81690066051c01d8009003a05a43ce849508be0074230802f10a610440c48ead01de0db4037928f023e182c8d6809b0162068c23193210ee61d5c013403b88be007401d80f506da26147a640438012214c22f812d003a1184017841103121fb44068779067600ec07a8043125607bc16088dd10f2044408d833c808710b407a812d0fda1de4406845f02820694457889711b6044408682bf24de15dc2c180b52176010c37080d680871b2c32c403390a61e04230812d003a117c0b487910fd600240c4818302aa1e3200fc1890cde076c017841128c21dac080823100aa3a4a004c853003e05840048149003a053a00fc04b0212117c230802f10a6007c01980d124b20fbc423814480670d5c1098009029219ec096801d0076393c07a8563115e0cf446d804f07263ef4019877d0f4a010c7e4825b1f85013e0f7823f05821e947e44033908e3f2a00fc04b1e3601bc04d875b06322214084845f089e04b400e8461005e214c2088189025200cc00f81fb261a0b5c713830d0e9e088c8758f14803f007c004867b089e04b400e898100760dbc13b80f50ac63d5c39e87a31ea900ce02588850212214c004801d005e10448f9803b1c3e00ca025c10910a6002400e8461005e038c025816923e6013c0a48e908097038c084885308be0074230802f0242012c0b441218012052400e8e91009f260474180f50075012e20881fb009e097412a922b00963732084c8530012052400e83bd02123c643ad836c821300741de80e388be11840178eac806703d417f8e4e805f11840d6802f024201dc08480e300be00ca084c157021206b409080770106104433781a300be05e2071c15702123c6c0b0802f011e0624054898111220c6416180b101c504860ab812702c2042622f802f0106045c0cb81210211049e01780830786049c0af8121805e020c0bb819b024207fa093c3c3005e020c08481270242066c2254127878600bc041815e824300bc0ab841102424b440d1410986da00bc0d68157011a214c004816f0d5619fc0b883c3071100be0d68157011a214c004802f02ba04240b7867f029200741e1846107d219cc3a687eb10ae058a084c02f035a0234084807710ae049a084c15702da057401781ad01060f0c2308077021205cc92f807b009d05ce2088dcc821305740d68077078600bc0ab808f0106214c2088189033e065c0b9807707863c6c047808302f604240c28175038a) (ReplayFast.packedGroup 6 0x3b7202cc0e7025a0146242804180ce0adc0ed8328807f127401d403d81263f1a01bc3ab077635aa012cdf91215000e03d9041014600840018253017a120419280a3004208fc125825325d6084c0b08fc709020c940ad8129007a086c84c909120c61b4c1d6803f0141008606180930071004604990ce800b084c0388021000a009499f805100f21274077805900820044049803680831b7c19a4011800a0084028807901de084c99f8025002201c4027937d052e114c10e804127c101660389069012601aa028c2130042001499f847f04260084002802500e2013c028809300d6470c0c1848b0b624cbc00d80ef0f1602a482987c926f901460498071042600840028025006f027c063402580e64a72002c02100e2013c10993b500b200940388004804b084c00a80210e02352a010c213021a009400a837100410096049810904263c14038810d042604bc3db86d90dfa00ec3964021821201c402793b5073603ca008c0710426014403f8065006e084c028802100fe01a494e848300c200448e1806500a2409c03f81af08ca04740124021842642e402840118426014403f8069253a0044010822080c3084c0288069204e145c02784df0b8a0182034c21300a2013c038807f00224ed4049933503cd0086028802100f90196028902700fe01c48f782cd26250146084820f021900d61dd885c8013141c01a40058126079a000c213079a029c060808d0f3e10dc0008051000a466c36c80090186024c2838eb30936188432540098a0600240d7400584161e7c3b98213079e029c046806902ca1c6478890b3018a09ec032800506820412034c7191d690146109879f01460264034400184260f343cf8437079e0c4c20a8e771df209bc05b80510002028c034c3591d6901461378415042601443e6829d0eee0aaa028c051267a1b8c0d087970ae9014620a805080031e7c10983cd079e09bc05b841504f20c4c034800100a30a3c45e400184f20c843cf8001050201441499093212a030c3d3908e80d30c841a283410002014475780c3012601a205bc43708e2466c8ef86db0c320a742b640a784261e7c22d83cd060a0c1c1e7826d241e3be2012c02501da112a04fc0e51d660b9485040918186428203ec015017e012a030c7d502120b6c08640278e02009a02ec07d025d016e04181e680ab16bc3ed8120805b099c4d68073265e00b407740518da2462c0e940479942324c64e940517d50056027807127e5004638080710a2e352c99f8dec801f1cdc605400d8186003403080490126003c01a85390f82009c4d6883f274d003e00680610daa1f0403380c322761dc43b6841d012206cc0368055035d003603380c301261d1405b800d107e0144007807311fa12a499789ad0f921ab400a801100b63dd2007c0510faa003441f86dd016e019c061809300d6079c70e92f10b7e479c91290210aca1f24007820d00ba09643258325215e011a028c00d107e1b7405b80670186024c022806b03ce14e496a80a703b6035c3ba866d035d011603380931391004632993490246147c09b400d816e030c049800d0d421b7c0f3807301fe12a2007c6b30ee9003600887c90f6a038405b80670186024c0068073008a3c1c007404580a21f52007c0930186019c05b801101c21ed43e4800d11fa0144061809300e6038403384a90cbe003c7ba85d8801f41e49618044801b079c70e92d525e214fc028800f001a3dd43ea84a90cbe040c022c70707c21d22008c0b70186024c02281e70a724b540289395002200349978571002e22440f84045802e030c03980670126027c1ca860b0c0e25b405192c3008a05143b981150c0a0f9c4188a42828b02440eb81ae822b1db495286b2813f02dc061809308ba027c1a3911d1026445a05bc701263901860618093007223f40304039822a00e201ac035016e00d40a28ec505da3b320a2c03506160ccc87740a181420742099cf671eda1e9c7b5411582660b1408a413382660bf413990f0826743dc178910c822b00e4188834d21d902ce01380b3022904b62d68122813f027c1df82c50662440a053c067014d04a684c90a105da424201cc03921ea43bc18490fe807300e488582f5222d00e617683312225002601c8008824f085400441239f120022040c0810011043e087800882431604004405180a2002208fc8930011046e4fd800882330a1400441118ede0022086c3a1001104262d28008820b153c0044101a332002207fce7f001103c68a6800881df199c00440e986aa0022073c62f0011038e316800881c3216c00440df90aa002206bc8610011024642f800880f7216400440778b460022038c5990011019e345800880bf19a4004404f8cca0022020c0090a2e199424482f2805b0024998804108ba46e2015c0090cd20624136841b005e00ac03b804f005a388402f93d51c0219b41c58067086a0c641fa4067801249cc1e381610d42019c34781fd0c5e123202fc02d28ba00a2016c00900e200bc03b802b040a00b41e3807b00fe013c20d818901221734317805e81231204048839680e30024015807100f600bc03b8205078e106c9ea869101a1013e0048077005600bc20d8669009e4f54700866d262a035c06f820500f60f1c068862d0d1e03c40a840df8012035c1c581230b6a49cc0f287030d1e08aa06bd36d00fe)))) (q (q (ReplayFast.packedGroup 6 0x1774002401781be005a06ac1670009033e0de800481970cf4002408f811e0012064c3db000902e605c8004818f037c15640bb830e001200cc0df003102de06f92248167037c51840af95560012052c9870009026607a8004812b041c00240878b060012042c113000901e606f877280e7042c002406d81be2f2a035c0df1ad5016e06f8c5c80af037c60a404f81be30f2025c0df1a25010606f829a8073037c66c402181be301200ec0df1741006e06f87f4802b037c6d1400d800a30e45fd80c90b0630fc0c985dd0a6226443888473112e007408980b100b5002e0c48014800b01ec01981af0312001430b83470c4202c424080e10082016424d8ae7090a04d47a48008800b037c002801b001a002c3e2899111aa263c43a8b73165a10243b982290ea2008421c84950f3a030c04987fb223244b404287a5169a20ac13188a48043037c18181268037106c00d84810042008e0c4833f00ea04f402c82de80430034002801b09022c1c0058b730cba20bc5a6802b04d6101448f8b3f1312008406a8b5a8043062404980e080370034583800500162dcc32e801b169a00ac48f8b3f05a6262200dc0df001a0624002800b16e619741148751179e04f400d88ab115a262c47589db106a0f441e987e511122d6c77c828f0ad9006e0068b0701764b7416c8b3e802b0b64015400d8126037c002800d01ee0eec114800b088e23d447b914513164e8ca1080331625003621d920f01be00cc2d68015000a08a400580e116ce1d4400680b1056e196c24d88470ae6228402c400d81be001411482b5068e00340599126802b00cc06f80050452002c06d80df002a0014114800b162644fc47a88fb228a21dc00d83dc802b005401980df000a002c1148755010e1d442118b5908062bec0158b4b063e2c4a00ac74514ae037c00a8005001608a43aa80870ea21d1421d80210902008c092813d15f61064a174023901203c405182710045005606f8005001608a43a887450876008424084230776295c7fc803915f650bc52688f7016a228c4e9812501e21fdc00a81c723e9005606f8005001608a43aa80870e8a00542f0403981be10ec0108481000a002c11485ad00ea1d540438189254e04f402c80e4804300e406f84230452012c0278801000a053449986210776002c444814307a6070418781f3025623d447c826910ea04fc010882a809f037c00283bb04520f14005404b81be00140a6880108460eec114800b12660f1406f814d1002188421183bb0452012c21f88f511f2239c49488751112050c065813f075220ac18780fd0e2a190a025c42307a6222401cc8eb11f244fa010c7150cad006e21d93a30902038c07d80eb018e031200ac24307d60754046401381be3a8c92d8038800b037c038851701261464002875d002a03a4395848b009a06341f6801b0132033c0354005812601c4002843b004200fc00980eb26260a8c9079068807f1a8405b84890daa16b40f382670071004e06f802100e2024c009931303660a8c8348df31bea0b146f8401381be008428c80710126015c025848b0372004c1f68a43013201b4035401381be1464025848b0372008404980710066013c28b80052386047c834926b01ee035c03c84a9007e203c3858e01119a17e42218b1300262ba202bc7450a9a01343278057024501360388517238641a408782ce804300842c38519000a10ec90790690546043424e852f035d00862c3847f0a32024c03880b70ed21b7436a864f0042177c0f39313032e3fcc423879d1096259c99380ae8043012c80f85de800b01ec07980df020610dc11480f7014a01c428c8005056a02641928e6b20d2470c010803f00e601e40f38489042d00fe99786071c350086038804f021204bc06b802100da0132002c00501fe025401f40ff80f600cc5b985190b0e03fc2978aee814b040c03d8005241e00b606f843701ce026403885170066029443d91c30b764edc6f68021021e49a43ea802d04b209741e08294800b01ec0028b1a820701ec06f80f301ee2d6c400862107562c1c215822901763c044cd88ad024a16ac43a80bf02d503fe07384d481e7483c0c1404381be16b403a920b0166010a063c847018d03b603389c681cb019c9ab40e180ce0a1a06bc0710c05031e0588a0a8073141401c40c581623bf2060c0e7058502fe0738138817b01c49be40b780ce4ba2055c0df17e102a606f8c96814f037c18340a380ea04b2050c05f0cd9023606f830480ff06bc032813d0792030c0d44065818607c202ac0e7108230b41d1913f11f23d943108801046605f47f48083024a030c37f8054800f10ec0d7920f18a2039c00384810c42019403f808d183e2fac09e83c1022d01fe1dd844711ee262c3f59217015a1c443d380c303ce07c42eb911a80cb10ec628859111ee262c04f8621077623e443a83df1eca17940bf8181029a052c420812500ca06fc759800117d60f0411a8241183e3aa47508e11026201fa04fc41b082e082c7088c1e80cb31442c888f91eca0eec0c0812511ee262c03388fb112e10ec0d180b50226019460f87eb015a1e9c90b4065a6864d1405580650a4200045f5405580aa204204bc0c3222d01fe109824f03ee0b7476e407d82a609347bf406981263b4a026c04d03d1019604b8095003501862d68075011e0d1c15a80450166) (q (ReplayFast.packedGroup 5 0x7e065808f068e0eec00b802926b2005606180108027029c00b400b868e037a003c1892775000e00a80db0006001c004c6750eba161c23f8013107e065c08c4007804e00d40a486210bca02c4073802f000e04f409a929100123f740168ef1010e01cc6a183b5004900260b0925f110a1a24448805d001215bc95086d90bae1474150400781ce052431085e5016200dc20d80a11b9a034c00f81610016022c02f802f0016034c07380b1031200cc21b9447000e021c7b380991a2a1d4488c80b7053e072406440078016106c0c48d0f01323d4414f828b000e04cc8eb830c803f00bc0a486211fba00e47f2829f003d00e63d387a3007a3f8c7f3879d011a094412780d0806f00bc01b8fdd0066021c03c8d9b01b23f9201bc02f1e360c54a038105006e4bf44c090a11e1e02547a84037892a1e743c580ec805b00bc04992911fba025477840278312192c00cc0e315ce0adc07080591142211c062401381621d74060858701ce14bc24e80130219000e00a80cb068e023c00b80270092043400c85e50052212404980028053030c0344019802a0184325401781960ad40498096802b036c0178015002e192c33d94050c4205240148043115a3d948c68875019e02a40168037003203540be813f1336039c09287e50b560482016c64b1066062401c801b00e2145c8e1802d20d216ac08885f10be6123c3fd810d03c6004c39540398cba064c48f80391fd60102021c029280a2a0c48592dd00d603ac025879d001603bc01c8193003500a6a028989228a2a0c2a4890b25ba01ac1ec80eb00961e7400580ef0072029400d40178312060c03a801b0cba005c092813d00821e4c38e80e100d5005e0c48075002e263c7b2805901c2023c0318018802f03c43f281890306006c32e85e5123e20e402083f7004500560178189013a120400a83bb002e02c424d82b7023e2b9c28f80290146121c0214029a52204f409d8029019a4abc03780ba8087221c0214017805e023c1a380150776005c0c583f9008204f40594017811e0d1c00a83bb084e02742408189024a02cc020925711f23d940bf81410306024c00b804500c902ce08280b5011e00541dd809d0902062422388fb112e02140c18016813b00d400ac033002901de419807708fe039c05f9291027a027405982c8817f039c23f8077017e177c49787e50e8a485a06fc08f0301036e03d81ae814f009c024810c80a3009c024857280870624947805100850176037805c800f023400580a6800b001c002407d81be01f2030c00501be018201bc0df006d000e06f8002804f037c013400180020012007c0df001d026e06f809a81af) (ReplayFast.packedGroup 4 0x8c3254011801e00441dd800b003e039c048801500fa01fc0b0801b8bca008a008c003027a002c00f8189010e002402c848102c20152007c00b003e039c1dd801b0902188400283c902c200547ea80870012070a002c4810c420eec005844711f221d41ef801f01ce00cc47b898b06ae001405880110012000c043800f084a314460f80ad0f4e2202008c01101220f3c34c823500fa090497e809720ea00a404482790e2a00c2002c0c3000600ac1dd800b003e039c0198009041201e4856911921b601f40438005255e125200dc00b003e062400c400b8066000c7b7801d03120eec02d80250036002c5e789e7016a111c47b88fb1316225c03b808f010a15dc0498517009a00fc395400b8006009400d805b105e3dbc00e83bb00ce01043f580270042111c47b88f913163d949d492090c761d1403b834700160b843fd802d092a015a016c44711ee113405a80bc804f1fac1dd80dd1c02049402983d701f2002a012c00300b63dbc00e83bb015e19740108025008200ac3f580c7116d00960018f6f003a016c0578021083619741dd813d004a01b4211888d28061f9447a88f90236239c7b288750902188415e80b903aa02aa012c0031ede00745e7813d00b602bc010841b0cba06241dd8313088e23dc4c58fa70fca0d4c8248437043d))) (q (ReplayFast.packedGroup 3 0x2c22388fb10ee23dc4c5801f006600040038005001e06641b0400f8006105c20d83e104121eb43bc884d03320202002c00b003e0eec22388f7131600cc0008007082e1204002862107920052003c003010e06640ce8101013e3142000c0030776002c00f80e70066062422388f711a6003c5e7813d016a004400382610036021c0048c5112e203845ff8867008e0004290401b801e2f3c05a813d0776002c22388fb112e007c07380850106019400d80c106c21a2401d401b8016007c073800f027a2f3c05a83bb088e23ec44b80850106019400880070036002c00f80e709020c54310828b0121004600780110c42) (q (ReplayFast.packedGroup 2 0x1400083470006004c02740058006000461f804f1ede2e6461c8087000a0d1c04782b501ae2fec95380c3002e00a49988050800b000c0738001009e30e40438c3f01363dbc5cc818900ce003420d80b1003212043108091223202dc14f8dcd179e170c60d87eb0009000600081ae800b030c88d40018776) (ReplayFast.packedGroup 0 0x1ec01980031ede00045cc80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40651 : (runProg 6 (evenMask 217) (s40651,get4 s40651 0) p40651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h79 h80 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3009 60),(R Z7501 u24 24),(R u1 Z3 1)⟩,⟨Z970,(R Z4195 u79 79),Z970,Z970⟩,⟨(R u29 Z1505 29),(R Z5216 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2224,Z6194,Z2224,Z2224⟩⟩,⟨⟨Z139,Z3352,(R Z7635 u24 24),Z139⟩,⟨(R Z1118 u24 24),Z4471,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1750,Z5347,Z1750,Z1750⟩,⟨(R Z2457 u16 16),Z6720,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3620,Z7749,(R u103 Z345 103)⟩,⟨(R Z1250 u72 72),(R (R Z4770 u72 72) u79 79),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z1863,Z5519,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6953,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3861,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1401,(R Z4871 u72 72),Z1401,Z1401⟩,⟨Z2045,Z5694,Z2045,Z2045⟩,⟨(R Z2810 u39 39),(R Z7203 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u60 Z3067 60),Z7518,(R u65 Z29 65)⟩,⟨Z1003,(R Z4239 u79 79),Z1003,Z1003⟩,⟨Z1553,(R Z5241 u79 79),Z1553,Z1553⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6378,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3451,(R Z7660 u24 24),(R (R Z192 u72 72) u76 76)⟩,⟨Z1138,Z4538,Z1138,Z1138⟩,⟨Z1801,Z5388,Z1801,Z1801⟩,⟨(R u113 Z2506 113),Z6799,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3677,Z7805,(R u65 Z447 65)⟩,⟨Z1307,(R Z4793 u72 72),Z1307,Z1307⟩,⟨(R u109 Z1917 109),Z5553,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2664,Z7017,Z2664,Z2664⟩⟩,⟨⟨(R u80 Z713 80),(R Z3990 u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1418,(R Z5069 u79 79),Z1418,Z1418⟩,⟨(R u103 Z2064 103),Z5743,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2841,Z7241,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3198 128),Z7539,(R u65 Z62 65)⟩,⟨Z1026,Z4314,Z1026,Z1026⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5268 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2304 45),(R Z6474 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z258,Z3500,Z7689,Z258⟩,⟨(R Z1171 u24 24),Z4601,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1829,Z5437,Z1829,Z1829⟩,⟨(R u49 Z2523 49),Z6839,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z512,Z3761,Z512,Z512⟩,⟨Z1347,(R Z4816 u72 72),Z1347,Z1347⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z7090,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4027 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1441,Z5110,Z1441,Z1441⟩,⟨(R u106 Z2171 106),Z5812,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 Z2877 128),(R Z7333 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3310 128),(R Z7570 u24 24),(R u1 Z99 1)⟩,⟨Z1042,Z4399,Z1042,Z1042⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5314,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2339 45),Z6578,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3563,Z7718,(R Z295 u72 72)⟩,⟨Z1196,Z4702,Z1196,Z1196⟩,⟨Z1847,Z5469,Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6876,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3821,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1374,(R Z4843 u72 72),Z1374,Z1374⟩,⟨(R u103 Z2010 103),Z5643,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2773,Z7122,Z2773,Z2773⟩⟩,⟨⟨Z927,Z4147,Z927,Z927⟩,⟨(R u93 Z1484 93),Z5188,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2187 106),Z6010,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2934 113),Z7374,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3042 127),(R Z7505 u24 24),(R u1 Z12 1)⟩,⟨Z983,(R Z4203 u79 79),Z983,Z983⟩,⟨(R u29 Z1509 29),(R Z5222 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2231,Z6242,Z2231,Z2231⟩⟩,⟨⟨(R u12 Z152 12),Z3373,(R Z7639 u24 24),(R u12 Z152 12)⟩,⟨Z1122,Z4498,Z1122,Z1122⟩,⟨(R u106 Z1755 106),Z5353,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6752 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z360,Z3639,Z7761,Z360⟩,⟨Z1254,(R (R Z4774 u72 72) u79 79),Z1254,Z1254⟩,⟨Z1867,Z5528,Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R Z6959 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3873,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1405,(R Z4890 u72 72),Z1405,Z1405⟩,⟨Z2049,Z5703,Z2049,Z2049⟩,⟨Z2820,Z7207,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u60 Z3075 60) u64 64),Z7523,(R u65 Z34 65)⟩,⟨(R Z1014 u24 24),Z4258,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u29 Z1564 29),(R Z5247 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u106 Z2269 106),(R Z6402 u24 24),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R Z7664 u24 24),(R u65 Z221 65)⟩,⟨Z1143,Z4553,Z1143,Z1143⟩,⟨Z1815,Z5408,Z1815,Z1815⟩,⟨(R u113 Z2510 113),Z6811,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3716,Z7820,(R u12 Z462 12)⟩,⟨Z1321,(R Z4799 u72 72),Z1321,Z1321⟩,⟨Z1940,Z5572,Z1940,Z1940⟩,⟨(R Z2675 u124 124),(R Z7041 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4003 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1422 60),Z5086,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2082 u72 72),Z5759,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2861 u64 64),(R Z7308 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 (R u127 Z3244 127) 128),Z7543,(R u65 Z66 65)⟩,⟨Z1030,Z4326,Z1030,Z1030⟩,⟨Z1637,(R Z5275 u79 79),Z1637,Z1637⟩,⟨(R u109 Z2315 109),(R Z6486 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z263,Z3506,Z7698,Z263⟩,⟨Z1177,Z4614,Z1177,Z1177⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6845,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3765,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1353,(R Z4822 u72 72),Z1353,Z1353⟩,⟨Z1967,Z5604,Z1967,Z1967⟩,⟨Z2737,(R Z7095 u24 24),Z2737,Z2737⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4042 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5128,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u106 Z2175 106),Z5864,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z2881 128),(R Z7337 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3319,(R Z7575 u24 24),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4414,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5322,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2359 109),Z6610,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3574,Z7725,(R Z299 u72 72)⟩,⟨Z1200,(R (R Z4751 u72 72) u79 79),Z1200,Z1200⟩,⟨Z1851,Z5479,Z1851,Z1851⟩,⟨Z2575,Z6903,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z567 12),Z3826,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1384,(R Z4849 u72 72),Z1384,Z1384⟩,⟨(R u103 Z2019 103),Z5654,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z7147,Z2779,Z2779⟩⟩,⟨⟨Z932,Z4154,Z932,Z932⟩,⟨(R u93 Z1489 93),(R Z5198 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2198,(R Z6054 u24 24),Z2198,Z2198⟩,⟨(R u60 Z2950 60),Z7381,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3049 u124 124),(R Z7509 u24 24),(R u65 Z21 65)⟩,⟨Z988,(R Z4211 u79 79),Z988,Z988⟩,⟨(R u93 Z1529 93),(R Z5229 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R u12 Z161 12),Z3385,(R Z7645 u24 24),(R u12 Z161 12)⟩,⟨Z1128,Z4514,Z1128,Z1128⟩,⟨(R Z1786 u39 39),Z5361,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6767 u24 24),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3645,Z7773,(R (R Z378 u16 16) u24 24)⟩,⟨Z1278,(R (R Z4780 u72 72) u79 79),Z1278,Z1278⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨Z2628,(R Z6976 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R Z692 u16 16),Z3877,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1409,(R Z4899 u72 72),Z1409,Z1409⟩,⟨(R Z2053 u39 39),Z5713,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7213,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3125 29) 45),Z7529,(R u1 Z38 1)⟩,⟨Z1018,Z4274,Z1018,Z1018⟩,⟨(R u93 Z1581 93),(R Z5253 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6430,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R Z7671 u24 24),(R u65 Z233 65)⟩,⟨Z1147,Z4566,Z1147,Z1147⟩,⟨Z1821,Z5419,Z1821,Z1821⟩,⟨(R u113 Z2514 113),(R Z6821 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3724,Z7830,(R u12 Z473 12)⟩,⟨Z1329,(R Z4804 u72 72),Z1329,Z1329⟩,⟨Z1947,Z5579,Z1947,Z1947⟩,⟨(R Z2679 u124 124),Z7082,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4010 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u12 Z1427 12),Z5091,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5779,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7312,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R u127 Z3293 127) 128),Z7548,(R u65 Z70 65)⟩,⟨Z1034,Z4346,Z1034,Z1034⟩,⟨Z1643,(R Z5283 u79 79),Z1643,Z1643⟩,⟨(R u109 Z2326 109),Z6514,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z270,Z3527,Z7706,Z270⟩,⟨Z1183,Z4679,Z1183,Z1183⟩,⟨Z1837,Z5452,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6853,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z525,Z3793,Z525,Z525⟩,⟨Z1357,(R Z4829 u72 72),Z1357,Z1357⟩,⟨Z1972,Z5615,Z1972,Z1972⟩,⟨Z2748,(R Z7111 u24 24),Z2748,Z2748⟩⟩,⟨⟨Z907,Z4127,Z907,Z907⟩,⟨(R u29 Z1468 29),Z5152,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2179 106),Z5974,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u128 Z2886 128),Z7344,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,Z7589,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5328,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2363 109),Z6654,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z305,Z3594,Z7735,Z305⟩,⟨Z1232,(R Z4758 u72 72),Z1232,Z1232⟩,⟨Z1855,Z5499,Z1855,Z1855⟩,⟨(R u49 Z2586 49),Z6925,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z574 12),Z3830,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1390,(R Z4855 u72 72),Z1390,Z1390⟩,⟨(R (R u103 Z2027 103) u111 111),Z5667,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2783,Z7156,Z2783,Z2783⟩⟩,⟨⟨Z941,Z4167,Z941,Z941⟩,⟨(R u93 Z1494 93),(R Z5204 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2211,Z6138,Z2211,Z2211⟩,⟨(R u106 Z2982 106),Z7491,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3060 60),Z7514,(R u65 Z25 65)⟩,⟨Z993,(R Z4230 u79 79),Z993,Z993⟩,⟨(R u93 Z1533 93),(R Z5235 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2248 60),Z6358,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3397,(R Z7653 u24 24),(R (R Z188 u72 72) u76 76)⟩,⟨Z1134,Z4529,Z1134,Z1134⟩,⟨(R Z1791 u39 39),Z5373,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2493 49),Z6793,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3660,Z7798,(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R Z4786 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1905 109),Z5545,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2646 60),Z6984,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u80 Z709 80),(R Z3979 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1413,(R Z5062 u79 79),Z1413,Z1413⟩,⟨(R u103 Z2058 103),Z5721,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u127 Z2831 127),(R Z7230 u24 24),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3181 u64 64),Z7534,(R u1 Z42 1)⟩,⟨Z1022,Z4294,Z1022,Z1022⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5259 u79 79),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2300 45),(R Z6458 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z250,Z3491,(R Z7679 u24 24),Z250⟩,⟨Z1166,Z4582,Z1166,Z1166⟩,⟨Z1825,Z5427,Z1825,Z1825⟩,⟨(R u113 Z2518 113),Z6830,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z502,Z3756,Z7846,Z502⟩,⟨Z1337,(R Z4811 u72 72),Z1337,Z1337⟩,⟨Z1951,Z5592,Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z7086,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4015 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u60 Z1431 60),Z5097,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2164 106),Z5803,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2872,Z7316,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R u127 Z3300 127) 128),Z7559,(R u1 Z89 1)⟩,⟨Z1038,Z4362,Z1038,Z1038⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5303 u79 79),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2332 45),Z6542,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z291,Z3536,Z7712,Z291⟩,⟨Z1192,Z4693,Z1192,Z1192⟩,⟨Z1843,Z5460,Z1843,Z1843⟩,⟨(R u113 Z2551 113),Z6860,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z554,Z3800,Z554,Z554⟩,⟨Z1362,(R Z4836 u72 72),Z1362,Z1362⟩,⟨(R u103 Z2004 103),Z5623,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2754,(R Z7115 u24 24),Z2754,Z2754⟩⟩,⟨⟨Z922,Z4135,Z922,Z922⟩,⟨(R u29 Z1474 29),Z5163,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2183 106),Z5990,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2913 49),Z7349,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,Z7609,(R u65 Z127 65)⟩,⟨Z1095,Z4451,Z1095,Z1095⟩,⟨Z1735,Z5338,Z1735,Z1735⟩,⟨(R u45 Z2386 45),Z6682,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z317,Z3616,Z7743,Z317⟩,⟨Z1240,(R Z4764 u72 72),Z1240,Z1240⟩,⟨Z1859,Z5512,Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6949,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z581 12),Z3854,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1394,(R Z4863 u72 72),Z1394,Z1394⟩,⟨Z2041,Z5675,Z2041,Z2041⟩,⟨Z2787,Z7177,Z2787,Z2787⟩⟩,⟨⟨Z962,Z4183,Z962,Z962⟩,⟨(R u29 Z1501 29),(R Z5210 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2215,Z6178,Z2215,Z2215⟩,⟨(R Z2994 u124 124),Z7495,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3037 127),(R Z7502 u24 24),(R u1 Z4 1)⟩,⟨Z971,(R Z4198 u79 79),Z971,Z971⟩,⟨(R u29 Z1506 29),(R Z5217 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2225,Z6210,Z2225,Z2225⟩⟩,⟨⟨Z141,Z3357,(R Z7636 u24 24),Z141⟩,⟨(R Z1119 u24 24),Z4474,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1751,Z5348,Z1751,Z1751⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6736 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3632,Z7751,(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1251 u72 72),(R (R Z4771 u72 72) u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1864,Z5523,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6955,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,⟨Z1402,(R Z4872 u72 72),Z1402,Z1402⟩,⟨Z2046,Z5696,Z2046,Z2046⟩,⟨(R (R Z2812 u39 39) u63 63),Z7204,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u60 Z3068 60),Z7519,(R u65 Z30 65)⟩,⟨Z1004,(R Z4246 u79 79),Z1004,Z1004⟩,⟨(R u29 Z1554 29),(R Z5242 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u12 Z2260 12),Z6382,(R u12 Z2260 12),(R u12 Z2260 12)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3452,(R Z7661 u24 24),(R (R Z193 u72 72) u76 76)⟩,⟨Z1139,Z4539,Z1139,Z1139⟩,⟨(R u103 Z1808 103),Z5403,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z455,Z3689,Z7809,Z455⟩,⟨Z1315,(R Z4794 u72 72),Z1315,Z1315⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨Z2667,Z7028,Z2667,Z2667⟩⟩,⟨⟨Z722,(R Z3994 u72 72),Z722,Z722⟩,⟨(R u12 Z1419 12),(R Z5071 u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2067,Z5748,Z2067,Z2067⟩,⟨Z2843,Z7265,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3199 128),Z7540,(R u65 Z63 65)⟩,⟨Z1027,Z4316,Z1027,Z1027⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5271 u79 79),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2306 45),(R Z6478 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z260,Z3501,Z7691,Z260⟩,⟨(R Z1172 u24 24),Z4602,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1830,Z5438,Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z6840,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3762,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1348,(R Z4817 u72 72),Z1348,Z1348⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨(R Z2731 u125 125),Z7091,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4030 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1444,Z5111,Z1444,Z1444⟩,⟨(R u106 Z2172 106),Z5853,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2878,(R Z7334 u24 24),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R Z3316 u124 124) 128),(R Z7571 u24 24),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4401,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5315,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6582,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3564,Z7720,(R Z296 u72 72)⟩,⟨Z1197,Z4703,Z1197,Z1197⟩,⟨Z1848,Z5471,Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6887,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3823,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1380,(R Z4844 u72 72),Z1380,Z1380⟩,⟨(R u103 Z2013 103),Z5645,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2776,Z7125,Z2776,Z2776⟩⟩,⟨⟨Z929,Z4150,Z929,Z929⟩,⟨(R u93 Z1485 93),(R Z5193 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2188 106),Z6018,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2942 u125 125),Z7377,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3043 127),(R Z7506 u24 24),(R u1 Z18 1)⟩,⟨Z984,(R Z4206 u79 79),Z984,Z984⟩,⟨(R u29 Z1510 29),(R Z5224 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2235,(R Z6246 u24 24),Z2235,Z2235⟩⟩,⟨⟨(R u12 Z155 12),Z3375,(R Z7640 u24 24),(R u12 Z155 12)⟩,⟨Z1124,Z4499,Z1124,Z1124⟩,⟨(R u106 Z1756 106),Z5354,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6753,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z366,Z3641,Z7769,Z366⟩,⟨(R u29 Z1255 29),(R (R Z4775 u72 72) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1868,Z5530,Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R Z6971 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3874,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1406,(R Z4892 u72 72),Z1406,Z1406⟩,⟨Z2050,Z5708,Z2050,Z2050⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7208,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨Z35,(R (R u60 Z3077 60) u64 64),Z7524,Z35⟩,⟨(R Z1015 u24 24),Z4262,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u29 Z1565 29),(R Z5248 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u106 Z2270 106),Z6406,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3462,(R Z7667 u24 24),(R u65 Z226 65)⟩,⟨Z1144,Z4554,Z1144,Z1144⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z465,Z3718,Z7821,Z465⟩,⟨Z1322,(R Z4800 u72 72),Z1322,Z1322⟩,⟨Z1943,Z5573,Z1943,Z1943⟩,⟨(R Z2676 u124 124),Z7054,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4006 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5088,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R (R Z2862 u24 24) u64 64),Z7309,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 (R u127 Z3246 127) 128),Z7544,(R u65 Z67 65)⟩,⟨Z1031,Z4332,Z1031,Z1031⟩,⟨(R u80 Z1638 80),(R Z5279 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2317 109),Z6502,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z267,Z3510,Z7700,Z267⟩,⟨Z1179,Z4615,Z1179,Z1179⟩,⟨Z1834,Z5448,Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z6848,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z521 12),Z3767,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1354,(R Z4824 u72 72),Z1354,Z1354⟩,⟨Z1968,Z5608,Z1968,Z1968⟩,⟨Z2743,Z7099,Z2743,Z2743⟩⟩,⟨⟨Z883,(R Z4043 u72 72),Z883,Z883⟩,⟨(R (R Z1463 u76 76) u124 124),Z5134,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u106 Z2176 106),Z5935,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2883 128),(R Z7339 u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,(R Z7576 u24 24),(R u1 Z104 1)⟩,⟨Z1065,Z4415,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5323,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6630,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z300,Z3575,Z7730,Z300⟩,⟨Z1228,(R Z4752 u72 72),Z1228,Z1228⟩,⟨Z1852,Z5494,Z1852,Z1852⟩,⟨(R u49 Z2576 49),(R Z6905 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z568 12),Z3827,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1385,(R Z4850 u72 72),Z1385,Z1385⟩,⟨(R u103 Z2022 103),Z5659,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,Z7152,Z2780,Z2780⟩⟩,⟨⟨Z933,Z4155,Z933,Z933⟩,⟨(R u93 Z1490 93),(R Z5199 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2199,Z6082,Z2199,Z2199⟩,⟨(R u60 Z2959 60),Z7390,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3054 60),(R Z7510 u24 24),(R u65 Z22 65)⟩,⟨Z989,(R Z4215 u79 79),Z989,Z989⟩,⟨(R u93 Z1530 93),(R Z5230 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2240 u111 111),Z6274,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z164,Z3392,(R Z7646 u24 24),Z164⟩,⟨Z1131,Z4515,Z1131,Z1131⟩,⟨(R Z1787 u39 39),Z5364,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6768,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3649,Z7776,(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R (R Z4782 u72 72) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z1879 45),Z5538,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2633 60),(R Z6977 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z694 u16 16),Z3878,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1410,(R Z5057 u79 79),Z1410,Z1410⟩,⟨(R Z2055 u39 39),Z5715,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u127 Z2828 127),(R Z7227 u24 24),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3158,Z7531,(R u1 Z39 1)⟩,⟨Z1019,Z4278,Z1019,Z1019⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5254 u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2297 45),Z6434,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z244,Z3467,(R Z7673 u24 24),Z244⟩,⟨Z1148,Z4567,Z1148,Z1148⟩,⟨Z1822,Z5422,Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z6822 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z491,Z3733,Z7835,Z491⟩,⟨Z1330,(R Z4807 u72 72),Z1330,Z1330⟩,⟨Z1948,Z5582,Z1948,Z1948⟩,⟨(R Z2680 u124 124),(R Z7083 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4011 u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u60 Z1428 60),Z5092,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2121 109),Z5781,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z7313,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R u127 Z3294 127) 128),Z7550,(R u65 Z71 65)⟩,⟨Z1035,Z4350,Z1035,Z1035⟩,⟨(R u80 Z1644 80),(R Z5298 u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6518,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z281,Z3528,Z7707,Z281⟩,⟨Z1184,Z4685,Z1184,Z1184⟩,⟨Z1838,Z5454,Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6856,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z528,Z3794,Z528,Z528⟩,⟨Z1358,(R Z4832 u72 72),Z1358,Z1358⟩,⟨Z1974,Z5619,Z1974,Z1974⟩,⟨Z2749,(R Z7112 u24 24),Z2749,Z2749⟩⟩,⟨⟨Z908,Z4130,Z908,Z908⟩,⟨(R u29 Z1469 29),Z5159,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2180 106),Z5978,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2889,Z7345,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z7597,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4435,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z5330,Z1712,Z1712⟩,⟨(R u109 Z2364 109),Z6662,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z306,Z3613,Z7738,Z306⟩,⟨Z1234,(R Z4759 u72 72),Z1234,Z1234⟩,⟨Z1856,Z5501,Z1856,Z1856⟩,⟨(R u49 Z2587 49),Z6946,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z575 12),Z3831,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1391,(R Z4857 u72 72),Z1391,Z1391⟩,⟨(R (R u103 Z2028 103) u111 111),Z5668,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2784,Z7165,Z2784,Z2784⟩⟩,⟨⟨Z954,Z4171,Z954,Z954⟩,⟨(R u93 Z1496 93),(R Z5206 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2212,Z6142,Z2212,Z2212⟩,⟨(R u106 Z2989 106),Z7492,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3061 60),Z7515,(R u65 Z26 65)⟩,⟨Z997,(R Z4231 u79 79),Z997,Z997⟩,⟨(R u93 Z1534 93),(R Z5236 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u12 Z2249 12),Z6362,(R u12 Z2249 12),(R u12 Z2249 12)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3399,(R Z7654 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨Z1135,Z4531,Z1135,Z1135⟩,⟨(R u103 Z1796 103),Z5378,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2494 49),(R Z6794 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,Z7800,(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R Z4788 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,Z6994,Z2647,Z2647⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z3982 u72 72) u79 79),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1414,(R Z5063 u79 79),Z1414,Z1414⟩,⟨(R u103 Z2059 103),Z5723,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2832 103),(R Z7231 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3182 u64 64),Z7535,(R u1 Z43 1)⟩,⟨Z1023,Z4296,Z1023,Z1023⟩,⟨Z1606,(R Z5262 u79 79),Z1606,Z1606⟩,⟨(R u45 Z2301 45),(R Z6462 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z251,Z3495,(R Z7680 u24 24),Z251⟩,⟨Z1167,Z4583,Z1167,Z1167⟩,⟨Z1826,Z5429,Z1826,Z1826⟩,⟨(R u113 Z2519 113),Z6831,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3758,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1341,(R Z4813 u72 72),Z1341,Z1341⟩,⟨Z1956,Z5593,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7087,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4016 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5098,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2165 106),Z5805,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2873,Z7318,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3304 128),Z7561,(R u1 Z90 1)⟩,⟨Z1039,Z4378,Z1039,Z1039⟩,⟨(R u80 Z1649 80),(R Z5305 u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2333 45),Z6546,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z292,Z3540,Z7713,Z292⟩,⟨Z1193,Z4694,Z1193,Z1193⟩,⟨Z1844,Z5464,Z1844,Z1844⟩,⟨(R u113 Z2552 113),Z6861,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z558,Z3801,Z558,Z558⟩,⟨Z1368,(R Z4838 u72 72),Z1368,Z1368⟩,⟨(R u103 Z2006 103),Z5638,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2768,(R Z7116 u24 24),Z2768,Z2768⟩⟩,⟨⟨Z923,Z4138,Z923,Z923⟩,⟨(R u29 Z1476 29),Z5179,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2184 106),Z5998,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2921 113),Z7351,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,Z7625,(R u65 Z128 65)⟩,⟨Z1114,Z4454,Z1114,Z1114⟩,⟨(R Z1736 u42 42),Z5340,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2395 45),Z6690,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3617,Z7745,(R Z322 u39 39)⟩,⟨Z1242,(R Z4766 u72 72),Z1242,Z1242⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨(R u49 Z2591 49),Z6950,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z585 12),Z3858,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1395,(R Z4864 u72 72),Z1395,Z1395⟩,⟨Z2042,Z5676,Z2042,Z2042⟩,⟨Z2791,Z7180,Z2791,Z2791⟩⟩,⟨⟨Z967,(R Z4190 u79 79),Z967,Z967⟩,⟨(R u29 Z1502 29),(R Z5211 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨Z2999,Z7497,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3038 127),(R Z7503 u24 24),(R u1 Z5 1)⟩,⟨Z979,(R Z4201 u79 79),Z979,Z979⟩,⟨(R u29 Z1507 29),(R Z5218 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2229,Z6214,Z2229,Z2229⟩⟩,⟨⟨(R u12 Z146 12),Z3359,(R Z7637 u24 24),(R u12 Z146 12)⟩,⟨Z1120,Z4490,Z1120,Z1120⟩,⟨(R u106 Z1752 106),Z5350,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6737,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z354,Z3633,Z7756,Z354⟩,⟨(R Z1252 u72 72),(R (R Z4772 u72 72) u79 79),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z1865,Z5526,Z1865,Z1865⟩,⟨(R u113 Z2612 113),Z6956,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3866,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1403,(R Z4874 u72 72),Z1403,Z1403⟩,⟨Z2047,Z5698,Z2047,Z2047⟩,⟨(R (R Z2813 u39 39) u63 63),Z7205,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z3072 60),Z7520,(R u65 Z31 65)⟩,⟨Z1005,(R Z4247 u79 79),Z1005,Z1005⟩,⟨(R u29 Z1555 29),(R Z5243 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6386,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩⟩,⟨⟨Z194,Z3456,(R Z7662 u24 24),Z194⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨(R u103 Z1809 103),Z5404,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2508 113),(R Z6806 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3690,Z7810,Z459⟩,⟨Z1316,(R Z4795 u72 72),Z1316,Z1316⟩,⟨Z1936,Z5555,Z1936,Z1936⟩,⟨Z2670,Z7029,Z2670,Z2670⟩⟩,⟨⟨(R Z745 u16 16),(R Z3998 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1420 60),Z5073,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2068,Z5756,Z2068,Z2068⟩,⟨Z2846,Z7285,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3209 u125 125),Z7541,(R u65 Z64 65)⟩,⟨Z1028,Z4318,Z1028,Z1028⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5272 u79 79),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2312 45),(R Z6481 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z261,Z3503,Z7692,Z261⟩,⟨(R Z1173 u24 24),Z4603,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1831,Z5439,Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z6841,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z517 12),Z3763,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1349,(R Z4820 u72 72),Z1349,Z1349⟩,⟨Z1965,Z5602,Z1965,Z1965⟩,⟨Z2734,Z7092,Z2734,Z2734⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4031 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1450,Z5113,Z1450,Z1450⟩,⟨(R u106 Z2173 106),Z5855,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2879,(R Z7335 u24 24),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,(R Z7572 u24 24),(R u1 Z101 1)⟩,⟨(R u29 Z1050 29),Z4403,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5317,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2357 109),Z6602,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3566,Z7721,(R Z297 u72 72)⟩,⟨Z1198,Z4704,Z1198,Z1198⟩,⟨Z1849,Z5475,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6889 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3824,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1381,(R Z4845 u72 72),Z1381,Z1381⟩,⟨(R u103 Z2015 103),Z5648,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,Z7126,Z2777,Z2777⟩⟩,⟨⟨Z930,Z4151,Z930,Z930⟩,⟨(R u93 Z1486 93),(R Z5195 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨Z2946,Z7378,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3044 127),(R Z7507 u24 24),(R u65 Z19 65)⟩,⟨Z985,(R Z4207 u79 79),Z985,Z985⟩,⟨(R u93 Z1527 93),(R Z5225 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2236 u111 111),Z6250,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R u12 Z158 12),Z3382,(R Z7643 u24 24),(R u12 Z158 12)⟩,⟨Z1125,Z4506,Z1125,Z1125⟩,⟨Z1761,Z5358,Z1761,Z1761⟩,⟨(R u128 Z2478 128),Z6756,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3642,Z7770,(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1261 29),(R (R Z4778 u72 72) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1869,Z5532,Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z6974 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3875,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1407,(R Z4894 u72 72),Z1407,Z1407⟩,⟨(R Z2051 u39 39),Z5711,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u127 Z2822 127),Z7209,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u60 Z3078 60) u64 64),Z7525,(R u1 Z36 1)⟩,⟨Z1016,Z4266,Z1016,Z1016⟩,⟨(R u29 Z1567 29),(R Z5249 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2273,Z6422,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z227 65),Z3463,(R Z7668 u24 24),(R u65 Z227 65)⟩,⟨Z1145,Z4555,Z1145,Z1145⟩,⟨Z1819,Z5413,Z1819,Z1819⟩,⟨(R u113 Z2512 113),(R Z6818 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3719,Z7823,(R u12 Z470 12)⟩,⟨Z1323,(R Z4802 u72 72),Z1323,Z1323⟩,⟨Z1945,Z5575,Z1945,Z1945⟩,⟨Z2677,(R Z7056 u24 24),Z2677,Z2677⟩⟩,⟨⟨(R u80 Z819 80),(R Z4007 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u12 Z1425 12),Z5089,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5775,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7310,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7546,(R u65 Z68 65)⟩,⟨Z1032,Z4334,Z1032,Z1032⟩,⟨(R u80 Z1640 80),(R Z5280 u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2322 109),Z6506,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z268,Z3512,Z7703,Z268⟩,⟨Z1180,Z4675,Z1180,Z1180⟩,⟨Z1835,Z5449,Z1835,Z1835⟩,⟨(R u49 Z2529 49),Z6849,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3773,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1355,(R Z4827 u72 72),Z1355,Z1355⟩,⟨Z1969,Z5612,Z1969,Z1969⟩,⟨Z2745,(R Z7107 u24 24),Z2745,Z2745⟩⟩,⟨⟨Z894,(R Z4123 u79 79),Z894,Z894⟩,⟨(R (R Z1464 u76 76) u124 124),Z5138,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u106 Z2177 106),Z5962,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z2884 128),(R Z7340 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,Z7580,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4422,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5325,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6634,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z302,Z3589,Z7733,Z302⟩,⟨Z1229,(R Z4753 u72 72),Z1229,Z1229⟩,⟨Z1853,Z5495,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6918,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z569 12),Z3828,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1388,(R Z4853 u72 72),Z1388,Z1388⟩,⟨(R (R u103 Z2024 103) u111 111),Z5663,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2781,Z7153,Z2781,Z2781⟩⟩,⟨⟨Z934,Z4156,Z934,Z934⟩,⟨(R u93 Z1491 93),(R Z5202 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨(R u60 Z2961 60),(R Z7489 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3055 60),Z7512,(R u65 Z23 65)⟩,⟨Z991,(R Z4218 u79 79),Z991,Z991⟩,⟨(R u93 Z1531 93),(R Z5231 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2241 u111 111),Z6350,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z177,Z3393,(R Z7647 u24 24),Z177⟩,⟨Z1132,Z4518,Z1132,Z1132⟩,⟨(R Z1788 u39 39),Z5367,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2490 49),Z6771,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3651,Z7789,Z406⟩,⟨(R u93 Z1286 93),(R Z4784 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1894 u39 39),Z5540,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u60 Z2639 60),(R Z6979 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z695 u16 16),Z3879,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1411,(R Z5058 u79 79),Z1411,Z1411⟩,⟨Z2056,Z5719,Z2056,Z2056⟩,⟨(R u103 Z2829 103),(R Z7228 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3179 u64 64),Z7532,(R u1 Z40 1)⟩,⟨Z1020,Z4280,Z1020,Z1020⟩,⟨(R u93 Z1590 93),(R Z5256 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),(R Z6450 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z247,Z3488,(R Z7674 u24 24),Z247⟩,⟨Z1160,Z4571,Z1160,Z1160⟩,⟨Z1823,Z5425,Z1823,Z1823⟩,⟨(R u113 Z2516 113),(R Z6823 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3735,Z7840,(R u106 Z492 106)⟩,⟨Z1335,(R Z4808 u72 72),Z1335,Z1335⟩,⟨Z1949,Z5587,Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z7084,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4012 u72 72),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5093,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2122 109),Z5784,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2868 128),Z7314,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R u127 Z3298 127) 128),Z7552,Z87⟩,⟨Z1036,Z4351,Z1036,Z1036⟩,⟨(R u128 Z1645 128),(R Z5299 u79 79),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2329,Z6534,Z2329,Z2329⟩⟩,⟨⟨Z282,Z3531,Z7708,Z282⟩,⟨Z1186,Z4686,Z1186,Z1186⟩,⟨Z1839,Z5455,Z1839,Z1839⟩,⟨(R u113 Z2549 113),Z6857,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z530,Z3795,Z530,Z530⟩,⟨Z1359,(R Z4833 u72 72),Z1359,Z1359⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨Z2750,(R Z7113 u24 24),Z2750,Z2750⟩⟩,⟨⟨Z920,Z4131,Z920,Z920⟩,⟨(R u29 Z1470 29),Z5160,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2181 106),(R Z5982 u24 24),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2893,Z7346,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3333,Z7605,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4446,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1733 u42 42),Z5335,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 Z2365 109),Z6674,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z308,Z3614,Z7741,Z308⟩,⟨Z1236,(R Z4762 u72 72),Z1236,Z1236⟩,⟨Z1857,Z5504,Z1857,Z1857⟩,⟨(R u49 Z2588 49),(R Z6947 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z579 12),Z3842,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1392,(R Z4859 u72 72),Z1392,Z1392⟩,⟨(R (R u103 Z2029 103) u111 111),Z5670,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2785,Z7174,Z2785,Z2785⟩⟩,⟨⟨Z959,Z4175,Z959,Z959⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5208 u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2213,Z6146,Z2213,Z2213⟩,⟨(R u106 Z2991 106),Z7493,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3062 60),Z7516,(R u65 Z27 65)⟩,⟨Z998,(R Z4235 u79 79),Z998,Z998⟩,⟨(R u93 Z1535 93),(R Z5237 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2250 60),Z6370,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R Z190 u72 72),Z3433,(R Z7655 u24 24),(R Z190 u72 72)⟩,⟨Z1136,Z4534,Z1136,Z1136⟩,⟨(R u103 Z1798 103),Z5384,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2497 49),Z6795,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3672,Z7801,(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),(R Z4789 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5547,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2648 60),Z7009,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z3983 u72 72) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u12 Z1416 12),(R Z5067 u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u103 Z2061 103),Z5739,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7235 u24 24),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3183,Z7536,(R u1 Z44 1)⟩,⟨Z1024,Z4298,Z1024,Z1024⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5264 u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2302 45),(R Z6466 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z255,Z3496,(R Z7682 u24 24),Z255⟩,⟨(R Z1169 u24 24),Z4598,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1827,Z5431,Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z6832,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3759,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1344,(R Z4814 u72 72),Z1344,Z1344⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z7088,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4025 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5100,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u106 Z2166 106),Z5807,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z2875 128),(R Z7320 u24 24),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3305 128),(R Z7567 u24 24),(R u1 Z91 1)⟩,⟨Z1040,Z4379,Z1040,Z1040⟩,⟨(R u128 Z1650 128),(R Z5308 u79 79),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2337 45),Z6550,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z293,Z3542,Z7715,Z293⟩,⟨Z1194,Z4695,Z1194,Z1194⟩,⟨Z1845,Z5467,Z1845,Z1845⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3818,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1369,(R Z4839 u72 72),Z1369,Z1369⟩,⟨(R u103 Z2007 103),Z5639,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2769,Z7120,Z2769,Z2769⟩⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,⟨(R u29 Z1477 29),Z5181,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2185 106),Z6002,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2927 113),Z7370,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3341,(R Z7633 u24 24),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),Z4462,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1737 u42 42),Z5341,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2435,Z6694,Z2435,Z2435⟩⟩,⟨⟨(R Z323 u39 39),Z3618,Z7746,(R Z323 u39 39)⟩,⟨(R Z1248 u72 72),(R (R Z4768 u72 72) u79 79),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1861,Z5516,Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z6951,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3859,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1396,(R Z4866 u72 72),Z1396,Z1396⟩,⟨Z2043,Z5678,Z2043,Z2043⟩,⟨Z2794,Z7181,Z2794,Z2794⟩⟩,⟨⟨Z968,(R Z4191 u79 79),Z968,Z968⟩,⟨(R u29 Z1503 29),(R Z5212 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2219,(R Z6186 u24 24),Z2219,Z2219⟩,⟨(R u60 Z3007 60),Z7498,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3041,(R Z7504 u24 24),(R u1 Z8 1)⟩,⟨Z981,(R Z4202 u79 79),Z981,Z981⟩,⟨(R u29 Z1508 29),(R Z5220 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2230,Z6238,Z2230,Z2230⟩⟩,⟨⟨(R u12 Z149 12),Z3372,(R Z7638 u24 24),(R u12 Z149 12)⟩,⟨(R Z1121 u24 24),Z4495,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u106 Z1753 106),Z5352,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6748,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z357,Z3635,Z7760,Z357⟩,⟨(R Z1253 u72 72),(R (R Z4773 u72 72) u79 79),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1866,Z5527,Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z6957,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3868,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1404,(R Z4889 u72 72),Z1404,Z1404⟩,⟨Z2048,Z5700,Z2048,Z2048⟩,⟨Z2817,Z7206,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u60 Z3074 60) u64 64),Z7522,(R u65 Z32 65)⟩,⟨Z1009,Z4254,Z1009,Z1009⟩,⟨(R u29 Z1556 29),(R Z5245 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6390,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,(R Z7663 u24 24),(R u1 Z195 1)⟩,⟨Z1142,Z4547,Z1142,Z1142⟩,⟨(R u103 Z1810 103),Z5406,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2509 113),Z6807,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3691,Z7818,(R u12 Z460 12)⟩,⟨Z1317,(R Z4797 u72 72),Z1317,Z1317⟩,⟨Z1937,Z5557,Z1937,Z1937⟩,⟨Z2673,Z7039,Z2673,Z2673⟩⟩,⟨⟨(R Z746 u16 16),(R Z4002 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u12 Z1421 12),Z5079,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2070,Z5757,Z2070,Z2070⟩,⟨Z2852,Z7307,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 (R u127 Z3242 127) 128),Z7542,(R u65 Z65 65)⟩,⟨Z1029,Z4322,Z1029,Z1029⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5273 u79 79),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2314 109),(R Z6482 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z262,Z3505,Z7697,Z262⟩,⟨Z1175,Z4607,Z1175,Z1175⟩,⟨Z1832,Z5441,Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z6842,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3764,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1350,(R Z4821 u72 72),Z1350,Z1350⟩,⟨Z1966,Z5603,Z1966,Z1966⟩,⟨Z2736,Z7093,Z2736,Z2736⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4035 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1460 u76 76),Z5123,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u106 Z2174 106),Z5858,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2880 128),(R Z7336 u24 24),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3318,(R Z7573 u24 24),(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),Z4413,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5318,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2358 109),Z6606,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z298,Z3572,Z7724,Z298⟩,⟨Z1199,Z4714,Z1199,Z1199⟩,⟨Z1850,Z5476,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6890,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3825,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1383,(R Z4847 u72 72),Z1383,Z1383⟩,⟨(R u103 Z2016 103),Z5653,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2778,Z7145,Z2778,Z2778⟩⟩,⟨⟨Z931,Z4152,Z931,Z931⟩,⟨(R u93 Z1487 93),(R Z5196 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2197,Z6046,Z2197,Z2197⟩,⟨(R u60 Z2947 60),Z7379,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3045,(R Z7508 u24 24),(R u65 Z20 65)⟩,⟨Z986,(R Z4210 u79 79),Z986,Z986⟩,⟨(R u93 Z1528 93),(R Z5226 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2237 u111 111),Z6254,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R u12 Z159 12),Z3384,(R Z7644 u24 24),(R u12 Z159 12)⟩,⟨Z1127,Z4507,Z1127,Z1127⟩,⟨Z1765,Z5359,Z1765,Z1765⟩,⟨(R u80 Z2479 80),Z6757,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3644,Z7771,(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1267 29),(R (R Z4779 u72 72) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1870,Z5533,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R Z6975 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z671,Z3876,Z671,Z671⟩,⟨Z1408,(R Z4896 u72 72),Z1408,Z1408⟩,⟨(R Z2052 u39 39),Z5712,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2823 103),Z7211,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 (R u29 Z3115 29) 45),Z7528,(R u1 Z37 1)⟩,⟨Z1017,Z4270,Z1017,Z1017⟩,⟨(R u93 Z1580 93),(R Z5252 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u106 Z2279 106),Z6426,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R Z7669 u24 24),(R u65 Z232 65)⟩,⟨Z1146,Z4556,Z1146,Z1146⟩,⟨Z1820,Z5418,Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R Z6819 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3721,Z7825,(R u12 Z471 12)⟩,⟨Z1327,(R Z4803 u72 72),Z1327,Z1327⟩,⟨Z1946,Z5577,Z1946,Z1946⟩,⟨(R Z2678 u124 124),Z7060,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4009 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u60 Z1426 60),Z5090,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5777,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7311,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R u127 Z3292 127) 128),Z7547,(R u65 Z69 65)⟩,⟨Z1033,Z4336,Z1033,Z1033⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5281 u79 79),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2324 109),Z6510,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z269,Z3524,Z7705,Z269⟩,⟨Z1181,Z4678,Z1181,Z1181⟩,⟨Z1836,Z5450,Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z6850,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z524,Z3774,Z524,Z524⟩,⟨Z1356,(R Z4828 u72 72),Z1356,Z1356⟩,⟨Z1971,Z5613,Z1971,Z1971⟩,⟨Z2746,(R Z7110 u24 24),Z2746,Z2746⟩⟩,⟨⟨Z906,Z4126,Z906,Z906⟩,⟨(R (R Z1465 u76 76) u124 124),Z5148,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u106 Z2178 106),Z5966,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2885,(R Z7341 u24 24),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3323,Z7582,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4426,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5327,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6638,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z303,Z3591,Z7734,Z303⟩,⟨Z1231,(R Z4757 u72 72),Z1231,Z1231⟩,⟨Z1854,Z5497,Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R Z6920 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z573 12),Z3829,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1389,(R Z4854 u72 72),Z1389,Z1389⟩,⟨(R (R u103 Z2025 103) u111 111),Z5666,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2782,Z7155,Z2782,Z2782⟩⟩,⟨⟨Z936,Z4166,Z936,Z936⟩,⟨(R u93 Z1493 93),(R Z5203 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2210,(R Z6122 u24 24),Z2210,Z2210⟩,⟨(R Z2971 u42 42),Z7490,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3056 60),Z7513,(R u65 Z24 65)⟩,⟨Z992,(R Z4219 u79 79),Z992,Z992⟩,⟨(R u93 Z1532 93),(R Z5233 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2242,(R Z6354 u24 24),Z2242,Z2242⟩⟩,⟨⟨Z183,Z3395,(R Z7652 u24 24),Z183⟩,⟨Z1133,Z4519,Z1133,Z1133⟩,⟨Z1789,Z5369,Z1789,Z1789⟩,⟨(R u49 Z2491 49),Z6772,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3656,Z7797,(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),(R Z4785 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5542,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2645 60),(R Z6980 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u80 Z708 80),Z3881,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1412,(R Z5060 u79 79),Z1412,Z1412⟩,⟨(R u103 Z2057 103),Z5720,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7229 u24 24),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3180 u64 64),Z7533,(R u1 Z41 1)⟩,⟨Z1021,Z4290,Z1021,Z1021⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5258 u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2299 45),(R Z6454 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z249,Z3489,(R Z7678 u24 24),Z249⟩,⟨Z1165,Z4575,Z1165,Z1165⟩,⟨Z1824,Z5426,Z1824,Z1824⟩,⟨(R u113 Z2517 113),Z6829,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3737,Z7844,(R u106 Z495 106)⟩,⟨Z1336,(R Z4809 u72 72),Z1336,Z1336⟩,⟨Z1950,Z5589,Z1950,Z1950⟩,⟨Z2705,Z7085,Z2705,Z2705⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4014 u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u12 Z1430 12),Z5096,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2128 109),Z5802,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 Z2871 128),Z7315,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨Z88,(R u128 (R u127 Z3299 127) 128),Z7555,Z88⟩,⟨Z1037,Z4352,Z1037,Z1037⟩,⟨(R u80 Z1646 80),(R Z5301 u79 79),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2331 45),Z6538,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z290,Z3533,Z7710,Z290⟩,⟨Z1187,Z4687,Z1187,Z1187⟩,⟨Z1840,Z5458,Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z6858,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z531,Z3799,Z531,Z531⟩,⟨Z1360,(R Z4834 u72 72),Z1360,Z1360⟩,⟨Z1976,Z5621,Z1976,Z1976⟩,⟨Z2752,(R Z7114 u24 24),Z2752,Z2752⟩⟩,⟨⟨Z921,Z4134,Z921,Z921⟩,⟨(R u29 Z1473 29),Z5161,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2182 106),Z5986,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2895 49),Z7348,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3335,Z7607,(R u65 Z126 65)⟩,⟨Z1091,Z4450,Z1091,Z1091⟩,⟨(R Z1734 u42 42),Z5336,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 Z2383 45),Z6678,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z314,Z3615,Z7742,Z314⟩,⟨Z1238,(R Z4763 u72 72),Z1238,Z1238⟩,⟨Z1858,Z5510,Z1858,Z1858⟩,⟨(R u49 Z2589 49),Z6948,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z580 12),Z3847,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1393,(R Z4862 u72 72),Z1393,Z1393⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨Z2786,(R Z7176 u24 24),Z2786,Z2786⟩⟩,⟨⟨Z960,Z4182,Z960,Z960⟩,⟨Z1500,(R Z5209 u79 79),Z1500,Z1500⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R u106 Z2992 106),Z7494,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z3066 60),Z7517,(R u65 Z28 65)⟩,⟨Z999,(R Z4238 u79 79),Z999,Z999⟩,⟨(R u93 Z1536 93),(R Z5238 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u12 Z2251 12),Z6374,(R u12 Z2251 12),(R u12 Z2251 12)⟩⟩,⟨⟨(R Z191 u76 76),Z3434,(R Z7658 u24 24),(R Z191 u76 76)⟩,⟨Z1137,Z4535,Z1137,Z1137⟩,⟨Z1800,Z5385,Z1800,Z1800⟩,⟨(R u49 Z2505 49),Z6798,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,Z7803,(R u65 Z446 65)⟩,⟨Z1304,(R Z4790 u72 72),Z1304,Z1304⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5549,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2651,Z7011,Z2651,Z2651⟩⟩,⟨⟨(R u80 Z712 80),(R Z3986 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u60 Z1417 60),(R Z5068 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u103 Z2062 103),Z5741,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2840,Z7240,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3195 128),Z7537,(R u1 Z45 1)⟩,⟨Z1025,Z4306,Z1025,Z1025⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5266 u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2303 45),(R Z6470 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z256,Z3498,Z7688,Z256⟩,⟨(R Z1170 u24 24),Z4599,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨Z2522,Z6833,Z2522,Z2522⟩⟩,⟨⟨(R Z506 u76 76),Z3760,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1345,(R Z4815 u72 72),Z1345,Z1345⟩,⟨Z1961,Z5596,Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z7089,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4026 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1440,Z5109,Z1440,Z1440⟩,⟨(R u106 Z2170 106),Z5809,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2876,(R Z7332 u24 24),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3306 128),(R Z7568 u24 24),(R u1 Z92 1)⟩,⟨Z1041,Z4386,Z1041,Z1041⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5313,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2338 45),Z6574,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3559,Z7716,(R Z294 u72 72)⟩,⟨Z1195,Z4696,Z1195,Z1195⟩,⟨Z1846,Z5468,Z1846,Z1846⟩,⟨(R u113 Z2554 113),Z6875,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3820,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1370,(R Z4840 u72 72),Z1370,Z1370⟩,⟨(R u103 Z2009 103),Z5641,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2770,Z7121,Z2770,Z2770⟩⟩,⟨⟨Z926,Z4146,Z926,Z926⟩,⟨(R u29 Z1483 29),Z5183,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2186 106),Z6006,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2933 113),Z7372,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R Z7634 u24 24),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),Z4470,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u106 Z1749 106),Z5346,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2456 u64 64),(R Z6719 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3619,Z7748,(R u103 Z342 103)⟩,⟨Z1249,(R (R Z4769 u72 72) u79 79),Z1249,Z1249⟩,⟨Z1862,Z5517,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z6952,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3860,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1400,(R Z4870 u72 72),Z1400,Z1400⟩,⟨Z2044,Z5693,Z2044,Z2044⟩,⟨(R Z2809 u63 63),Z7202,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z969,(R Z4194 u79 79),Z969,Z969⟩,⟨(R u29 Z1504 29),(R Z5213 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨(R u60 Z3008 60),Z7499,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40651 ok40651)
