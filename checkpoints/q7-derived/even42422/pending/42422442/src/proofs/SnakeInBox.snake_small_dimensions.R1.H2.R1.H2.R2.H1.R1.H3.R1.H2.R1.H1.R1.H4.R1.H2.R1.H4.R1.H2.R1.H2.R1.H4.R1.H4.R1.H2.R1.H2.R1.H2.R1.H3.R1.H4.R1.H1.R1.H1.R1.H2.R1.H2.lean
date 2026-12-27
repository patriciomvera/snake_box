import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s42233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358983) (lf 9529917454) (lf 57349)) (node (lf 1253401) (lf 963865988708352046) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 9371720695450234617886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5704851481) (lf 1130537656821645332) (lf 5704851481) (lf 5704851481))) (node (node (lf 13355835527) (lf 3359031) (lf 1153055655092715542) (lf 13355835527)) (node (lf 10773348927599370608674) (lf 1144030862041055267) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 7822239238048180518958) (lf 12953575583) (lf 12953575583)) (node (lf 876611) (lf 1130511269615927332) (lf 876611) (lf 876611))) (node (node (lf 1171471) (lf 3211631) (lf 135256305746036) (lf 1171471)) (node (lf 26941055082509) (lf 8265006115321614434320) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 116561118134336) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1130512371275055172) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 864780748853870616) (lf 1220629) (lf 1220629)) (node (lf 106114751783057) (lf 109961363914776) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712329) (lf 747682759690207244) (lf 1712329) (lf 1712329)) (node (lf 13798732086115580952630) (lf 90169080578056) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1597573) (lf 3490067) (lf 1153029266276384782) (lf 1597573)) (node (lf 10268885128) (lf 1144013272338382900) (lf 10268885128) (lf 10268885128)) (node (lf 11584834534455200006170) (lf 7379562407478526738462) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 1044920335768289302) (lf 1810525) (lf 1810525))) (node (node (lf 9731907719) (lf 3473729) (lf 114360350015526) (lf 9731907719)) (node (lf 56628540203047) (lf 5756068777307456864272) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187618913452080) (lf 116559910174766) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 882796796832153638) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745239183) (lf 3309943) (lf 1153030367264423972) (lf 11745239183)) (node (lf 130304812916909) (lf 6641530511643681980440) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028745) (lf 9371909876321398472788) (lf 7047028745) (lf 7047028745)) (node (lf 7315742765) (lf 1044943975603830854) (lf 7315742765) (lf 7315742765))) (node (node (lf 86321931657349) (lf 900805692213190684) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308920467) (lf 7379472334386467536924) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 140754333827084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896681) (lf 1107960283043135496) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 17181081620) (lf 4630618117)) (node (lf 103914386137229) (lf 900825483422752832) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 7822203208151649861676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 458779) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3293515) (lf 13288128568) (lf 9597722763)) (node (lf 11208532105) (lf 6346391609265000529936) (lf 11208532105) (lf 11208532105)) (node (lf 1613893) (lf 7822320306140008218676) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 140754334040102) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 3473791) (lf 1153056756349190192) (lf 26939175837705)) (node (lf 61026049810471) (lf 9371657641756916432920) (lf 61026049810471) (lf 61026049810471)) (node (lf 1486246156182241290) (lf 10402988040) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17114718383) (lf 1130538760359821392) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 864780749256523806) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 936833944174329870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884563640382) (lf 82472767504396) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 6125057705276382412822) (lf 1543577607)) (node (lf 999886538786652302) (lf 963880284506996808) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058205) (lf 105564659515436) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 15973179502) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95117487743115) (lf 3514795) (lf 129755660517446) (lf 95117487743115)) (node (lf 3154485291) (lf 7822203192758487072784) (lf 3154485291) (lf 3154485291)) (node (lf 56630687883271) (lf 7896107283534492270646) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798631) (lf 1107982275759226928) (lf 7986798631) (lf 7986798631))) (node (node (lf 792713258540826760) (lf 954842291477176336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715651750) (lf 7896017195049270280216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1130533257969762312) (lf 16040730823) (lf 16040730823)) (node (lf 16443662549) (lf 1130538762775740532) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834823) (lf 878297596391964716) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 7896161312436369653788) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1130493676355878932) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358772929) (lf 9002749775282748817420) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 90119) (lf 3260681) (lf 127552879132686) (lf 90119)) (node (lf 31337759301641) (lf 1144009973803499566) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 8264925058224903012382) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 738675561106538518) (lf 761883) (lf 761883))) (node (node (lf 7305658333200028598407) (lf 3211577) (lf 107763145932836) (lf 7305658333200028598407)) (node (lf 12148121765) (lf 14362632278) (lf 12148121765) (lf 12148121765)) (node (lf 17114325175) (lf 9371765740242601426990) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750407) (lf 3309935) (lf 8560036937906308562980) (lf 25840603750407)) (node (lf 59926403915789) (lf 7896107262643771342864) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028807) (lf 9371909865326282195008) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1130531062973005892) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004497941) (lf 954846689523949592) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 9371900836136794882072) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 137998104985612) (lf 14027399313) (lf 14027399313)) (node (lf 17114783975) (lf 108860778528776) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 3211543) (lf 6051207677487115059220) (lf 1597575)) (node (lf 253979) (lf 900819985864613942) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 9371810767442782191646) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 1130537656955863062) (lf 761941) (lf 761941))) (node (node (lf 84122371432581) (lf 3178821) (lf 135251071254566) (lf 84122371432581)) (node (lf 10847144907794593103878) (lf 6715299469142098378768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151792) (lf 9371909855430677545006) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 936839992360697894) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3219847) (lf 140748628885542) (lf 96217938911367)) (node (lf 8707709976289488486564) (lf 7895909108658213191704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 123159664394326) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 1130534361642156102) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235077) (lf 1008892084880957468) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 6715398554930970476572) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 16845488142) (lf 5704818709) (lf 5704818709)) (node (lf 16510779624) (lf 1153029265873731592) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 1153035863748902932) (lf 9463472261)) (node (lf 990895282651873428) (lf 1008911880586788928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 7379508371979579588652) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 13154607172) (lf 15101321431) (lf 15101321431))) (node (node (lf 15944059559947) (lf 3178841) (lf 15972810808) (lf 15944059559947)) (node (lf 15637733513) (lf 7379409277394614468624) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 9371846808334429126708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130511270421233712) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035244958226898321416) (lf 878285499884830736) (lf 140753058463800) (lf 10035244958226898321416)) (node (lf 91277957943850287122169894) (lf 94568200896536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906611409) (lf 747682759421771784) (lf 15906611409) (lf 15906611409)) (node (lf 16577896691) (lf 1071984265065775208) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 954852741804097566) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098981675319574692) (lf 100066027552796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 141304358953183) (lf 91268860657676) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 8560027923010472411158) (lf 2617368583)) (node (lf 1335331) (lf 1144024267454660680) (lf 1335331) (lf 1335331)) (node (lf 4362592311) (lf 8265096202707324796972) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 16509747227) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11610988683) (lf 3228003) (lf 17181491270) (lf 11610988683)) (node (lf 11611234443) (lf 9371729694952907980816) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 9371900852629469298742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 107762541953080) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256136) (lf 9663963152) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781505959233624260750) (lf 7379517368183718068248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845511) (lf 1130537656016338952) (lf 16040845511) (lf 16040845511)) (node (lf 16443416757) (lf 6493884492663606050824) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171532435) (lf 864785690951942188) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 8265105201110486532124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 85222083723284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 9002803818478277361676) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 135249460641806) (lf 155659)) (node (lf 1677893641) (lf 900818892459933748) (lf 1677893641) (lf 1677893641)) (node (lf 1405158271937314840) (lf 8264952079822667284510) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 792718756635082774) (lf 2056413) (lf 2056413))) (node (node (lf 40133852274697) (lf 3440955) (lf 129753378816036) (lf 40133852274697)) (node (lf 15369412773) (lf 15033172003) (lf 15369412773) (lf 15369412773)) (node (lf 9371810785588483047582) (lf 105564793733166) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 1130537657895387172) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3195253) (lf 882795691481956388) (lf 87420906365067)) (node (lf 97318390292645) (lf 116557896908816) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908937) (lf 1098986071620747332) (lf 1908937) (lf 1908937))) (node (node (lf 46732801187861) (lf 10939990040) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405331) (lf 9371954879332323426328) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 936833944040112140) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 135249057988616) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 9932570644) (lf 7158066364012550996100)) (node (lf 1302683) (lf 963870381587324982) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 116558836432926) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 11006148635) (lf 1843421) (lf 1843421))) (node (node (lf 10268844169) (lf 3342661) (lf 108863462883376) (lf 10268844169)) (node (lf 12282290311) (lf 7895891089861657165840) (lf 12282290311) (lf 12282290311)) (node (lf 140750441906352) (lf 7379517383576880857140) (lf 140750441906352) (lf 140750441906352)) (node (lf 7315693605) (lf 1130533259983028262) (lf 7315693605) (lf 7315693605))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 1153051258119880742) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 6346391613663047041048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 2056219) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291503) (lf 140754334302278) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864357) (lf 7895990175650529263644) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 1130494775464869902) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056435) (lf 1153051256106614792) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 96767089967126) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 12885450816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499765) (lf 98967589650476) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 16845946950) (lf 1827031) (lf 1827031))) (node (node (lf 24740957921293) (lf 3359067) (lf 108864805060676) (lf 24740957921293)) (node (lf 15637815433) (lf 6715389541134645952528) (lf 15637815433) (lf 15637815433)) (node (lf 13490495621) (lf 117659824472116) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 1130517867491098672) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 878297594512916496) (lf 1153055658179723332) (lf 79724190736521)) (node (lf 105015240155303) (lf 7822203197156533583896) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832672909) (lf 882790748243132424) (lf 14832672909) (lf 14832672909)) (node (lf 16309182643) (lf 1108013062084804712) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517438318590189256710) (lf 963857187447791646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319459988) (lf 8265006121918684200988) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7986667591) (lf 1107970730014720014) (lf 7986667591) (lf 7986667591)) (node (lf 140204310388927) (lf 108861046964236) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 6494001593950499291158) (lf 4765048839)) (node (lf 417827) (lf 963886874261880899) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 117659287601196) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 2097307) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 3211625) (lf 17181573200) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 8264952072126085890064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 139650191573046) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 114359611818040) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422740499) (lf 1144003925214478352) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622097) (lf 7379562404179991855128) (lf 35737416622097) (lf 35737416622097)) (node (lf 122059750949006) (lf 140754333794312) (lf 122059750949006) (lf 122059750949006)) (node (lf 69826975260759) (lf 78074452492296) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 954857684640227372) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 9371954881531346681884) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 1130512368053829652) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 1153051256375050252) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 7231862345302922264590) (lf 1106053)) (node (lf 84122774184073) (lf 954862082686738484) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 1130511268676403222) (lf 1826971) (lf 1826971))) (node (node (lf 9740205143286557491204) (lf 3350935) (lf 96768163708966) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 1144037461594194016) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 109962840309806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 140754334023716) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387271) (lf 3162487) (lf 1107975676205924388) (lf 96216999387271)) (node (lf 103915728511141) (lf 139647641436176) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 9371909869724328706120) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 140750642962500) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 774708756574732316) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 86871887822876) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 7305658325498614562824) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 127553281785876) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 12214362166) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 123155906297886) (lf 2056371) (lf 2056371)) (node (lf 1810589) (lf 16845684774) (lf 1810589) (lf 1810589))) (node (node (lf 7379382255801213173892) (lf 3260743) (lf 134152230699056) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 7822122127965194256400) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 7896071253637961613364) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130537658029604902) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3359103) (lf 1153029268558086192) (lf 44531361898509)) (node (lf 26941189316623) (lf 7822131139562495524888) (lf 26941189316623) (lf 26941189316623)) (node (lf 936859236700815496) (lf 1130481580922486792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 1071971070926241872) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957885309074) (lf 810737553727979550) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 7379508363183486566428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 882790748645785614) (lf 121510330671253) (lf 121510330671253)) (node (lf 208914457788476) (lf 6493893502061884063756) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 114359276273686) (lf 13221666949)) (node (lf 10551960982613777367054) (lf 954873077803057219) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559221) (lf 8264961094718503436332) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 15570526312) (lf 1826975) (lf 1826975))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 135253084520516) (lf 9887652990688889487364)) (node (lf 127554490237064) (lf 94567664025616) (lf 127554490237064) (lf 127554490237064)) (node (lf 14295801989) (lf 139650057355316) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 1130533260654116912) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697059465) (lf 878307490117713936) (lf 1153052360450097232) (lf 114908697059465)) (node (lf 131403519221903) (lf 9371729699350954491928) (lf 131403519221903) (lf 131403519221903)) (node (lf 129756332327052) (lf 936833943771676680) (lf 129756332327052) (lf 129756332327052)) (node (lf 7852679221) (lf 1099009161364930670) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879251) (lf 10603749406) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 7896107269240841109532) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426780905495) (lf 9932333076) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099197104318) (lf 134149814779916) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 1153018271696814102) (lf 11208302727)) (node (lf 1466531) (lf 14227767331) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 7822230230848925761582) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 792723704772952100) (lf 827427) (lf 827427))) (node (node (lf 10537246853) (lf 3178861) (lf 135255768875116) (lf 10537246853)) (node (lf 59926672416811) (lf 7822239221555506102288) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 138004682096696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 774708756306296856) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 105563317338136) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 698140415009931276) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 1153002877594271752) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551489900690) (lf 810743601377476654) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 855784546461073558) (lf 6715389548831227346974) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510272537) (lf 1130533258775068692) (lf 6510272537) (lf 6510272537)) (node (lf 3350935) (lf 1153003977508569102) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 107761669537806) (lf 90117)) (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 6715398556030482104350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510157849) (lf 1130538756333289492) (lf 6510157849) (lf 6510157849))) (node (node (lf 11208417415) (lf 3408183) (lf 91270471270436) (lf 11208417415)) (node (lf 10773348923200854310916) (lf 1144030862041055299) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 7896026214343152943150) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 891802896575283236) (lf 942147) (lf 942147))) (node (node (lf 17043571204107) (lf 3244399) (lf 17181868148) (lf 17043571204107)) (node (lf 59926672416805) (lf 105562780467216) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416071) (lf 9371900858127027437632) (lf 5436416071) (lf 5436416071)) (node (lf 1621353597059760200) (lf 936856485035114564) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 15944596496403) (lf 864774695835664408) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953460909) (lf 9371846792941266337816) (lf 12953460909) (lf 12953460909)) (node (lf 1843409) (lf 1130494775330652172) (lf 1843409) (lf 1843409)) (node (lf 17114783987) (lf 96766150443016) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1138823) (lf 3277077) (lf 1153035863346249742) (lf 1138823)) (node (lf 10268868744) (lf 1144013269854871604) (lf 10268868744) (lf 10268868744)) (node (lf 1564861) (lf 7822284265248361283614) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130531059885998102) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778631) (lf 3506497) (lf 129753513033766) (lf 10268778631)) (node (lf 56628003266567) (lf 5829855753602429288464) (lf 56628003266567) (lf 56628003266567)) (node (lf 141300197744817) (lf 9371900848231422787630) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3342711) (lf 792724797640802342) (lf 96217938911371)) (node (lf 130304007577741) (lf 6715317487938654404632) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 123159530176596) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693613) (lf 1130531063107223622) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516339658901) (lf 900827138327379996) (lf 99516339658901) (lf 99516339658901)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 698140415144149006) (lf 1744981) (lf 1744981)) (node (lf 17249001705) (lf 140746615619592) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 738671706507608084) (lf 2483200005)) (node (lf 121506572181645) (lf 900827140743299136) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 1269816) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3178833) (lf 13959299128) (lf 11476787339)) (node (lf 15637733541) (lf 6420178585559972954128) (lf 15637733541) (lf 15637733541)) (node (lf 11953940565910847266882) (lf 7896107282434980642868) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 96760781733915) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3506559) (lf 140750642249784) (lf 44531361882121)) (node (lf 61026049810447) (lf 6641602569237720039448) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832771269) (lf 16845438984) (lf 14832771269) (lf 14832771269)) (node (lf 1144045712696983726) (lf 140751448268880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650343447) (lf 864777994370547742) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 9371756723147742019612) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 1044920335231418382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 6051207673089068548108) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 738672806019235862) (lf 2617319431)) (node (lf 999903581552459926) (lf 13423108168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12684992669) (lf 7822320301741961707564) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 16846274670) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731940491) (lf 3539297) (lf 130855172161606) (lf 9731940491)) (node (lf 7181033515) (lf 7895990169053459496976) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504451858498) (lf 109963377180726) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1130538758212337712) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 954842291477438480) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781442908838841073806) (lf 8264952076524132401176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1071941932593037320) (lf 14027382927) (lf 14027382927)) (node (lf 16443662517) (lf 140753864188020) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879239) (lf 810742501865848876) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258023) (lf 8265096193911231774748) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 747682760227078164) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 1153011673955860492) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 129751902421006) (lf 155655)) (node (lf 1677910025) (lf 819754099167117364) (lf 1677910025) (lf 1677910025)) (node (lf 35737953542169) (lf 95668115193886) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765570287955020955674) (lf 1130493676490096662) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 1122313) (lf 3277113) (lf 108862657576996) (lf 1122313)) (node (lf 11611185285) (lf 14362001475) (lf 11611185285) (lf 11611185285)) (node (lf 12819226783) (lf 7379562416274619760686) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163))) (node (node (lf 81604190059559036492267526) (lf 3342703) (lf 1153012775078117412) (lf 81604190059559036492267526)) (node (lf 90671650296583557193433100) (lf 109960827043856) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899528713) (lf 123158187999296) (lf 4899528713) (lf 4899528713)) (node (lf 1908967) (lf 1130533261996294212) (lf 1908967) (lf 1908967))) (node (node (lf 46731190542357) (lf 963853888912908312) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 117657945423896) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 882790748511567884) (lf 15101206673) (lf 15101206673)) (node (lf 17114783959) (lf 114358336749576) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204363) (lf 3277079) (lf 90169885884436) (lf 1204363)) (node (lf 221203) (lf 900827140072210486) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 7822320294045380313118) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 1130538756467507222) (lf 6241820701) (lf 6241820701))) (node (node (lf 10268778629) (lf 3195205) (lf 17181229094) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 7084234350616960499728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140750441922748) (lf 123156980039726) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 1130517866820010022) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480967) (lf 3375485) (lf 1153029267886997542) (lf 10671480967)) (node (lf 8707655931444491223180) (lf 8264843990133075312664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 9371954913417183887446) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833233580) (lf 1098987171132375110) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136316053) (lf 1008913529384468508) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412517) (lf 7084333436405832597532) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 738675560569667598) (lf 7852433429) (lf 7852433429)) (node (lf 17181884648) (lf 1153030365385375752) (lf 17181884648) (lf 17181884648)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 1153055654958497812) (lf 10000343173)) (node (lf 990895282651873420) (lf 1008913531800387648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532541) (lf 7822230229749414133804) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 16845930564) (lf 1843423) (lf 1843423))) (node (node (lf 24740957888523) (lf 3211609) (lf 16375513144) (lf 24740957888523)) (node (lf 11879620745) (lf 7822131135164449013776) (lf 11879620745) (lf 11879620745)) (node (lf 11953940565910645915652) (lf 116560312827956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 891809493645049904) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 711647910458277904) (lf 1153030369411907652) (lf 10035389090457605750796)) (node (lf 91277957880799342247591950) (lf 9371720692151699734552) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14832771213) (lf 1130494775062216712) (lf 14832771213) (lf 14832771213)) (node (lf 16443662547) (lf 1130534363923857512) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 954849988058832926) (lf 47830836371475) (lf 47830836371475)) (node (lf 1098981675319574676) (lf 9371765730346996776988) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5839151175) (lf 1130534357884059662) (lf 5839151175) (lf 5839151175)) (node (lf 141304358953151) (lf 96766418878476) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 8781388851895389683734) (lf 4764852231)) (node (lf 303139) (lf 1144024264971190339) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 116559775957036) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 16510050422) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321394720901) (lf 3260771) (lf 127557308317776) (lf 86321394720901)) (node (lf 15772000427) (lf 7084360451406527102992) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 117659958689846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 138001863180344) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248239752) (lf 10939924496) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1450033) (lf 7822239225953552613400) (lf 1450033) (lf 1450033)) (node (lf 14966907023) (lf 1130538755527983112) (lf 14966907023) (lf 14966907023)) (node (lf 134705544077493) (lf 7674476113383164837896) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 117658213859356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 137998641856532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 1153018271025725452) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 17181032462) (lf 286739)) (node (lf 3825410069) (lf 900818886352986164) (lf 3825410069) (lf 3825410069)) (node (lf 516157) (lf 98966650126366) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1130500273559961622) (lf 1810587) (lf 1810587))) (node (node (lf 9739988966106397196292) (lf 3473723) (lf 134151425392676) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 15033720928) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 7822320302841473335342) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1107975678689460260) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 3228021) (lf 891802890870915108) (lf 96216999387275)) (node (lf 97318390292621) (lf 9371900831738748370960) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 116561655005256) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1130537660042870852) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 10201096216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7717969971) (lf 139648178307096) (lf 7717969971) (lf 7717969971)) (node (lf 5839151123) (lf 1044920335097200652) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 17180983304) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3391773) (lf 107762072190996) (lf 1089541)) (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 9371900839435329765406) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 11007123492) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187435657) (lf 3162439) (lf 114361021104176) (lf 110511187435657)) (node (lf 15503646887) (lf 83572547584016) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 7896026217641687826484) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1071947981182058534) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3473789) (lf 1153055656166457382) (lf 1187857)) (node (lf 1433647) (lf 6641539518842936737816) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 698134917183275016) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648378493627318318) (lf 1044949473161969744) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864341) (lf 8264925057125391384604) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 792718756098211854) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 1153052355618258952) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 10066788374) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 1144019869408149568) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 9371756731943835041836) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 13959913552) (lf 17114587351) (lf 17114587351))) (node (node (lf 24740957888517) (lf 3391835) (lf 114362363281476) (lf 24740957888517)) (node (lf 96768164659336) (lf 7379472327789397770256) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111478853765) (lf 9371909858729212428340) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 1044931880975925296) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015053) (lf 810737552788455440) (lf 1153035867104346182) (lf 97316511015053)) (node (lf 97318524477583) (lf 7895990173451506008088) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906414733) (lf 1130511267736879112) (lf 15906414733) (lf 15906414733)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546404981246148614) (lf 1008895937332641822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 1130538755930636302) (lf 5839052823) (lf 5839052823)) (node (lf 9445881521099734106334) (lf 114358605185036) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79187223900077411688054791) (lf 3178801) (lf 7305658333195195957270) (lf 79187223900077411688054791)) (node (lf 1351843) (lf 963886881576763476) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 9371909854331165917228) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 2097403) (lf 876645) (lf 876645))) (node (node (lf 10537279629) (lf 3260777) (lf 135255500439656) (lf 10537279629)) (node (lf 1417261) (lf 98965710602256) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 7822320312737077985344) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 138002668585016) (lf 16577781959) (lf 16577781959))) (node (node (lf 82814444134824463330082835) (lf 734172511369134104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416605713) (lf 7822284261949826400280) (lf 35737416605713) (lf 35737416605713)) (node (lf 130855843971214) (lf 698136016963354636) (lf 130855843971214) (lf 130855843971214)) (node (lf 69826975260727) (lf 6493893499862860808200) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 1008900885470511148) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 139648446742556) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167561) (lf 936833944576983060) (lf 5839167561) (lf 5839167561)) (node (lf 3285391) (lf 1153055654421626892) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 7305649321597894688782) (lf 1138821)) (node (lf 84122707067016) (lf 963869282075697204) (lf 84122707067016) (lf 84122707067016)) (node (lf 516139) (lf 8264961087021922041886) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 891797948437413910) (lf 2056403) (lf 2056403))) (node (node (lf 9740205143287027277830) (lf 3375425) (lf 11140530214) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 9371846805035894243374) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 792724804284579878) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3211639) (lf 140748494667812) (lf 9731956871)) (node (lf 97318390243469) (lf 5829873772398985314328) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 123158724870216) (lf 7047094345) (lf 7047094345)) (node (lf 16040943787) (lf 140754334285892) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 9371657643955939688476) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1107970729880502284) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 1153012773199069192) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 130851816718356) (lf 4630585349)) (node (lf 10478164998020038606868) (lf 13087719478) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 9371954882630858309662) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 11811553307) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3293511) (lf 135251742343216) (lf 1138699)) (node (lf 127005338427527) (lf 8264843985735028801552) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1107976778201088038) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3383707) (lf 1153030368069730352) (lf 26939175854089)) (node (lf 61026184060967) (lf 7895918115857467949080) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 698139315229851656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718439) (lf 1130534362313244752) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230218758660702340) (lf 810734798842003486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 7822230220953321111580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1130511268139532302) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711431637323710524) (lf 1152999579327774732) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 127553416003606) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 954873085252239432) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 100067101294636) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 16846225512) (lf 17114587295) (lf 17114587295))) (node (node (lf 9887652997285959254020) (lf 3375457) (lf 17181474884) (lf 9887652997285959254020)) (node (lf 127555161342088) (lf 9371720687753653223440) (lf 127555161342088) (lf 127555161342088)) (node (lf 15369543813) (lf 7822284278442500816950) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 1071953478740197424) (lf 7449927751) (lf 7449927751))) (node (node (lf 114910844559503) (lf 900809545336029200) (lf 1153055658985029712) (lf 114910844559503)) (node (lf 131403384971407) (lf 7084360455804573614104) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137731724) (lf 1130517864806744072) (lf 129757137731724) (lf 129757137731724)) (node (lf 7852564533) (lf 1130537662861443182) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421443301511) (lf 1144003926154002462) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 8265042150715703230492) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 10403086356) (lf 135804116164807) (lf 135804116164807)) (node (lf 9408965512754617893054) (lf 135249326424076) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 1153029266813255702) (lf 13355786375)) (node (lf 1351717) (lf 14228414548) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 8264952088618760306734) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 90170355810340) (lf 942183) (lf 942183))) (node (node (lf 11610988677) (lf 3244397) (lf 17181802604) (lf 11610988677)) (node (lf 24741897609229) (lf 8264961079325340647440) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 9371846814931498893376) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 138005084799032) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 810737553325326360) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526737) (lf 9371810764144247308312) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750363153) (lf 10403020812) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086116386390102) (lf 6124994647185017716744) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7896026202252887867526) (lf 819750800632234030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220161190) (lf 7084324430306089467934) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5839069209) (lf 1071941933398343700) (lf 5839069209) (lf 5839069209)) (node (lf 3482023) (lf 90169483231246) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 108861181181966) (lf 155653)) (node (lf 31337759301653) (lf 11677319203) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 7084333437505344225310) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549285556453179416) (lf 140747891441684) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 13355901063) (lf 3424567) (lf 96768029491236) (lf 13355901063)) (node (lf 10773348927598900822020) (lf 1144030866671910996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204103) (lf 3260783) (lf 17181884534) (lf 17043571204103)) (node (lf 59926672416781) (lf 9371810759746200797200) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 8265105220901695832128) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266056) (lf 1130517868833275972) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 29139004465171) (lf 900803493190197272) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 8265096191712208519192) (lf 11879686289) (lf 11879686289)) (node (lf 1712273) (lf 792718755963994124) (lf 1712273) (lf 1712273)) (node (lf 16577880279) (lf 9127264264) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1204359) (lf 3293461) (lf 1153055654555844622) (lf 1204359)) (node (lf 1269787) (lf 864791194952532022) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 794717) (lf 1130533258909286422) (lf 794717) (lf 794717))) (node (node (lf 110511187370119) (lf 3522881) (lf 130853024677926) (lf 110511187370119)) (node (lf 10846928735012479320070) (lf 6420151563962208682000) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197728433) (lf 8265105211006091182126) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 891803996086911014) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480971) (lf 3449251) (lf 9076590809066900946982) (lf 10671480971)) (node (lf 130303739076749) (lf 7379400274593406222360) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 9371954912317672259668) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194860933164) (lf 1130533262130511942) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117108525703317) (lf 954848888546943004) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 7852433491) (lf 1130485979371716622) (lf 7852433491) (lf 7852433491)) (node (lf 17248985321) (lf 7674728314962298044424) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 1153018271562596372) (lf 4630683653)) (node (lf 846763051944411276) (lf 954868679756505152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 95669054717996) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 2056248) (lf 6376054815) (lf 6376054815))) (node (node (lf 765696608578928779) (lf 3244369) (lf 15570108472) (lf 765696608578928779)) (node (lf 11879637129) (lf 6641539514444890226704) (lf 11879637129) (lf 11879637129)) (node (lf 11953868501719538221060) (lf 8265042163909842763828) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 138000520904752) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 3539327) (lf 140750776483896) (lf 44533509398541)) (node (lf 61026049777679) (lf 7379472332187444281368) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513093) (lf 738675560167014408) (lf 15906513093) (lf 15906513093)) (node (lf 7986913395) (lf 140754334384208) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 900809546275553310) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 7822239228152575868956) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1130531059349127182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884026638398) (lf 1153003977374351372) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 7231862349700968775702) (lf 4764803079)) (node (lf 999903581552459918) (lf 13422362691) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864795044384964764) (lf 109962706092076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942032) (lf 16375832692) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293049483) (lf 3162467) (lf 134153707094086) (lf 95118293049483)) (node (lf 90068884478223274941366282) (lf 8264925050528321617936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027664485213765386246) (lf 8265096208204882935862) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 140749300785200) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638247921714299016) (lf 963859940119330832) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715651726) (lf 98966247473176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988943) (lf 1130534357481406472) (lf 14966988943) (lf 14966988943)) (node (lf 16443547861) (lf 140754334679156) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782161559) (lf 819749701120606252) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258007) (lf 116558702215196) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 1130494775867523092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304291655872) (lf 1153012773467504652) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 130851414065166) (lf 286727)) (node (lf 3825410071) (lf 864790095440904244) (lf 3825410071) (lf 3825410071)) (node (lf 1405154423445291032) (lf 9371729702649489375262) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827037) (lf 747682760361295894) (lf 1827037) (lf 1827037))) (node (node (lf 13745036271623) (lf 3359035) (lf 114360215797796) (lf 13745036271623)) (node (lf 15369347237) (lf 1144031964036055126) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 7822284274044454305838) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1130534359360454692) (lf 1876131) (lf 1876131))) (node (node (lf 9961376916589078724614) (lf 3482023) (lf 9002803831672416895012) (lf 9961376916589078724614)) (node (lf 90673421238059478307651620) (lf 9371846788543219826704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 9371954901322555981888) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1071964473856475204) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801155093) (lf 1008895936929988632) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 9371909843336049639448) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 891797947766325260) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 127552476479496) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335435) (lf 3326231) (lf 91269397528596) (lf 1335435)) (node (lf 221195) (lf 954863187500105782) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 7896107270340352737310) (lf 1564851) (lf 1564851)) (node (lf 761885) (lf 140747891458070) (lf 761885) (lf 761885))) (node (node (lf 110511187370117) (lf 3227973) (lf 11811618864) (lf 110511187370117)) (node (lf 12282355879) (lf 7379382255796850196496) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231151792) (lf 9371954891426951331886) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852630117) (lf 1044926383417786406) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222791) (lf 3391869) (lf 1153030367398641702) (lf 11745222791)) (node (lf 8707709976289488486540) (lf 85772107743256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 139652339056726) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1130537660177088582) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 10469269532) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987412501) (lf 7379481341585722294300) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1130493675953225742) (lf 64327135043605) (lf 64327135043605)) (node (lf 17181868264) (lf 8560226073697495678984) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 90170020102166) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 12885426211) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 7896017206044386557996) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 13288128539) (lf 17114603743) (lf 17114603743))) (node (node (lf 15944059559941) (lf 3277145) (lf 16509747256) (lf 15944059559941)) (node (lf 15637815461) (lf 86871082516496) (lf 15637815461) (lf 15637815461)) (node (lf 14295834821) (lf 9371900851529957670964) (lf 14295834821) (lf 14295834821)) (node (lf 9003074085041038983332) (lf 1130512369932877872) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750792) (lf 774708755769425936) (lf 8560226106682844512324) (lf 10035389090457605750792)) (node (lf 91277957943850287122169870) (lf 7084333434206809341976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906513037) (lf 85221278416904) (lf 15906513037) (lf 15906513037)) (node (lf 16577880275) (lf 1099005862830047336) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327047) (lf 963857187447529502) (lf 30238650327047) (lf 30238650327047)) (node (lf 1098977826827436180) (lf 7379562406379015110684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7986667603) (lf 1098963530759962638) (lf 7986667603) (lf 7986667603)) (node (lf 141304358887615) (lf 9395699724) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617434119) (lf 3408175) (lf 9076536757075279380502) (lf 2617434119)) (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 9371900847131911159852) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 16846340214) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95117487743109) (lf 3309923) (lf 130855843250256) (lf 95117487743109)) (node (lf 11745452171) (lf 7379508356586416799760) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 123157516910646) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 108862053597240) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 9664225296) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 8264961083723387158552) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040648847) (lf 140746615382024) (lf 16040648847) (lf 16040648847)) (node (lf 1103514964915290292) (lf 9076428662987640897544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488007) (lf 900814488306475052) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 9371909845535072895004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 882790749048438804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3219847) (lf 1153030365653811212) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 6125057700878335901710) (lf 548883)) (node (lf 3825410057) (lf 900827139937992756) (lf 3825410057) (lf 3825410057)) (node (lf 499763) (lf 9371756724247253647390) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 137998776074262) (lf 1827027) (lf 1827027))) (node (node (lf 79791760533807327459983364) (lf 3506491) (lf 135250937036836) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 15033172035) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222010417) (lf 7896107279136445759534) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515))) (node (node (lf 9731956875) (lf 3277173) (lf 1044925280483213348) (lf 9731956875)) (node (lf 130304007577771) (lf 117657408552976) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028805) (lf 9371900862525073948744) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 1144003925751349272) (lf 86321931657363) (lf 86321931657363)) (node (lf 92487031301390908245950482) (lf 7379409283991684235292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 1130531059214909452) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421719) (lf 1153011673687425032) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 872488965) (lf 3440925) (lf 108861583835156) (lf 872488965)) (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 117658348077086) (lf 1466539) (lf 1466539)) (node (lf 1810645) (lf 16845668388) (lf 1810645) (lf 1810645))) (node (node (lf 13490069641) (lf 3211591) (lf 129754184122416) (lf 13490069641)) (node (lf 15503515783) (lf 9371630615761105649680) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 100067638165556) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130534359494672422) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3506557) (lf 1107982273275691056) (lf 9346855575561)) (node (lf 26941189349415) (lf 7084261376612771282968) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 1130480481410842632) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 1130531063778312272) (lf 17114718443) (lf 17114718443))) (node (node (lf 6641530511650192507012) (lf 774708756708950046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 85221681070094) (lf 134704470319253) (lf 134704470319253)) (node (lf 208914994790460) (lf 1153055654153191432) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 107762206408726) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 1144019866924638272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499757) (lf 7822239236948668891180) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 16846028880) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 127556503011396) (lf 80999653353768227677749252)) (node (lf 127555161342116) (lf 7822194185559232315408) (lf 127555161342116) (lf 127555161342116)) (node (lf 125907571875973) (lf 123157382692916) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 1130531061630828592) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 1153055658313941062) (lf 114908697059469)) (node (lf 131403519221927) (lf 8264925054926368129048) (lf 131403519221927) (lf 131403519221927)) (node (lf 129757137731780) (lf 891797947497889800) (lf 129757137731780) (lf 129757137731780)) (node (lf 2007157) (lf 1130537662727225452) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 10603487262) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772796967) (lf 9371810766343270563868) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667543) (lf 140747891392526) (lf 7986667543) (lf 7986667543)) (node (lf 9445881521099734106302) (lf 127552744914956) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 792716001547780118) (lf 9597689991)) (node (lf 1368227) (lf 1008922875703066708) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 747687708499165220) (lf 942181) (lf 942181))) (node (node (lf 11611021453) (lf 3309929) (lf 17181769832) (lf 11611021453)) (node (lf 26941055131685) (lf 9371756716550672252944) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430036103) (lf 7896107289032050409536) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 138004279394360) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 734173610880778264) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 7896071238244798824472) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130856783577230) (lf 698139315498287116) (lf 130856783577230) (lf 130856783577230)) (node (lf 69826975162455) (lf 1152999579059339272) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6715326495144419672198) (lf 11544059948) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 6420241643651337650206) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167513) (lf 1130517865612050452) (lf 5839167513) (lf 5839167513)) (node (lf 3293443) (lf 81373390077966) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 1153011674090078222) (lf 1204357)) (node (lf 10268885140) (lf 1008905283517022260) (lf 10268885140) (lf 10268885140)) (node (lf 516123) (lf 100066161770526) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1130512368188047382) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143287027277828) (lf 3408193) (lf 107763280150566) (lf 9740205143287027277828)) (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 7896161322331974303790) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 1130500274633703462) (lf 1990851) (lf 1990851))) (node (node (lf 96217938927759) (lf 3252619) (lf 1153029267752779812) (lf 96217938927759)) (node (lf 130304007577765) (lf 6346382606463792283672) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416009) (lf 139651399532616) (lf 5436416009) (lf 5436416009)) (node (lf 1126030764565946538) (lf 936857584546742342) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 117108525670547) (lf 819744752848519196) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 6420241642551826022428) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130538755796418572) (lf 14430134419) (lf 14430134419)) (node (lf 9372058511608756486326) (lf 7674638242969750470664) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 134150351650836) (lf 1409392645)) (node (lf 10478164998020038606860) (lf 1144014369366499382) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 139648580960286) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 11812429872) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3342663) (lf 17181311024) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 85771570872336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130538757541249062) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3408255) (lf 1153035865627951152) (lf 44531361898505)) (node (lf 61026184060943) (lf 8264852997332330070040) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747592) (lf 1130485978969063432) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773452463) (lf 1098992668690514000) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957683957892) (lf 819744752982736926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 7896017197248293535772) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 891797947900542990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 81373255860236) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3309863) (lf 135249997512726) (lf 1105927)) (node (lf 122606218043535) (lf 963880282359513160) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559197) (lf 7822284272944942678060) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 15838961772) (lf 1843297) (lf 1843297))) (node (node (lf 9887652997286160605188) (lf 3408225) (lf 114362497499206) (lf 9887652997286160605188)) (node (lf 127555161325704) (lf 6715398548333900709904) (lf 127555161325704) (lf 127555161325704)) (node (lf 8412670170696942895236) (lf 8265006136212335362102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1098975076504469552) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316510998665) (lf 900799095143686160) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384938639) (lf 7379508360984463310872) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137633420) (lf 1044920334828765192) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852433461) (lf 1130538762373087342) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985504407) (lf 1144001175226966046) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 16845537300) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067233) (lf 17181016076) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 1153030366324899862) (lf 10134610055)) (node (lf 29140078338053) (lf 14227767363) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 98967723868206) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 137999715598372) (lf 843843) (lf 843843))) (node (node (lf 11611119757) (lf 3260781) (lf 135255903092846) (lf 11611119757)) (node (lf 59926403964965) (lf 100065222246416) (lf 59926403964965) (lf 59926403964965)) (node (lf 4899528773) (lf 7896161332227578953792) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 138005219033144) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 7822320290746845429784) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791027728) (lf 16845471756) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13798732086116386258998) (lf 7305586267904576503816) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7896026205551489900678) (lf 864786796906020910) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220161174) (lf 7895981169550786134046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510256201) (lf 1130534358286712852) (lf 6510256201) (lf 6510256201)) (node (lf 3514795) (lf 91268994875406) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 114358739402766) (lf 548869)) (node (lf 1677910037) (lf 11678277678) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 7822203200455068467230) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 16845553686) (lf 778333) (lf 778333))) (node (node (lf 13356032135) (lf 3178809) (lf 11006312484) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 14362001443) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 100067235512366) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1044925283906158628) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3285391) (lf 7305658340891777351716) (lf 25840603766799)) (node (lf 59927477723173) (lf 7822320286348798918672) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 117660629778496) (lf 44535120453641) (lf 44535120453641)) (node (lf 197919140249672) (lf 1044942876092203076) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 46731190509587) (lf 954852741401444376) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751766673) (lf 116558433779736) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 85221546852364) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 107761266884616) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335431) (lf 3162391) (lf 82473304375316) (lf 1335431)) (node (lf 237595) (lf 900819991971561526) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 105563719991326) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130534358420930582) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004103) (lf 3547567) (lf 134151559610406) (lf 13490004103)) (node (lf 10847144912193109418018) (lf 6641512492847125954576) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115624304816) (lf 117659421818926) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222795) (lf 3187075) (lf 1153018272770555942) (lf 11745222795)) (node (lf 6936768500368374268044) (lf 7822122132363240767512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 139652204838996) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 1071965573368102982) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 954852741669879836) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579237) (lf 94568469331996) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 10403037198) (lf 7852433477) (lf 7852433477)) (node (lf 17181884660) (lf 8560172030501967134728) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 1153030366190682132) (lf 4630814725)) (node (lf 990878240020267148) (lf 963875879145463872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 6715425585324827770924) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 13153894427) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3424597) (lf 15838576696) (lf 1155085)) (node (lf 15637815463) (lf 7084261372214724771856) (lf 15637815463) (lf 15637815463)) (node (lf 11953940559313576148996) (lf 109963242962996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 882802294390292528) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 1335363) (lf 140751447654456) (lf 44533509398537)) (node (lf 91276186993368266130636814) (lf 8264916047727113371672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027366541) (lf 1130493675550572552) (lf 14027366541) (lf 14027366541)) (node (lf 7986896947) (lf 1130533264412213352) (lf 7986896947) (lf 7986896947))) (node (node (lf 47832447000599) (lf 900806791725080606) (lf 47832447000599) (lf 47832447000599)) (node (lf 846776247694688404) (lf 8264961085922410414108) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098999269653250196) (lf 1062934733740933134) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358953199) (lf 90169349013516) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 7305649325995941199894) (lf 1543626759)) (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 7896161321232462676012) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 16846323828) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10537246859) (lf 3195235) (lf 135253218738246) (lf 10537246859)) (node (lf 11745468587) (lf 95667175669776) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 116560447045686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 140754334122032) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256140) (lf 1008895936393117712) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959783715618958) (lf 7084369463003828371480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 1098963530357309448) (lf 16040730767) (lf 16040730767)) (node (lf 16443547829) (lf 76974940848136) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985488019) (lf 864785697394393132) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 9371900838335818137628) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1130500273425743892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 7674638245168773726220) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 134149948997646) (lf 548871)) (node (lf 31337759285257) (lf 864790088998453300) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937331224) (lf 7379508364282998194206) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810643) (lf 1130494776001740822) (lf 1810643) (lf 1810643))) (node (node (lf 40133315338247) (lf 3391803) (lf 127554355527716) (lf 40133315338247)) (node (lf 12148056197) (lf 1144031961552699459) (lf 12148056197) (lf 12148056197)) (node (lf 17114325151) (lf 8265006131814288850990) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 1098968479434702884) (lf 1925351) (lf 1925351))) (node (node (lf 9961448974183116652550) (lf 3178869) (lf 1153018272636338212) (lf 9961448974183116652550)) (node (lf 90673421238059478307651596) (lf 8265096187314162008080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 139650862661696) (lf 5436416069) (lf 5436416069)) (node (lf 1908965) (lf 1130534361507938372) (lf 1908965) (lf 1908965))) (node (node (lf 29139004465157) (lf 10200834072) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 123155503644696) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 129751499767816) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3424537) (lf 96766955749396) (lf 1335443)) (node (lf 1286299) (lf 954863182198366262) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 140754333909014) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004101) (lf 3293509) (lf 107763951239216) (lf 13490004101)) (node (lf 11745419399) (lf 7822104113566684741648) (lf 11745419399) (lf 11745419399)) (node (lf 140750441922736) (lf 139649654702126) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745353871) (lf 3416479) (lf 1153035864956862502) (lf 11745353871)) (node (lf 8707709974640019669132) (lf 9371648634557661675544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 139653010145376) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324271) (lf 1130538759688732742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108525670533) (lf 10940022812) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638464533) (lf 7822203199355556839452) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 747682759824424974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 1153035862943596552) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 91269531746326) (lf 13221568645)) (node (lf 1302559) (lf 12886237248) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 8264952087519248678956) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 13288824902) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740152582149) (lf 3293529) (lf 2097208) (lf 24740152582149)) (node (lf 15637717129) (lf 6641602564839673528336) (lf 15637717129) (lf 15637717129)) (node (lf 15369576645) (lf 8265105214304626065460) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 936845489918836784) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605734408) (lf 783715955024183312) (lf 1153035866970128452) (lf 10035389090457605734408)) (node (lf 91277957943850287122137102) (lf 7379481339386699038744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611397) (lf 137997836550152) (lf 15906611397) (lf 15906611397)) (node (lf 16577880243) (lf 1130537662458789992) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 963859941058854942) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7822284264148849655836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151127) (lf 1130537656418992142) (lf 5839151127) (lf 5839151127)) (node (lf 141304358756543) (lf 107761535320076) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 1153011674626949142) (lf 4764917767)) (node (lf 352291) (lf 963886879429279828) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 8265105209906579554348) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 2097179) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9731940485) (lf 3178857) (lf 135253889826896) (lf 9731940485)) (node (lf 15772016811) (lf 7822230214356251344912) (lf 15772016811) (lf 15772016811)) (node (lf 13490512007) (lf 9371954895824997842998) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 138001997414456) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 13087408144) (lf 3422724115) (lf 3422724115)) (node (lf 26941189365777) (lf 100065759117336) (lf 26941189365777) (lf 26941189365777)) (node (lf 130856783577286) (lf 140747891343368) (lf 130856783577286) (lf 130856783577286)) (node (lf 2023543) (lf 1152998479547695112) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 900827139401121836) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 123155772080156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 891797948303196180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 1153035863212032012) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 738668407972724750) (lf 77978150488493595035746308)) (node (lf 10330428896601853558792) (lf 954862087988478004) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499755) (lf 7379517371482252951582) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 882790749182656534) (lf 2056415) (lf 2056415))) (node (node (lf 9740205138888510980100) (lf 3522875) (lf 17181212708) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 8265042160611307880494) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 140748495478820) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365063) (lf 3309941) (lf 1071946878650089508) (lf 87420906365063)) (node (lf 95119232770189) (lf 123154966773776) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 117661166649416) (lf 4899512329) (lf 4899512329)) (node (lf 7449960523) (lf 1130538759554515012) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190675) (lf 1143997876692082712) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 8264852999531353325596) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1062934733606715404) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421687) (lf 747672308692598792) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 114359142055956) (lf 1409359877)) (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 9371909846634584522782) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 11141341222) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490135177) (lf 3227975) (lf 130853695766576) (lf 13490135177)) (node (lf 100617059360903) (lf 7379400270195359711248) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 7822284277342989189172) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1098969578946330662) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3539325) (lf 140749299974192) (lf 26939175854093)) (node (lf 26941189349391) (lf 7379409281792660979736) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044949476249747652) (lf 698136016694919176) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773485231) (lf 1130533262801600592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822122132367603810436) (lf 783715955963707422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93089501971846011145191444) (lf 9371729701549977747484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 137998239203342) (lf 134705007206597) (lf 134705007206597)) (node (lf 208914994659388) (lf 78074720927756) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 108861718052886) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 954873083104755784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499741) (lf 7896026213243641315372) (lf 499741) (lf 499741)) (node (lf 2089183) (lf 15570108443) (lf 2089183) (lf 2089183))) (node (node (lf 9887580933094851559428) (lf 3539291) (lf 134153572876356) (lf 9887580933094851559428)) (node (lf 1044931881714614408) (lf 8264916043329066860560) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15369674949) (lf 9371954894725486215220) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 1062946279485440048) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015049) (lf 864780748316999696) (lf 1153049061915164752) (lf 97316511015049)) (node (lf 131404458762415) (lf 95667712540696) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960239304844) (lf 1130512367248523272) (lf 120960239304844) (lf 120960239304844)) (node (lf 7852679253) (lf 140754334613612) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615582834835) (lf 10940039198) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796951) (lf 7822320292945868685340) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 140754333843470) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445881521099733975230) (lf 129751768203276) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 9076590800270807924758) (lf 10134560903)) (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 139649520484396) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 1130494776941264932) (lf 827459) (lf 827459))) (node (node (lf 95118293049477) (lf 3342697) (lf 134156257230956) (lf 95118293049477)) (node (lf 26941055131661) (lf 7379517363785671557136) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 8265042170506912530496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 138004547862584) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 711652308504789016) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 8265006119719660945432) (lf 11879702701) (lf 11879702701)) (node (lf 130856783495310) (lf 1130484879725854732) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826975162423) (lf 81372987424776) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7895918115861830975622) (lf 13087637548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 6641602572536254922782) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272585) (lf 1044920335634071572) (lf 6510272585) (lf 6510272585)) (node (lf 3318163) (lf 82472901722126) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 7674638246268285353998) (lf 1335429)) (node (lf 84122707067016) (lf 12080930868) (lf 84122707067016) (lf 84122707067016)) (node (lf 417835) (lf 9371765731446508404766) (lf 417835) (lf 417835)) (node (lf 1126021967398977690) (lf 936833944711200790) (lf 1126021967398977690) (lf 1126021967398977690))) (node (node (lf 84122371432583) (lf 3440961) (lf 108862791794726) (lf 84122371432583)) (node (lf 30239724199943) (lf 17046683715) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047669808) (lf 8265096203806836424750) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 137999849816102) (lf 1990819) (lf 1990819))) (node (node (lf 10671497359) (lf 3277175) (lf 8560181053094384680996) (lf 10671497359)) (node (lf 103915728511117) (lf 6420169582758764707864) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 117661971955796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 864780749122306076) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308953267) (lf 7084324429206577840156) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 140747891376140) (lf 16309182611) (lf 16309182611)) (node (lf 17249001717) (lf 1153018270757289992) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 135249863294996) (lf 2483134469)) (node (lf 85837127663780156267462668) (lf 900825489529700416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 6641611587432091074604) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 16845766704) (lf 8523620447) (lf 8523620447))) (node (node (lf 5033287691) (lf 3162443) (lf 13153894456) (lf 5033287691)) (node (lf 11879637157) (lf 9371648630159615164432) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 9371810779537410097204) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 140748629696550) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 3441023) (lf 1153055656837546032) (lf 44533509398543)) (node (lf 25841409253391) (lf 86871619387416) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249731208) (lf 9127026696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 1130537660848177232) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957885309060) (lf 819741998096760862) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322573461) (lf 8264952078723155656732) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 1130512367651176462) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884563640414) (lf 1153002877862707212) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 17181098006) (lf 1006706695)) (node (lf 855771350710796430) (lf 963880277192015939) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 16846258284) (lf 6510338129) (lf 6510338129))) (node (node (lf 86321394720907) (lf 3490145) (lf 127556637229126) (lf 86321394720907)) (node (lf 1400875) (lf 7379481334988652527632) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1130537658700693552) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559497) (lf 900827137522073616) (lf 114910844559497) (lf 114910844559497)) (node (lf 7010555477762724118670) (lf 7822230218754297856024) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 1130531058946473992) (lf 14966988999) (lf 14966988999)) (node (lf 13724904574675183108148) (lf 140754334629998) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171548823) (lf 783720904101576748) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 9371846795140289593372) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 738675560972320788) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249067201) (lf 738667308461096972) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1153035863883120662) (lf 11208351879)) (node (lf 10773132750418740527108) (lf 14228676692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 7379517380278345973806) (lf 12953575599) (lf 12953575599)) (node (lf 942187) (lf 882795697320525860) (lf 942187) (lf 942187))) (node (node (lf 6346382602072256233604) (lf 3162479) (lf 17181818990) (lf 6346382602072256233604)) (node (lf 59926403964941) (lf 7822284257551779889168) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 8265096213702441074752) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266084) (lf 891820488761327684) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7748434236364146507923) (lf 819738699561877528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 8265042148516679974936) (lf 11879702673) (lf 11879702673)) (node (lf 184723389874192) (lf 738675560435449868) (lf 184723389874192) (lf 184723389874192)) (node (lf 13798700558169410289718) (lf 1153003977105915912) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551422750854) (lf 900815593925050414) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 94568603549726) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510256153) (lf 1098963531162615828) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 96766553096206) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p42233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ac24c52498892126a923c44b0f69131e25984c6a48b1b4c921c4b509c5490649388b2a47f184c2ab523d8012036291dc26b050548de03a807b0ae11d2e3d8874aa45712cc3548511098d48a6408884ca3e70c5422051e98c96199a3a5c74b0c3d46561d786ab00860a12876c6a90a2a1c0a861c40d10aa249c443509f85ce030c0985059a0b2051409b9006a0b33edc09f8fd2a09f05d40db500983be195413350058cb6123c3ec5003890e46527fbc635099a155a445c22908e6070c12a482f89061ebc3c187df0fad2096235922a8fe7112c312863d0963198424e88df11c2228a131c23104c506fe11385ab047506e60dc801d037d12be2588423095d1fb640287eb802e1fb43f546638cc21f141a9c93911b50d461bc91c6811f2494417408d891a438a006c06100c6019402f8133011e02340a0904f06a2401482b90b1213e0d4c33186cf00191f6e3558282801b0b1c86f800d00020afc84587db2181198e02e82c721be09d40068001057a430415f83f72116439c35586d30cc50d460a1806100be0d4482c85631fed0d460a1806500be0d443f9900723ee43b23f9c35100be158c2b0900c86a3413c0a08143011a023c099806300be003400083512166401c8508353058e43ac15f86d1218642343edc6ab0cc71c0c47888f30fda1fcc425888b0506103c179849307150d46031805f23e60d4491482c70ac640221a8d04f011a023c031805f06a248a436886fb0e5a12f402e86f723da0fdc1fa85631b52369c8009011104a13dc2af85c90bba198c30f4351a3e6413c046808f00c6017c91483531b4e36a41a886f70da21bec39684bd00ba400441284f70abe17242f185dd0c3e4044331c7db246e103c24987ab0cc61f92412c52323d2400a3eac4890fa91fde3fb88248b6f0ff42f483970b2a06f22d8c5b10b6e187a91cc6d10e0948de443888b0fd21fcc48c88f30efe19d43815215801e000490a52358c6a156a919c7690f5148c625e85290dd213da917c39707f548b602c81baa457112c24e520fa4322222905c92711dd438e3d787daa0a3241c445504f82820184031805f00ba0f4c871920f1fee413c828835323d9438e1e981410286023c031806500be0174006800121ba4014858909f06a609d415e86cf0de21bac15f90e321be422c35591e90e06482c47887ed10960a0c184854521c1483e0a1806300be483c85092298ac63ff2907c3d30282050c02f805d23da483c8598353200d483e02e83d323da1bdc25e814100c6017c914920f0a4613dc32885dd0ac636a46d385430c3d48a61e9805d23da023c02f91f306aa0d4c163900d23d240228f9c1410286019402f91f2a44f12ec139805b006148962ca861ea44718d430f5221a4361c0a47fc92711fd487e2af85dd0c3d48766e58dc90c3d486e90c88f0915f236445752199252212a90bc5a916f9214e02b83c503751fe63fc8852818b08d406252158d521c0c8eb84c8919b241c4665213851600c2900c5630ac20d923ffc8470cc21ffc471483da40220f2908c72d06c9483e80190af06a64272906c7af057a1bc437a87daa41743448f6909ca41309d415e520782ea07d28b4c63322d14816173837706c9480e2318248a40324ec46d51ff835e067401851fd833206a401851fb85ce0d92124c637049147e631a85bea3ef159c2b690dca3eb116c1c184a6a3e742cc7ff8563216147c62c090b284cb1964118812f04c9478e11791e2a3df1ebc32b87410fb147b613a86f7057947ae22d84aa915b22b4408c91d102147a636891d8a3c308bc8f04823920e208a47dc91d11f5479e49488aaa3cb20cc46e4867925e219a8f1c63923c3117412551df915e236442851dd8e2214fa465c8ab1252232a8b5c63922d5476e38887aa8fab1ebc3ea51d9801e000435484c70e06475e455892911e1322e2378479191545be342916f11f1475638c872aa3a70df425351d190fe249449851cf85ce0d828e6c7fd1269472e063871f2381305e23d8c16a39324e449551c788b6129a20ac41507d9471607c824aa38709dc13c8440a3830b9c19651bf96160dcc632519b88d2466a3fdd1a70935052e3fd881f029546f644e8833925e20ca8ddd1a7093146e622f82e706ee0a248db854d065121863f4886105c946de144845f064d46d60948264a36705f4131487d925e21f24afc4bf0c3d256e4af895b006146c607d8295065d46be0c087550b8146b61cb91ab85ce117c22051a9844e18b411d51a7925a22728d2c4612347068c25051a185120cba8cfc24b048e11840dd519d88d611a463f519b871e0fb28ccc62d0f6d465e0d58222a32b08c40ee8262a3271b1c26e51919092463e4938854a31b251424c88a58ffe2292472c7e911ca1a128c5d1870f8946260f08220a30f2504437c90d10dd21ae49d886aa30b05d40185183846209928c0c5950b8124b6497892ca2ff226c8bec93b107945ee4a1884591c221128bcc81b127324ec49c5177818e0cb28bac4a7084a0fea8b9c459094d45c622f8328a2df249c472516d927224ec44d516b845e03f48b4c4630495459e2358449044e0db424e80d1114608f43fec7fd1071459611380d1047a052c419892f1039092611781a5049112861178248893f1284209849ea2c7089c313844904754586114864108da09528afc0b7044545762048469093d) (q (ReplayFast.packedGroup 6 0x1ec494242838d620a0a93cc07124f14026118900886a311fc1a85169845e45a20bfc23302fd1d4e3d8875285e309dc17847d38f5e1f4a3ebc7af0fad1f663d787d8848b08bc1224247845e091a126c22f04990a6e139829a8e3b1ecc38e44f7897a13da1d1c2790745168625f85a084c308c413042678462099a12fc23104bd466622b9198a683195c9a053378de64cda802c7af200947b604391eca6fb10d421783faa5c722ec46c88f50e09138e36a84b525c6138a9bdc1d50061475e28a91d68ce719cc39943318e921e72155c6d704da4d94155432b8656109c19853798d8e16c42f652d98a2a4b629bbc7330ce61bfa9bac0bd021d4dce02292d8a6e31b4c9b292d4a41718342b848558daa215490592b4a35b12148d6536f82f607ea41cc8390842238444a536d82ea4db2459c3a50375217e44c885e90ab09b425a885511660aac27483d30b9207ea9b6c3f703f5498e136833b24c54dae329808ca6d3124c20847e98daa1fa28ebc04521da475c96c5367813a4d969308702a6c71aa436a9296a6c319442f452b78c724ada96cc4b30d524b629afc27505b14d768de8496a69712d49a5535b82f2187a956c5b92559132625984c8a6b309b4155531984da1b5c98c53578daa49f29aac135012d19be041827507ee19ba9a9c6d509cd4d463398700a69f00dc1088098a69b049c018534b8ba613a296fc26d25bd4d2636b92f4a68f1aa43688700a68b1a9c95a529d901a4a743805343a53a20329a0c74101194cfe3c08098a67b05b410381d2a67749ac04953398ad6187a99bc4bd010a178c27b53358e2a239e3998685120224a447352c580da4b12999c6350b814cc6008810e89bb016426e85b90c3d4c160319304905b11bc331c63f0cc5004e36c87150efe246c49189291132239c41686850026074a997c3dd2186027240ac9271029240e48e890290e721cc1ba490b90be2264485488d92762234210532d8e1e1a8297ac26d25e94b9e2e992e6a65722644165329901a226445e84e5896a1392973c4b50dc64b9c993c3db25ed4c9638880b8a5e301c497892f6a60b1b8404e87450efe4c1442f45c78f260ffa2e1c5c30c1e171a98bc071262d4bc6978885ea6471e4c2f5532189761372973d2e709d14c7e0878819116d4c0631b8246915722ac4948071260121ce4398854a63b11f41fc8425094d209e4938826a6370f7c3bf46798cf219c498cc3db05554c5e97792e701394c5603292f3a5e6026204ec26d01394c4e38a8724a6231a4c34a8030a5cf4b9c45d530f8aa2187a986c6db09cd4c2e3c186a0a613019497753078ce24972982c89912454c0e49488e70d0924664938918a60322d493c4005800a074a93fc26d00c60276370927e8137026c000809ca5ff12cc01d84c8a5fb1b8c92e52fb906620fa932c2ef08811e0693288aa8efb1e0433d877ca5f300ec92952f784da1b8c155526d84da08241ed926d01354bd619c82a8a5e72034978c899117a49e2977c4b50dbe174427452ed891e196c13148f791ee217a963d0c3258d4bae18f831308814ba68f388b4a5cf236442e46978d2e1d0a972c6a50e054b8e38192e1a48223ba96fc33b0551494e25986b30b4e13222f6c4bd0a4e494a2f5c5eb0c2a17b296ec5950bd14b6e3a486c70d414b662d484c8a32712ec8c952d780c2074c0028098a5ab0f9c96348f7913223dc37f45d98dbe176427452d3a56a019447a80991017236440544018de601ec27b43ff87fe10b4200519584d64652963c26d258d4b460fd81f9003a047c05c52cf84da0f7415592610e094b3642c8819923a2062965c01d003207d2964c26d055249ac04c52c78dae01b415552c584da05b410283db0556074c42d882b920e20aa1e8c78b0f1a07e20d9c28f03660f361e8842507994b0e114863f08f61f0c8bd8254a583194427685e4a57f077c32a85e8a57b069431b85c08cd7192c33551ef8d0a1dec4738929123507f624691ee83f307f401281f88fab1e343ea52bba57640c41069026a577084c1039052a57305d40da52b78056039c8cf4869921a21a295ac6d50e054ace170834ca5631b2c14d52af8612312a956c5b30c3d4aae06080fea553049401852a78e5a15ba15ec48709160af2952c4bb0d960a6c0cd80e700614a8e24283f8a5431a7c018529f8d0e1a243a1518ba3160d3294ec89911ed4a6e36191d4a5331b5c03892978e061fa63f488ee850709ac01f830905054a560ba81baa527030409852918ca2187a926c421249a24aa8d9c2312366187a947c2750cdf1bd415e466d8cde1834336528d928a225e21088a7112d4a2e1f6893f927e2216492888484cb122c132424b845e092a944c47f0e854a1e3278666a50b165c3a9491192522442941c27705d200c2940c7c70e854976032925ca4ff0f74155527d90061fa63f488b309cd49ee01386a0a4f31b8c273c4b509cd49de1ab87cd0e8549d625a807109d149ce4278915920e2452938c397088149be13a86f10d4149b6155926ba31e200a934c075213d3db60a281471ed9499e04b884b90964996494880490ef247443b52638e020aa4930d18f11dd21ce4938872a4bf4904461525d896a139c92dc09724b322cc4938802a4af0b9c1af52559df60ebc70048c7924a231a929c04f09b9494635087b10e9a187a927c4211136493649d888ca497) (ReplayFast.packedGroup 6 0x22ce02384c9050a168c4594e098dae3822969c88307d9497e031934ea38b1b8c038833b25b5131602284c4a23f22fc2bf511986ba445e3789208a22b121c1fe5017a02e490a889c06f2695090e1218ffaa22301ac986833d263d441e1cb83c6a0d70e7c942506985de1a82833c6150ae9419636891d6a0c718642b8504d867a1cca121c243209a0b24847504da09a01ac8e284f925a54136121904d20c60b2488f5063a0ca4712826d08b211a418c12191c50a4e419c03c84f9016a04fc84490870e0a23c48f388a72056498c826820d1565419e05b91c4a0c7418c12150658a5a423a831c2c52109418624184aca087120425650298ed216f2456c6af017a010418280d9115a131a80dc5bd037515f693c925f0af913162d484c4a03312242205017919a22e280ac42704953f7e03693189f8722444184243a38a1c4412182d49c134e349a442438486423a18fc65d0fc9090e18f91c509f2090c80a901700da1b5c98c83db10ba22ec15584f90d524064293934b2035090e18f91c5211a420c7e18e0922221aa473e8e7b0dae019c05b80b5015e13e438182ab26e223c447783d32232479c8c7924126fe0aa493c8fdf068a444c88b90430de615a41214e0980ce13e47044fc389f2149c7e1870722253f0e0338e09a7624c6218fc31f1ff516d64778331a48249e218fd1c509f24234883906920c20c7c8339279248223bc27c8704863f41a483086d700d2382470580b7016a02bc27c852720c64194379934523ae43b41e9902911e2479c835937f0ad23f0c121c31f0662090c30f43318e9a1e742d087c70b6a1eb2121c2430c6a06da18fc02b02f205dc30f824301fe18d418f92eb03720f243e88330a213196c8c15107a22a471405b84f9220e447c88492f107a607e432c8570a20f13e49d99381220d4ece27c908b0e0f49e49208706a22b471405380b709f2149c9d95043a22a1b5c82153b3a766423a465c8cb09854ece9d99082a76f479c9dac8f10e094ece36b806921124d148eb83d303f605d481553b1a31e1c1a9d7c71911ad4e0e47a8704a68b1aa415551c5a38a0b249a291c500f246d49c153ad833e05fa9d4c6a70e054dfe020922aa54b1acc26451c5a38a4d149cc937ea38b3fec9529345238a4ea29d5c6a9123d4a969a2840125494d462438266a0d741a4830906b00d20d141548859231e240c47793510e651fbe3f7810ea59b0ce496653a9a1164134843890721054e9e22e84a0a74b121c12f52a5a54a421a821d1112086475c88a53a395ee073c58453a1873205fa9b6cafd039e2c529a2d08d26da423403d919f26894e7e31c8246903319c426347ef90321fba836c6350aad418e834906320ca41b483086a900d22472383c8ef0e0b1c1c3388704a73b1b0c2ad539b8b76464a9ccc07b233d4e5e32d8266a72b3a0c742861ea72716ec3d453918cb209829c7c7f510b94e369309388a69301a49a4538b8dae0aa29c4c6a90e014e1e37784f6a38b4714843537f85a20b249c351c580ee47149bf82d10592467c9c3cffb2116420c84292e380d64b8a96dd2db24f14dfe8e2937ea70b338c5c08407198d4dfe9bf93839ff6423c845938180d64b4e36a92d2a6ff01dc99b91b51ff64a968479083254a4252931c17524c54dce30a8570a6cf12141fd51c580ee42349b391c5233e4db6281908aa38b0b548da91c4a6cf0b449a2c51b211d4cbe06f8030a64f1f8c25753058c9e460a973c633048d4b3608792cd05514b8e93c86e306724b6e45e885f05514b4e97184e6a5a31a9437f52cf8cb2123c8c152c99046005a952c06922c9498e0fb81fb090e19648c1520d8f4a12ba8e2c51b0a06447a8dac6f709ed467e37484f6837f189c0df44dd897613728cdc07d25a1459636b92ce9277018c964492f8a1a4b4a494c2732549249e117919e924b114c8b2491f8dae498a48ec6d726cd2436031932e920f01c497348ed84ea4832475c08326d923a6284934491c3017c9a448df87ba4c1246cc06325e919e6036867891af12ec96d45d9896a176246ac071264d1f6e13587da8477089c11d42518452094212bc22904ad234e31c91c4850309ac140428784d60a1a13fc26b04fd0a161358284847b089c11e423f844e08fa11cc2270471130e25984c2898b12cc26244cb8966132a468c4052335096e114825a84ab08a412a42538452094a152c26d054913a625a84e8855309b415442a784da0a9a467c48b236913ae25a84ea914f14549b94847914e211a41dc8a71075223e470888e82e723840b9489991c2237a406c899101921e646c88788feb23643fa48c591b2233a45dc8d91175204e46c8812903f243440f487f924a21fa43dc92f10f520064978800912324ec4484073927601ca440c93b11011fc648387f09183241c48f48bf923a23121cac9290729203e494880e8a83249c2a047e7924e1f9a342c8ed0d0922564758684912723a4342460b91ae182a448c8d10c15223e46a860a90f7234c3054541917e150243cc8c10a81108644a842090c72244210482191261082400c88f08410e5643c83948fe321ec1ca42e590c60b920b9c82102e501ce4008072802f1fc400b47ef8fde005a3f3c7e7002d1fd63fa8016a60308bc980530d80d64c32943c633250d4bde03892f6880312f420053098a164c2215ec27505794ac613992b0a50b))) (q (ReplayFast.packedGroup 6 0x365c1398e890602184c2ad85850ace253409b8dc6a883184ca2055738c2613042ae556b8c2655aaab8c159026155be1198613046a09d4ab6c0312ad712ec2ae55698daa49724f0c233046a27844ef8030aacf0c0c6bf55658132518c0328d730ac63632ab1c1ab043d558625f84bd0bcd557e31287fb0f715576442889eaab71ecc30f555984ee09d41af55578c6e030430f842b04955556313948caaa707a40f78030aaa318fc113862710f5553e1e29526aa9b121c32a81f104c5552e31e863f1a11552624381dd04bd551e32a81df04c1551632a81df04c5550e24381ed04bd55063139532aa7f189ca9991e50cc154f607c824caa7724e48be847b29fe095c39681010aed54e63288576aa6f165432884ed2582179ca9ac76f03824b0aa99c45301a208f2614c63f0c8230a2a98c11b09ea15caa97c78d091254b632b87d6aa57068c1e654b3884e108c15794b2aa5316142ab55278d920a6aa92c2af05a5548e32884f50aed54863a08362aa3f12341b3c78b0ca61f5a1b1c367085e0d8aa8ec65103b217a2a8dc1a5260153e623094f8aa331e2c9a0430f85c20c3aa8bc2ad07fd54063cd9500aa2b06942df5513855a54469be8360aa1f078c110550d8c664692a85d16d0f8551c616f9470aa1303cc123550790d60d1a8e9c47f23a5541627a8570aa071164255550183ca0ff2a7fc47b0c8e1f12a7ec0b102c553ee23f8381094d53e60d18244a94b0604a5254eb88fe53aa34bc6910d2d4a3694687c282ef1d3c0bb521182024842a7bc47f095553d63c687d6a9e7200444183e890e3211443854f18fbe07f2a77c45d095553b607991e2a9d70e048b954e981160b62a73c64d0fba19a2a72c41f05ea0ee2a71c38f29c31d748e854df8fea1a12a6ec7552331536e23787c2a9b311f425354d782420d7aa6ac4510eba1edaa69c28907320f1aa68c0ed01c200c2a67c115018953361c2828905a5532e0588222a99302c48cb54c7872e0f2aa62c6c32641530e4478934a98306f411151bba3761edaa5fc76f03820ffaa5ed1a70f7124fe1f6893f0f8552ee07a816aa97306ac2e051698c6645a4250805101ca065401851d188a247443db54b7910a2102a5ac59902fd52ce08c835ea963028c11054af88ae18b4a56c71f0f7152ae0d183caa9530a241e454a78b2a179aa52c755079519ae2c5866aa9470e0c25754a183560f2aa4fc07f00615276319949b8fc652663258668a92f120c3ef84aca92b193c801549388fa12aaa3cc48b28f1524623d87c3291f45ec12b548d831208ea8e8d1d10775522e21a8328a91316542de548783621282a42c88f1285520e23f8364a90318cc9d3547f8ef21f0aa3bc7e328ed51f61c7888ca8f7064411f5479823a4c12a3bc62f0cd151d61c484aea8e704741b25471853a0d82a37c0f10495515602b9454a8db0704a35c76f07f941ce156835e9f3318cc1254f7d903e210a7bdd0731efa01c40378f7a9efb41cc7cc806d1ef941ce030806300ca41caa34c0630a161b8c04c925909d1519e35b93f8a73314b49cc5465a81a0ec4907546380be04ec0495461841e4fdc425809aa8bf011ca0691df24a5137635e84dca30b01f48c2545d8dc60aa2a2dd3f90282499aa2cc6710551515e405809a82ef05dc1d1511980fe4462a2ac1790369513e3558039100a200c90c918f0fb60a149c5844d05c2513aa29c0390282499ca1654518caa098a006c099001a026aa27c6d700c64e2c9ac838f289b11c4410c34d10de2082a25c6d72631512601d8215267f4cfc92952d9806e4d3c3c092d8a54b16b4952544782664972a22c03b125d510e36b8702a88315842ad543f89461102a1ec51f0e0950ee1d7827ea83f1b2ca0f54398d6a0ed4049943790960a12459c6b7116550d632a9182a867014425d85bb0062039c0de543190124144206542f9016024aa16c6ab27f150ae9c18096a8531b542868039284f1aaca0d5425806a4972178c71b05e1508e01d8098a707202c9c15421a53a4d5601a805f26a9507e02d9320a83b00d4368814328374a7404b5419868a4e2a494c92901fd080e10180988acb159430f52978da24a5aa0bc6b727a94e6e02c939aa82b1ad49fc52df8dba4b7aa09c57f117e201aa08c30101b1503e36e88d8a81b0ec4a0653ff8dba00d409a93fe8f7724dc3dd540d8d6a0a12a05c6b7098d502636d803502864972a03c39707f95016142920fa41e1032a01c6dd0551500636e8063027a4ffe1a2809724d60aa29fec5050e014fee27392e9098d4fc603493f0a7f300fc180923aa7ef01149fac3af05094fce03683db26b14fc605e813725994fbe03886d70d5213fc94b53eda4361c129f5c04709fe4f7414253b9a77223c29f4c397090a0ff29f3c60d0bd14f9622f91c0a7c707640bf53e188fe45ca9efd2f524c243b29eed21911e24ad29edc59525214d862ca9360a7b3011c35b93d5075e4f5e45887f905094f562d484c8a7a70cc442447078a121c1a9e8c3af232a483c20853cfa0a210429e6c6b72476477c26453cba4421f6a9e4cb09155a071456453c788b6129c9e2c42f06594f0e36b93c1a32a4efe3559220a77b19442ba53bba43223c437f53b9a4320a129d9c65904c54ec61ed9344a71b068c9c0c46126e318e4250534b808e1aac98fc70111e2479c26353198d561c0a978c6d72711) (q (ReplayFast.packedGroup 6 0x359c73887a3115d35566aa8d67885210c42534d638c3215da6aacdc71c7a05846a8cae7160635261b68ad89a6f3cac7ac930d1b9931e66c38eed1dd239ec03286b728b530fe6cd8f1528ce3a4a457c563288222bc8df8cf8915f04cc7358a151c9d1c4e03492cc8b5b38f44d180090d7234cc3958713046a08cc34d8699006216b43d28d6e8b8b48a406c45ad9aa2358c21d84310b5a22bc69b8365067a1712457c5631aaa1b6c1618d670d6601042598d4504d64fe4424885111ca22bc3ab84ca8b8b359c2148437058635146a683c906020ec461f45ad9aa2359c3598d63087610a42188613086e18746a483610676371c69b806918f2015c69d85c5079616b46a64c799a9235149fc919125bd16b62d683b318f1268e0048719134637fcac7c6b90e55553e01c80351afd37fe4538e5894b7015caa749a3914e268c72c4a1580ca496c98449a38dca002438c842908760c9cac78619086228544d187d70586296a4d1c61d0dca08d4119842908760c9c91380090d8a09cc38c8613086e1e942de87530d4200843d2843b1345296e21d84310e86159c1af4a15885210ec193958f046a08cc91382730c2618743d085bd051600c44d1d1b7046608bc0de871114b628546ff89a2ab1f08d411992270ac251046aa84fd1aa1510628b850b1dfd229e00488a7288256542a285612b361464286958eab37355427f8d50a883229c11982352b365104913959dab3a146428f8f02ab3b35642888d50a883566c4538e3d046a08c42908d331ac635146ac8301285a0514426887728820dd469b833302d604c2acdc8a70a42566c71e8d331ac6351436886ab277650b2acdc8a71c7a10ec1198431046a489c2908d331ac6354427f8d550ac634dc1b28137067a161457355958c2608d411995952b33489c2ab559786ba39d2acac6fb05b9564e0a381411b2156460a08d7aa8530194a14558d812e019472755658c3215ba9f6c071123d444605e81372221229e71e8233046a229cab28d331aa2489c9f68d44aacb55946c5958d0e09563e2b08efeab1b00d447a880b001a562610a8ee8aacb38f4119822f046a489cac48d7f0d5600e438288f111ea486440582852aca0e94100820b042235e46ba958b80b24ae2ac4d3ed046a08cc91393832b0f00d400682151cf55596ab29586a7db4fb4a165587813600340a38d90914f229c71e558180ca13a2453ce430d5208cc11788a70e06475c47888f523ce486440595811a6634ec02094670992494c6a285a31ace015cac2c3c50379229e9da86d70daa08cc11a91e72432229c38288f5101656046998d551a9234eca3382751a8a015c25e8030ab0300ec10a809b001a051cab28d90aae71c64937556784e609d416a54218d521aac763805b1cf1506e3698702a54308cc11a869d25414c460328e89842a02626dac3b107ba282a6cbc233046a4c424f0c84b012503566da8282801338f472e89e10012184cab340098012365c4f080d52b020c1401995732afe0a0c42688111bee159c69b4df7817a04dc06c48ad9c9e13fc72c40d58c26559c69940099af6365c4f0803302820024ac08e8901aa060c2b38dc283070194352850d0daa506a06ac065096a05041828033017a50844568f0700b601647438df704d60a0c424884d10a21f9c408880b01aa060c04948ad8282140445654218d4a143436a94209d1300cc2b08f212b0a201474480591bde159c6de9463041e3bb2ac2c6a504661864309861d046a479c90c8283272a489c77f8519098d55b628f856d1e4136d6428880b00190026ab68d9713c21ac49fc8851101621344088141060a00cc06c8009017a516c049850b042a3bb42b68db4aaef142c28e8f1c9e331e9478c556d8466184c11a95772ada560a6ffc75d032237faac1c08b05a555ee2638781012d55deac18d9702820c144f08033058655dc6d580bd2af65612abbc1412aee201c2b3856d117e423474185070afd5616019821528c555eeabd88049d1f3a5c3d28e8eab070b0c73d55818c26156a43ad21910e955feabf805b009e3512abfcd51009a39fa79cc5631e7155ee40780d8a47b48f4049556f841e39ea6cbd56f1b2e38caabbc14100661864309861d042a518c0498dab00ca4e542b1855a9b2f55ecab78e610e2a365c3589577050555ee4f0956f1cc2365cabd557d80c64b7aabdc7151afe1ac4019923b2aef213447d8724aae308d41189570aacf013c2ae5441867a04dc1ba49e1aade2782744c6130ab927de04b934327112786214843b065a27846cb8233046a27dcabb4d979d12559c6cb4e8986020c147444ed79dae0cf419c8eb29daf1864309861d1b5e0cec90e4dc7846a08c4a2049e19b8e10a421d832d046610c4309823504623b5c6c28edb1cf20c242ad855d097600c413a83611d3627841a28db3288316140984dc7885210ec19682330c2608d46e38ed71b0a55bc73c83090ab6157425d803104ea3a6ca2082831d9621243718071231e0aa411889b50ace16146d98107129955be1198613046a55b26e3c2330c2608d46e3956da44e15726e3c431085210ec196956f2af60d7c6e382330c2608d4abf957d2ad955fe6c08d731afe0ce418189e0aafb10a421d832d1b8e0c144fa557b8c2655e62b3855aaaef27d40185575a4d6025aab5c46d0935371e214843b065a08cc11a956b0062) (ReplayFast.packedGroup 6 0x204042808700ba4dfc6d78da31ae61b5c01a80971006202c8c788f525aa1c046e886a70e9237329bfc0871dc2200c8c793491c6d3b869aa8d7a9dbb00240408087010a009c72e8e9b1b663b4c6c28e111d9e1b5c01a851f28024d5476d88051006202c38c86ef23ce463c47a937f25aa3b1c77088d727523b72ab6cea9067237026cdcd9b1d35512e2d583b316bd509e48a875ea6634cc40e9541d83ca0872a04c15102ae00229dfc233046a1a6434d8030a46f186491b533b8b765612983c03526aa02f4085c10b10054b3619c820907b6518c93582a4a323464491d52c98a02139a455c8ab28154a9e119823504ea021c01852a18d6e011c933d2672475496e1178613046a03fc02a8554a453082404d410b84da20548c782a9054a042c33e81c90fcd46fe28f86d7284d3d6632382569e7b141cab649f7ab3a27dc7814f2b8c5a115c3dc4eeda2fe126a749c51f0d5650726f7c86911413126a16887590ea0dd2521d34325c927be283940890e70cec43992de93c34b240c9495b8a8a0cb24acc78b0bc925262858906915b082c2e99468844b002471e8d7b026e05046d380751a8100260048e3d044a31242a2895b09f214d42958949115a0b046bd8e491cb2393c71b81370d524fb46d385671cc12526112895b016a02bc71e843b046610a411a8949006209cc19389e112992526624822512b614ac0048545016e02d429a84f91c7a25246bd8e491cb2393c3548def085210c41608e37094e390c038895908120aaa4adc009044a31242a284290876256c193828b1b2e0a3413992a10e4e1a8425e82cf1bd2299a4adc009044a31242a28e3d046610c411a88ad04e61b1402682c1059e0a6c01884bd12b645cc6f48a4306e627ba4adc4bd0a8a08cc11a8e931bd2256a749c43b086205646d3835f1bd238dc19c8c98915b002462485451c9238f41128c49001215146bd8def087610c40208e330602519c42688111bee22b26f7ce331c9235560238d54915b369cab885670ac60d8416488ac9bd322b47244ddf89fe1b549c44dc7a77e50b26c5c031097a15c26bfc4bd0add0bd60f282f493c327846bd4d758c32184c30e8d8d06024e526accdc306723ab269dce75067236aa624c43b085234ec193800918923516346869b0e55312611286130aae08cc11a84bb009e00c24f0c3011c65268e2da944a914f10ec2188235046204c42b683608b5b137cab2427f93c250ea112c5ad04fe35641128f1d00ca351471e95931b22229c62486190ade35d497e8ea90586268c8464d758b5a089413f8f1d1ab238f44538c49001210ec1198429046a140440c8f03244e0c9a6a6d2fd1d41351611982352a9e489c457427f8b5a08cc309823504fe3534acc8d449a9b08942d686190ade10a421d827b064e38f400488a70b5a089462488198d72475213fc0091c7a229c2d6822518921ae421d8233085208d413f85070a263bfc91383271032475479348198c324a9a13fce3d0b5a564c112827f1b1a01941198235103235fc91388af1b1634ce04b880523ce4c1c263481980ca00e46ae427f8b5a184c2ab8d33103212ec214843b04f60c9c71e85ad2b2608cc11a827f006205ac4a6427f885210ec13d83271c7a00d42d69593044a08bc02c84d109b22e846318d4d1bde062c0c8809b109609fa6a6c03500ca268a40cce3d0b5a229c1128c49001210ec21486190c26187440c8327272a1ae4a048d4c903300d471e85ad2b26229c1128c4910320b0c75280631abb504c04b48198b5a00d471e959300ca496c03285ad046a08cc91380351c7a564c45382251892025c40291e7058649e427388191d4134ce71e830105e616b400488a7044a312435c8d33281234ec6a6d1d51d1534ee1198613046a5662699c3010466184c11a95991d0531266c98d5d1e663c84ac982330c2608d462495991d0d31260328507006a268e983945a844b229c72c89a3001210ec21486b9044a1c6416183270e552d1628b851d1e0508962d68613044a155a17ac79307f9089611a8233097a268c13a80310b5a38f421d84290c3210dc913852500b20c9c2ba8d332b2634ec1e38225266e087c17a8b4506024234a099586844b10a421b83c7236a1864218861d21c617a40e0822523da0f4c0f282f5168a0c04ac38ddf1cf62024ab79051169e0db42074b45845e2e846248b4503122b2610a8de885eb10a421b83c71afe35d46c3820f04b30ebc5ae422584620404112822f02420ab45648ab715a62bb45868af7089e0e3c23d864704b220fc40082f505ee35fa69dce3d0b5a268c214843b046a08cc91383271a66564c6e386190a4a15d48da8235046612f413a803100b2489c0198429086e14748468df30602084469d83c71de20ebc5678b43024207948f64d3b8422186430e8e1f0bd20184a1c87a11e7934ce11a8233097a09d40188059244e1304699957f060234ec21484371a9a0f1c1d78c509bff025c93592de9b8f14746c84d6780c64cec96f49a38b5a184c4d185569aab519c8ef940a934708d4119922705a516b64538e591aaa10ec4d184290b5a0c9c6b38d629b3736047598ea5222236ba6b3c273046608d425e92129aab10a421d85ad064e268c21882c306c2371a457c0350076362a2d6c0091c7a15142d69591134600242a285ad0b0238f421d84311aaa0d841b282c32a9e)))) (q (q (ReplayFast.packedGroup 6 0x2402982b500aa00cc4708211013620148f392191b263ba4a0b8e7a9b270064004805500a600cc6c98e7f254a3a3a6c9c9f7281a3c647884d818d6e51824fbc6b727ed238600c800900a2376a3cacf031be642349ec8ef08bb30064004805305a50ad628b80190012014402a8ded1d42084400c800900a6015473f80511bda00cc21d8431168a158c9008ee91b7247b41d7946307a650c20aac1550a42055415a8e5d0aa6387a16bc27300a600c20aace59056a397416b8155007622da0aac2b505ae360416b85d9056a39743ca815500ba02042a68ecf11c23aa20aac79505ae17640aa85611d52018c6c985610ada23866e0813b2aea23820aac7950d52130416b85d9056a055476787498a9a39720aac1551dae1d2402f89f7159304ec04b49f79006202c8c788f527164c1a3a4cdaf0e92018c48f4155811604044538749026605543688ea900c627da3cac2d70bb20ad45648e3d1b9a397409d87951b6623c26e6c56d0ac23b3c6e1c13b1b812b2615a85d9097a4a9c02980510d520b5c5648dc31be64d1c2b08dfa9b870ad416b8e5d0ff220146d9d1e71c41364e2b08ece8ff3084404d4795a68e1d2630c86130c3a3ce490e42d78bb20ad43fc82d700aa014402987951b261d242b68dc30d521c14564c8f111ea479c90c880b0992026c5648db32add370e73f8ded0d563c34368870111e248648ca8ee88e9301546c9805300a212f472e8dc31cfe37b46dc86ab00be025c402880b243223d41428701076a1b4c3688f111e2a1d247864dc380aa364c91582311162479c40688f1012e026c9c4805f00c208043698da31ba20fdc9654db3831a0a123a4c7190e921b049374d939cba051c09e8ec71b6615b476d86d12712386c478479585ae00642ec87950266051c09e88a71b651e5615a82d700a21fe43ca80970136018c1088de28f2b0ad416b805300a2015400f87f90bb2202c47a87951b26018c8df4d93901623d440291e7097a397475093071bc61c6437792a527123adc36986c11d761d2435047959cfe4bc473a42d78ff2176425e82b51cba08cc11a92a70aa6364c16b8dc3012e201440191e7231e37fc9158e7f1d4209cc470803101021e526e1c233046a0174031803104e639d216bc5d9097a4a9c045827b05ad364e72e822f046a04cc0a380ff1b9a477c6ff47f98bb212f40458033254e0b6a2ecc2b51cba364c2ec87f91b7b00ec2a98e489b0322dc72e47f99cba08bc11a8dbd1b863604099854d01fe3884179832511621fe48464d819b8655a46c04e219aea22da6e1c1471b862014ac64dc3a3ce370c9158e489b87154c72e4dbd9cba006402a805301de36f48f38d751dfe22dc73f8147285136f66de88b526a6393a6dec23504620194031805f1d4a36f41ae81308bb3397476580651b86176404b88051c37479c6ffc54d0aa63b3c9158ec69b9b397417983250fb639e26e1c0651cba17640998e5d045e08d46e1854d01fe154c76782f3064a3b1c9158e7911621fe63fc87da9b87015476394210daa4fea6c9c2b51b0b397430c854d0add360672e854d1e3922de2a685531e051e562a98db88bb300ec2a98ec6856b3974004822500ba361415a807f00fa176474d8795116e36047528e0d006a1b5404b8d79900635ce9209112916f002415a807f0bb239746c28e9b0f2a01f402e82250dae22dc01a8d7924da361a45bc6d70012017411280971006463c9c588b70676497476548b78dae089492e8f268f2b002402e82251da6364c7568f49006a37fa2ecc2b50ace002415a807f1b0a08943ca85d91e42364c756803525f917666c282b50f2a002402e82250bb21b5492e84e7006a22dc88f8d908bb33614004805d044a17623cacf3d1e66143478e45d99e42363478e80350a3e50aa15acd850012017401482251cba0ad436285d91e423b2c6de8d8d017a37349aa8803231e20549a48ea50106386c086810f06660cf479387190de249bc158805d0c3218742b887950bde16142c093a28bb3002402e82250bb2143436a94250daa14346b9927d1dc135d635484c68bb3002402e82251da6364c6e180350a16025c401918f0bb238840418ead11b31b8c46c45d99cba3b4c6e18d930012142c8888f490e32089402e8035012e200c40a9241017a0ad43628d850052022c0e085d901123d44378926f1aea0ccc3cac7190c321d0c2b885810f2e1e542c293a302193b7638c92809aeb142c02e8035012e200c40a9374856b3614004805d044a3974aa78e9b012e201490c82b51ae93a0e157835e9aeb3c847658d750fb63a0a15ac2252a9e39746c28e9b2ad2002404582d7056a020c112805d2a9e39746c28e9b012e200c92088052432009c7698e871b26370c710946728b644442ec8f070d6a3d247a893af1e993a6e2858f211b9b147c28c8f1d0a8a3bfa6e4cdab261a3a2a6c2c0090116021c16b80090102021c02e8e5d1b9a15842a28dc91db63b1c74d8db31da6361428c93fe9b933b749bf8dc91b8636bc9d58db8a6ff3b84401880b231e23d498388e1281e3d22983cead1d664d1c7504edd9cba15142908e1f8a2e3c1a6e6c009044a3b746e685210a3a3cca6e6c081010a021c02e8dcd1b2638846e18ead1ab24c1a6e6c0810c3237342ba410b9b82387c6c88ea91dc200d405e8339021537360138e5d0e321b1401486ef0d42) (q (ReplayFast.packedGroup 6 0xed40c948afa3ce486445948aba732194435e85ed114f18d491247498d7a14940439321233e19ce31a93da8b5b01dc0ba821903f50b5e119823505ad14a61da828486bb01c494b4325899a14fa15ad365055109662c08570844b0f6c155410b80fa07fa014c0291a82042c11280752811089672e810b044a0284004854d0aa6394c2878e48844b042c4708e5d0466186411a80a10012153405a8d8b1c7a369c21882752ab227fc19c8e368217238472e8233046a0894004854d0aa6042c13a8031097a0b241ae410b91c208d41178225001203fc1798e5d0aa60c9408584f90462096494988a7066622ac3ca88ae84b3089400488e11cba0c9408584f90aa61d2411a822f01fe0bcc2a6843b046610c41af8259056a34ec4a7895100610ad608584f91cba238411280090a9a0c942a98235045e03fc179874904b208cc45b84bd12d600c212cc5290f2a0962112c0a70217397421d8619086218743398009044a01ec03c807500ee0d7c2f3810b056a25bc7698ecb1c2216b42e98b0892df19cc0048225086201e421d807506be0ad4085807b0c32187403b85e71cba08c46ac85ad12de028c9e4496f9c1a0ce46d145ad9bd2151428d85ac856b01ec30c861d00ee179c56f8ae3014617ec552410b8ce6002403d8e5d056a01ec085467391c2397430c861d0a9a0c942a986731b2e01ec03c807500ee179c12188b71bd21b946b148b7846a08bc07f82f31cba0c943a48795116d19ce72e88e10aa60c942a6867312de0d7425e92a705a90d7672e8235045e03fc17983251bd21d241ae8e871e0e1e5635b879492df39742a692368ce7238472e8235045e03fc3938553064a1534339896f056a55924b7ce5d11c215341928553046a08bc07f87270ce60b2411984290c3210c430984370c3a08c405c8e710f4a1e8c2de83c90bca0fec0de81ff043919ce47082c908761864218861d00f613dc05c88a706be15d43a1878b0bd21f5c10c87a51c92394c7198ddb1cca143c35b80470ce5238600c804900110c961178235064a03fa45bceff1d424b8c6dc435d845e08d407f82f304661864309861d046222dc018835d0d521e549ca908d0daa4ff4477896f04b24a4c19895970add0d7630c82311dfe39fc36a86ab0e0225bc477852906624a4c750835d0add22de118827520c64a4c19988ab0d561e54457ceff0bb23a82455c6190c2618749ca8e750bb301c42ec4795808e23823a4ce791d8e011c6c24673a54a0ed49eb45adaada3b3a294cf03027e36e212cd08d027e36aa0aac0470d6e48ea085c61900ea15da014ce5d0052042ca2085452aed042e12c81551cba10ec30c8431097a4a9c085800901020d7c4578575097a09649538e5d0052151429485171d4114a60aa8e3d005212f412c92a70216089400480811cba10c421d835f115e151445585171e1a56246b3410b805239742a9810b0ac62d12085c0291cba154c08585611689042e30c87490ae900a671e825902aa10ec2188029021612f495385290ac60d7c2b08ed7193100a6014810b8b5a393a014c0291c7a096472e84bd254e154c33988b7114e04cc50a8e49097a4a9c11a8233006209cc3ca803b012e200c8c792df0ada042a50ac0631c6d22de25e8259254e22dc031805f1b5d22de21884bd04b24a9c21d835f1c7a34cc11a82330ce600c401481551cba154c45b8db91d420ce438889fe916f09cc72e8553097a09649538e3d0076025c402880323ce463c3ca940b098e34eca2c46738052055472e8553097a09649538e3d087610c402e8085010234cc1af88af1dae22dc01d8097100a200c8f3918f11fe131c33882a90ce63aca45bce171d423c3477486dd24d922be01386e9097a1ae450a410b9d16042c78647959cea3a84085c0390f2900a612c8e3d0b5a002411288af00ba00a478e92a7010a020408548af8012009c01482251c7a096472e81550d72022c21d8431116e22bc37492a701020d7c0b28adf1dae285638c87431b261a82457c00900ba08942d688ae916f48fc004805d044a16b40aa8525115f363401a8d5c8b5b39742d68035115622bc1128d911b0e0854a09809a915f39746de85ac915715142a688ae8b5b397450a854d0b5a285426f8e3d1cba055435c86190e321cac2a6855305e60c9407a8c790ae234dc6a681471d5222ac45b4d4d80ca4a846a64d37846a08c41ae807f026134ce0a38dc298f301948468e7f028e34ca61fc02924f5285600484df02aa397415a85ad1cba055426f8009056a019411280971006463c71e85451b66366c0328097100649041618dc9100a486426f8c79281a34dc3d08a15187d366e26f8d9b1dae51726d9c065044a025c401918f001201fc73092df1c6d0ad601380290d7210ec21887190dca1a846c98743056a159c7414d938c3210c421b861d0f061f5c3d28752856b186415a87429b0b3974117823501fe0bcc1928e790d6e238626391df24750ad6096857084b338f400c800904b2361472e815500320ad400445d98dc64b6a12cc08b04b20a742ec4795812e20148f3940a856b1ae438c80fb0e5509660aa80190012014c0288055087610a430c84310c2610dc30e82b51c6e1e542949231240247b43c983c70bd216fc0f288e11b2639fc774958904b1364e10892168f2b0ad400c800900a6014402a8d93028e1e526c9c1550032) (ReplayFast.packedGroup 6 0x476c3b7878b1a5219140e78257082a210c420917d108a2e3c437888511362d141f7829d0e2202dc57182d9051231d2344cd2f19aa1e24a728688aa2b0a7463a8cab08d60b8441292a1069153963e394e4aa0318e49c549518de209d44a886a105d611041978051277d53962258cab06e2209444e892d279a535638887a8a9570604a4f53cd8eaa1da46bfc7b70c52348a344cd7f0d161a3434487672799529639492cc9aff1c443d687631afe1eaaa4fc289079935fe376873526c51e26a4f8d2f19aa35fc0fe93410f3e1e8c3c694ab1afe07f43cf87890f061e34a525069886a109c21d9068a97310d421383c8a967048c01854aba7fe112c63a8ced099e11a424e889d106624b496d940b0c521ee438f82910d9952a613191b303f552969ff844b18ea4d8c67682ef08d21c7424e871f113a5184496940b0c521ee2a4fc7411a5d52361cd875298b331642048b46a8ff33b42048b8ea6c72a4c54b86a09aff1d040fe93630e4e1ca46bf5363a8fe0b9c9b181fd1aff195c2c093411afe1e7c3c4948ca9231d543b487b7233218a45f1548d88be12343d7946f1a6610dc13983c8a91712340979204a6d71e2c9b55487873200c2a3fc2970e1a1d9c966546f88be46ac8e1839b0d41519e1a383e104a1518622a862d25b647343dc545d90664b6a3ccc1ab25911e5e3cc8796a8b3066c018525b8c26496c2ad5069a38641a4220544188da11a460d543b86e20dcc621543188d650c2a1cd1bd093d416682c8fcb216604e47ff543188d232128fdc48d23f550ae1cd8440a853041c12b5425839e09421e7d2b7079d508622091c305d61a82a0cceed1115505e90c82808e9b1d34350541382863e4aa07c07518f1502e5f792f91a45502607e8beea8030e2c85e53ff86e631d29fec295065549f622f836b06e232ac144927ca7f7196c24790e2a7ef06c412653eb8e7a1a829efc37110491e5e3cb86a0a68f18d49a34e8f8c6e3a3a9ebc2eb0e394f562c08558a79b1eb43d3870d1a654f263aa92c8a75f1e349a053ab88d21fea9d2c8a509354e8e3228256a73b11b412b53978b023fda9c5c5810ab54dfe0809182a6eb041c0e18250a6c71cdc38e535586ee42f29a3c4cd0aa93b2e2308ecaa68b073c988c64504a94c3622f81b1261703f412653078356170a97cc1b125914bd614882dc9a57171c69552db8c5a54ca96cc397055a0fea966c4cf0d994b2626685c285731a843c382b907f54ade21a832ea5630e5c78c4d258e221eb23c8c7550ed234943db47878f0e1e4435052a7838e0fb41c68f18a54b06041c683caa54321ac44d5115872e4452692c6291a494a5e23084a0a5030a2416e527d85ce0ca293dc4ed0bd549b60219438a4bf1b5c9ef492980b624a2470c4ff11c122ce02188b286bb14141ae523780c64b32912c6d725c948761179556a42f112caaf4e8980c63a228dfc50b2621035601f80d4a36b1134a7251698a2a4b6288fc505252d444635b93ea9c131b549fe45118a223822839c51526893d4627f93629d6f006c95b4e878ed23a1a256c48109591d2675b87489e9b1a9ca0d45298d6a14a26a4c3711a913d2603292c89e7b1224a804f398b3a5472799c5952a293c9e32394909e431184a554f1d889e5232006c03500193c6622f94a89e2b148492f4f11808650ea786c06328313c1e01f940a9e07011c9e64eff808a4f52115c06925e905ce11581728fe309c43f8439584e20e52172c26f05c92186137886090f312dc43c4541896e150273dc6471cf5397623a8e5c9c43192c7104dd18c9637426c8c4571b21363632b8d8c9b1718c46c54ef1808e502a76ec6ed1db93ba6038945c9dc30dfca594edb8c52535276bc51725f13b4e02292a49d9f118ca374ecb8c6e521a763c4812609234e11788d2919f08c44674ebb88ba092270bc6591c2d3ade25e92a69d67021c8da4ead80b64ac2754c47b22fa24e47504ea589025512750c6471cf609543b781c10bd13a6e126939b0ab93a3e250824b018247fa745c1af04993a1e1cb81b1079539fe323892b126e45f449c88a504ae53fc19e88249cf711ec3e14e7988ae18b4419892d047652948cc4e758c52062c22b823a9cc30ab49514e5d8c8651fa729c64d09121f5a710c5830ae9387e2238373092d386e323917d127209541ef87c29c2f122c09782669c231bcc2ed84f69c1b4e742ab4dff88c645a26fdc0f129f137ce079951a9bdb121c1cb81dd1bd31e341fe4de383e24e926e8c6310b0619926e6c4610491278605e803d13c1372632281c504a910568be889b108222142048371082a125a256c3870959305e23a8c169b8719646e0c11f23050d4e1a987c29b7b12148394db98cb6123c3eb4db38c1a18546d7c769297136ae0ee848707f1368e21a842505120ca26cdc36106ca0304a4f4d9388be364a6cbc45f0512364ea4594a89b2318b411e4d8d8e761e243e94d8b8b06156a6c3c78b0f4d36163ee864d1acf1e2c3e94d6380fe4a3a69bcd370ae9357602c92ad2989356631c824a9a9b1cd43504d3b890633e269bd293010215ba699c789261531e62479396968b107c2348aa5092d2b8e234836d05c2125c2108aa587aa0d1a50ac61f0a8615d24b7c54f0c3d2546360957291c300ec354892f0daa1aa495a803b11e223bc8f39241099217d4ac048b780721aac49748b38b56))) (q (ReplayFast.packedGroup 6 0x117c46791a10f5e2f6c14495d1072e1e3424491091e320f1c1fe83fb0ed21d8c0ba8083036e07dc010865312a2438aae8c789119e573444d889d22fa112c5f18b2b17662f1c9ba8b96ab9f22744124bdb851208c4467845f0f5e196c24782632386573c5ed83970f1a11048848f19078e4fec1fd82eb0ed21d8c37886a1004206da5edc45f0512233c247865b04c6573c8c1807d286257340fd878b17b5573e1cc8175078d2f6e32d848f04c607048c18bdb27f5573624f849d0892567a5edc8cf113a2f6cacf844917c5567e5958409178d2f6e44f808f113a233c1d2844b082a2f8c2b6959f16562f6c86081810a16085aae5c44b0f6d57263cd90e2ab8f0da415f8364aaff55fc3e055c5872e46b424287b30571570e0ef821cab83194475955bf8ed206ac1e652b788be4adc1e355bd83aa4aa2addc76705220f32177c2ef0e3956e639a871cab6f13b429c55b581a23f2aad9c28f079956363b7934097d304e487849a980ea01f410d48cfa71a56341cb88cf27fe26a422582ad1cc236ac0e081e5187211b424e889b113a45f441982550c8a2fa2ac6c8cf27fe112c67684692b1956c69d28944ab5f13b42b955ad83c613c42f555ab9cf6569e8bd8254a8db39eca368254a957183c2ae4c6f90660dcc9854be998de2fa2985c89d0939310e13c9486919f117c4d4844b29564c2c0d18a93152e0a2462188cf078e30e41cb91a319d9310e22f837718854c2e4d482e70896569ca5587bd0fca4d544d451a388de4c2a467c45f091653e48d180e501ee183430888cf235600c2908d4ff24223d62ad4c1df1c2d26ae71f89aaa95752ac69753e586ee4f92a55c45f2956068cac454ab93520b9c22594ab2b4f0dac93e8bef236e1c7cad2c62d2b37031c3dc955fa39a3642a55c9a929564ebc2348ceca957112c24e889d135252ac5f793e5925a20cc3168d910f72031c38f93e4a9570ddc4d4548b8e82522a4d5ce3d235926a609989a90fca1f54a0089ab19552f8e4968833235246640c08755293d26ae4d487d50896566c237849d113a24b422f87e5135653e48d190bd06361884aaf952a9357566c23789a90faa112c24e889b22fa4dec44e892d17c6524478c8c39089611bc24e889d125a5244ab7883304f210b41cc94ab08de127444d8939178e26ac72e8be925524022acdc9a91a5d46866568825113a24b4419845f08962fc43168e791b221ee421a80c70e3e4682acac7b305d61102884c45f052e1d9c1e44be388d60dc422f83970896127444d889d22fa24e44968e7917e256545f19108ab2b0e5c24381dd07fa1dbc3e1860728cf566c3db5429845245f4435946711194dee3239428a61724ac49b8e1b274944267ac8b969e43076c9bd4c43851256524d4c9a926160e5c24487d50f5e112caac8789093a226c44e917d10ce24b4884822f08c2068c7908441078e1d5416f827b0f6e1884303824d018e30e41858257020e310a1f0d4310896127444d917d195633b461c8c750452094417083e12a0d563624e9109913a20cc884530ba71a50c43ea844b093a227441989a9221331d496d8bee935326a43ea8ded072e3cf43c4845f0896127444d889d22fa24b473c910903463c84985955ea21356345d949a9a21226a4ad1cc39020e32aaac4c0fd04892f8e5cb8107176526a6a18845f0faa112c24e889d125a26a40d1930b0f6e1d54144952a935332aca1887d50896127444e8833125a442444d917d2b121edc3aa86572b4a1cb43dc86ad10d61ef4ad192a1069a09b4171959f030206ac8d48be3172e2f1c4d4875704a255b415091ef07b64332ad2d4310faa112c24e889d125a226c8be95890f6e1d54ad290e30f16568c65293a318115696a18844b093a227422f842d1cf22fbaad1c89d1066226c8be844b0f165634a55d4ab2351442622f82310f5e123c8e1865b2212460c13194f9025604940ea80f7152e00c2884c48f08be08c43d791c32b3e065c0d39109152e4aa2ad0d51d2351567ea1887d50896127444e892d08965244a4f52a188d60d3c9508824ab3b0a5c3b383ccab371d5478c55998f1a4feaacbc7551e41052e0a5884298df4b6c63743e187c22232954c12b255156561e383cd1b461d5438f87b4ab2745fc12a554faa9e125aac8c28905a956365cb956d17d14af62ca92bca617188498555898c0e18b412b8b96ab0f18b43dc5585871a2232abfc41f06820faaabbc47704ad4d36096934ca35708cc1cc91aaaaeb18b422b9569047555c638687670f5152ce09494b2aadf0a540d383cca28f44bc83f83db228d54f60d6953caadb041c23b93a2aad347348cc556580f6087aaafc7550f6d556632d9002aa0f11ac41282e12a0e226aaabc19b035a00c2aa7d17f04a154768de849ca9cb077470b540ba2fe12728edd17f04ad2d160e790528f9302dc0e0821e8f1311ac2368c088d131c6419444158f1233546978689082a2d143c6876f0f961f243c5879f0f46476a953c63512bd476e3ea844b2862127444e8833113622048be8ae31a52476c63a92db28162fbc9c685f5171d476ea1891db016e0a2416c88ed91da01fc88451db99da2e3ca3f92a6968b4fec3ea8cab187211ac4128107113645f412882570382191493d8d2895c732ac61c8ced1a52041ca1247d586e232aa20ac7d5286240142258cab187233b41b88229020e) (q (ReplayFast.packedGroup 6 0x4f47f35297a81e02e262fc63908c254f262cc59d0c3d2a6e62c8c5e919f111c24e4871853a0fe21f0c8710f5e537c230822f07c2196c24791c32b3651b449943e1919e008465595f310e231d4ad18d0b2a0e58741f049339d9611841178639271a234c75b9296919f21c43ef88ce90e321c446787e50902537c32c9183024a566c230893315322a6c31c945991a64a5ea2c9296926732ac23c94df119e21c43f2848108c2129c1b595f708aa19648c181250202566c170863923c6234c94b80c7033624cc54b8031279b09cc13c83c8926700843d28a5b279a24ac499886b103e0d1c0a4829d29d1540e243959ea8db08bc31c895e83631da431b81b090e3233c01087e518ea32aca36847d1a5e51b417095f106de21c461c546d99da57c4697845505c20dbc61c8229020e4dec793883f1086200443783e3068d21c60838870954b191c23d917d127251b2467c021154a50eca819629119e04cc1c590ad0cae51fca7ac48929e958ae1e386c9079558a65528d0aac4f121c1fd561f810a07eaad2d62526f5540e0108aa5287604ccb06543ba876587c6475375ab4a56120d8c1b123012a96a6f84611afe537c23095e11872540c01094df08c231d465584ab2bc257c423e9375020e0b841b78229040204cc22a8ced03862a94800905300fa4a4c9038244aa0712bc5c794df08c2068ca81842d078e0b2c1115625908a1082b11c2d505ba01e49045375a6f64dd46775621820e3c9a7becf7d0291587e1b8836f18bd537ea6f8beeac3b122414e8f96ac370a741fd56198e1e0b62ad9c1a72b65537ea6f8cab0c5a459cafb558588de1272a6fd5851a150a7e150829f29bd57ee03e81f4aaff11c449c88812afe2232ac2ccab08b257ec0109585072e0f241e5827b030257cc22b91a9106e21a463a80d12c2f0b8418556158fbe023aac2ccab08b257ecafb82e101a2114c01095f3044e4b6c418883710d20c2c13d8ced079211c4ac25613890658463ef9502ac1f469c24e560d8716582e3f290bcac13469c8cc5607919e342aa48c397292158162409182ac0718d42aa560188e211e467755ff8cb2400a40ec47722fa21ac12b834d0c762072afdd5fb2bed57f63fe8942abf71d54ab48beeabf34b6c418917d2ada34a2afbc02118e91fb63f68098abeb31d4af88c3917de4b6c418917d26f634baaf9c36f18e921c6ad5937b053a21c2ab4d56925b52a9641f8843100221bc55247bb90761eeaaf8c47708f230ea438c871068d57be2388227107157b630d86110b7d574e37295d2abd7099461c55e9a37a126aaf3c2e706ee0ca2af2c1db2721578e3158449031608eaad2d17f26f50a5622f82952b49578624084aaabbf1bc43a155ab8c8e11ec1cb83fb2bae368e3b781c12b5500860108da31a15502695493909f43115c8d44da39f4210bc1c191b71b465022aeec59b0f0a1d8ca4655a788f6191cad394feabb742ac1ee90ce842f11ec10b55d98ada17aaaebc39707f1503e03b940eabab1964acdc26300fa460a80fc45f035a03dc1224fb9925624e472e4f9d8c2a098a7b9d2a904bd3da67b98fb90286407a78ccf731ed204e47ce4da38512117c22b8da31e320f1c3aa8181233247348d44da38c5a115c21a8da3236e1c7cacd55d38dce438a84fd09f25260cb2ae8c4ed2b7957164198d909f4300847d0845f094e342aadec6510add4c3631b930ca7bb15b48745221803604c26c6c76f0f4d353632b8d8d1a9a1f628a4c64508f639740e795a6877b0ef42205145910220c2894c181043d445e32c82632b7a460a7d0c0210706342a7cbc3971d371e341fd481d8e5a1f620a6c81d029935fe24184aa992f01f484f421785ce0d7c8e781010e5a085c7ac48ed852e364a44fc481094d1e462409172882b01e488b4217a2f653fa010c4930041023e3c68db88043023c173802106ee03f48db408f8896023c3ea846f093a2274496802108be0a2410b83971e320f1c3aa81b11afd085e467808f0f7a1f945c7947f05121f5417983a52236085c3c891371f460b44162914922521aac36b93bb0501085e88d84f90e22085c16c914923da1aac8a293dd0501085e27c913705a20b148a491290d561b5c9108280811f008422f88cf074a1054144808f072e3c641e381b10896085c49b88a527be2d5464b8601193d085e3aa87b70f6a188438f80fd1d35023e467947f0faa42b4a1887d50896125c44f808f113a24b444d888122fa233c1d2841500422e3c10b87918122346a10bc2891f2e2e3c6768791042e23b27cbd3cd29711e463f287911f460b443d648ed98724dd465542178f5e08bc22f865b091e23b422082892b8a0b447d18f970f4a1e8c1e68fa103020f9c10b55c5871a57149e687a8ab8b1dbc3c583ed038e34a2ad2c0f7064d567e3c9949183e20ff29fbc1c307d94f9647f88f8a6ab18dc9fb527d8c8e222a8d0c6390ab52f8e9b985e6804300841b587d524fa2fbc17391b70e3e112cad24bdb872e44248d687b12b8926ae23484090935008601089ab119e008423787bd2b9a22743f288cf0896433c5f1959e93570e5c237844b093a227449694911e311866939875e8043008430c87e526a9186601087af091a2f6c1cb91ad135618643c6808d06aa0fea5edc021119e0994a2095cd113a2f6cacf837721592f6e22593e492a3196c24788ec8043) (ReplayFast.packedGroup 6 0x342a5c8d6a700420dac3f292ab17e232b466b8d0d08a218b4412889d106624b4a2a91a91e3a46640c08b91076a0774b5752abad4e1f9495596a70fca0dac01081dd2d662ecc63d8c8f089e11bc24e889d106624b4a2a96b0ad67008466a96a706d65accae7cbef1a165154ae756b383ba5a9c3f2836b17de342c2278825113a20cc49696b1a35246640c083b52d5f446c165821ea5575a9c955531da63a3352b40c41f071a5a02b56c28b01f60caab55c0fb01d250ac7b956a98d0e1d0ab53cb3d2d4b0e0c24091c6ad47071c94556a1873a0ff2b4fc18923515a761d69198acf359e444d538f896a4e3ab4dcd2f1cba34a2b4cc46908de33bab4bc79b26815a368be893907c253fc080968cad2b0bfc44656938a161b8c49d56918b2e1e72b47c049043d5a0e16a968305b55a363968368ad170b44111531da63a342ab44d00506b24b3aae4c4892b9112a623e84a8ad0f1ba43505685884a0ff25c2c18903222e12b3fc05705b1580633981b8abf358046428475195957d61d4830aab3f45fc9a2538f80e24e3c7744b3d967a2fbaa8ac71105b5544624282ad06fa545442289431cf653fc3b7872d2a2154561be847b0c8e0f8412a810103823296b3f8dbc98131d548c04b3d98ea2cf4604837325b620cc44e8c3908da233a604cb3d2a2a567c68594f109064b6c418917d0fbe0d9c67695f9194a4d14604559fabea342c655837d08fe4b6c41884572b3d59be14e810106bd5456b379514acff10d4730566f9a1654b6244878d0fbe54b2afcd5f91871545696d8831167a57d461c8cab1a160df424296771a5d515622b966ea2eb0e747304b3da2ea2cf45f74b47893e342a59ed65328aa57bc22b822727fe00842328231168e54543d7848f1a1633b4234849f071e226c44e94e1111a20cc4968b3d05be46a48cc8635088206043aa85c12cfb16642cb83a2abdf33b42028d0aaa2b34bcaf78d0b19da07040ef838f080a4a2c6944b4788ae342c6769653080a598c8de8b4686b708c43d7848f0cb64b3c802836704c6566c0fd817b0882030e1ad80c2a8ab4ffc243945503ba57bc32d878d21c6545c1ff8d0b0e5a5452af7c45727fe04ccb298d2f1a16561444e8833125a46a48cc83b31c2e0e2cb195455a7fe342cb298b471066227424f931d88162e3a955d653171e342c20590cea2eb57bc9558bef2c2a34bcb298c75004255a43aa875d1a4618d4b3e8cab06fa0ab498e91750f460b5475685c328aa16f28bac2ad06fa12048ba567da5b620dc43480d108aa0dbc170847906160eacb3f52abacfa4aac5f75683809a549ab40c3fb053a0d221d3c41f074e0c2a955d5ef18ea4b6c41b886901a2585422a84810266594c655836f05c20c2c69784792cfe0ea41d3865923063f34818805125554c760ee931cabdf31d40108cd504ca33b45f7838f2bde32aab3fc455044e20e496d528b88ea1de49458e5cacfb0df4257567b856e0d7a942c761250959e68be83e0acef45f449c8aa5086a48421a7c2e7239624f441f921086970d3c20d834aaceb115c3168227107e211449687b923321c7c1d6832d05be1082b39c71f0ab159c63aa87a6a6c307949b0566f906624b48d4966d87664662b2cd65911a12d165258a4919fe34cc26b8b44acd71aec3b64b478c5a2d1ab2cd55d092d327e6478c9f195a5964a1884970eaa226c44e8939106639748d48ca50c6a06048c05669876a4662b33c7650f5931a6227862b032208ea59ecc6919fe2cf496d54e18c5a0644a705665913a598e234849aa397115c3168833125a472a908c47b24212d1e78e92db168d598602581b4a68b11cc9a251cb9b22472c3dc565f875a031c38f888d05be0cb2b2ec1d50745596e373879ca96f073c32283ed296e0952af7c2e108aa57bc96d5659991e50c45d98c8f2c12125ab2bc47f06f212a2b2ad1990c5a24d43fe8f1caca7008466a56518eca1a823ddc62d08ae1eec6c8564d8c8e0952b24c05300a20f1ab03c13d1f0556ae223830ca7d71cdc9f5547f8796015c1e44e1b88ea386c4184f598c8e11ec12a4c1b88f6386a1f0c47b1eb100861f0826500412d1631a855c80430f8401093af1a5e00841f08485055a56ac61c4b3da37a387a010cced167a306c01083e11872342ca3f93412a320f445a28d289837581c59ec3e100421234b084021ac9259340108c1b184a2cf42048a9b8fca433a010d64d2c921f948678ced00422a6c9ff96511a1a10245c8565188e6115470d889b2b0a342ab27c49b22fe49f2b26c3e12c9711648e95649ac0e59241f0837d22e559261f0847f2c0d591e9ff960aac8b160432a84ed025e15c2b21c65b025e385c3a093412c8315d42bb8581266d58fe17680e701891ed617e87b4ac7b1afc35d83ccac7713b45f1c65117c54ffe9ff8d0aac731cb40808362ac6f1654b1ac4cd23f158ce3f29136ac631b04395562f835a0a641e6562dab621f12b14c2ed0189587613b827506c157dea7f847b0c8e523aaf9c6c50e55567e6768d2f28da30e2a9ed5fd0f8953a61cb87670ec60ae2932c7b324c91cfe39c873f0d41537e2ca8635099a16f2a36c93928da1cb4a7f546d88e608a48be89391eb20f94080888d05be0d92a15c1ed03ce00c27f3c63523010f9623a86471cf60f9412a4f698f6250aa178c05100a60f32061c0c305e13c6678c8f69026a))))) (q (q (q (ReplayFast.packedGroup 6 0x10146425375a5421db29b7cb5509261f54b0590cf16aa0c4c010936f19aa124c099838b0faa11bc222849d113a24b49018edb1a454dbe249802126394a9e22587b8a5431e142cd85e4a4a30cd41f451f7a552579401851a98de649428aec841110a3392821c2e1089a20026d1c45d208533961c7840727ed2e4600d802b03752d561898b551722342a66ec485055a11ec3238e611b460fea65dc86710020eac1864c25a3aa1c64b544b91a9462e425cbc83f10862004437838d2c360d1a5c8cc3906261174a7b8cab2be231d41708455004233541148d2f26f620fc400838f292633b25aacd0b167b1174af048d1881650e478e4313967a2e44953831311a21d045aa93af00422e5c5f8cced080a33525cbd36b2882112c24d889b22fa30e467693451a512d569d78377004232ec5e88c2519ba1d04239838f091a4dac8e78d05053a4d140e7883f1082515444283e887d70e3c23496632aba0faa468cb3d1722522c189431585162fc2189cbef2ca60c5459e831311a21e2422187d516a92e16a2a883e862b008466a8b910cb60c548018b3d0626110c9538d0b0faa50c45aac49d113a20cc4969455215a0c645a3d087069759a48d443158626108c21292a717220d2c95392ab254e0c54a1895cd113a20cc5cb431596ee18b418a8f1c86974b3c080878d27f60fec396829d06961f545a3434ba5560d2a5a3c34b168e4a842058b548697323c1a58b4728aa21b25b6c4052cb10c4e5f788d106262cf40108cd519560dc42358449093a227449688331136089c6c891a92332597cac34b4581d20cba571c02d004e04c2438c4890cae1e5c39a90e2883f107c1c68871068d0c4e1898bee94971e2c96e43138042335452592a706260dac5c887af1a161e2422b8ced071e1014a7084971a46226c8be8e430ce62b8a525c0211496335253bc82b03a5292e3168457172212241138313167a0dac4688789093a5adc44d889d106624b4a2a8d912352561c8cc80c7019a1c7c3ad83ad111a0b7c19782cb059a3e148628135028624bc32b900123ee28d63c690e291a34a9c685431397de008466a8b3d17224a9c53b844f044e0dac1898b4511a22db46c891a9018e342ca18849d11362274496958723321c7c3aa83ad111a0b7c19782cd0f5123468e6844f06d600843b7879f170a36448d480c7030228d45259431071e113c113836b093a226c44e8881111a24b446882df2b0e070438f821f05960cba525c48f0f5e08c48e18a4b22ba33fa51ac48f0f5e08c48e18021146a33948aec5c32666135cb3e95951a652e162278b6d906622745b68c8f286212725b6c8251a152d16316844f044e2e4432d848f04620dac95387af2b36098c18a8b6d1e3a2e141c78b5526ea18d4238889b113a223449682df18124dbc2204315906622749ba95cf22ba342a189cb91254e2cf46dc844f044e0dac010947d05be0c541758313168a20cc3fe889d2b9e0e3c21084692bdd2d168e6844f044e46a45a29431093a226c44e888d125a5a72af7c471191d573e642882519b955fe2028496a8fb36e43c1848f0f5e08c432d84412afe0e8a53bc02119aa2e4459e848f0f1a4fec8e6947d03ba0ffc1fe82bf086a0e741cf8735091e1ebc11891c314ee1a2c39495cea8fb4a9c1b58021263a2d1a9bacb55104a2dda5a3cb97106622745a343ed880e0fb2953cb91167a34ae22d8383292d343638f832a99df11c4a3e4cd788e20e3c41c4a778f5e195c3cb92a714ed1e5e32b86a10f2e1cec8714c3b8e5a0d2a5f8c0fb064d2e4659e8b912bde4dd45f88265187634340108cd71a5633bc2028a9a9a57343423683770042335c17382ad1b7a040454d9455107e095c1288645038234aa8e5d1cb11391d463a8859d074557be59e8b9126ea59d4af74ea18ca23a82b27c47b2c9d5ae61cf83faabdf00843f290cf19aa30e4af796af86ee0ab4242821687730e3c1dc56ab8c1a15d2b16c46f2c59167e2cf8752ad4f5acc3e24fef9fde05140a38f6ead3f18b4b5b5325a64a0b4a7f7cfef02823ebab3ac265172157e63d883a1088148468be8939242155fe0bd8262a3a31d74314818d23a14dd65c8835116792e162278b8523512e5e227969f171d2db6227969f16d91efe39687be864b1c441924b919a5e32ac5c8957f0f1200841b88b97177e30442249374972f55fc1b88b910f121114afc9375172d57e63c4844506e2124c3f2849d2d722272abfcd2f2ca62e4459e8cab1a162fbc1c1845b089e57c4afc8d912352031cb3a957eabf320c48be957fa6f630e264fc45b070653625c8d6a7172255fc64f4c09a35246640c08c08993f008463d8c8f190a10145d98449239a1f5464f557f97225a9c010957f17e233bc66b8d0d080a1f9422495f906e2125c44e8833235224b4b5791990eaa0ed43d682cd223555feb5387e52d562e441b895f900422fbc66a8449093a2274496889b0892089c676838f080a55fc8cc96718ede59c2b5cc02119aa515486756abad4e342a8e6cc69239a3b6aae7d6ab065d2e46b5380211722573c5f88cad19ae3434b57c3712c665abc9ef56b388ae5acab5bc40b2bd23c72b5ac28b01560b72ae7cb912b9d5ace49e8945274b51549d256b18f261eaaae7d6a70042573c5d98c7b191e113c3ea95852c665abea2a889cab9f5a9c01092ab2c66573c66a52ab8faa) (q (ReplayFast.packedGroup 6 0x1c442a4d9bac3a366aa9dc6472a754dde368937692eb273c2fc897496e35b8c67985ff16e15b8e30185fd16e55b6622496d8abf308ccafc48ed8d7623b273fc46b1cfd575e91793372bad3226237846b08d23222b70c6bd0a4a4c82b6fd39b078d5b7622a87b6adb7114c11e532383ca4c8aafed5fd22c554f6a9e823cadb357a411e4b9f832e2e7ab6bc63f0c8218f461b557788da37228bbce791b2210d48bb524988da49227b5c1072aed3c6678c813b026e04fc7b5569b8ca2179ab03c08509ed20f641e8660abcb1bdc3504f838c8220c4419917d11ba095c09f86609ee33e0cb038f7102823eda584d3bd09ed2ac65588aad0bf22c229f1d3e32bc93ffe7ff969b1ee2051c80356d58c7e12c2b69c44909610d4e1a98660ada333ec2fe8d02ad9f10b421183c8ad9b05e40db56c584e65b12b65c5d109c52ac63018ab0a6ab11849aa53ad8b324eb2563c0fb158e1562af2d5e515595b263ff83e0ad8f112411e56c584ee0ca2ac2c44b2b094f8e30185fd155d2ac62fb8ab097571c7c0144b9f8b3a4f8a5cecbab173e0dc45ce4bab86e60dbc5d5428f851e01641e656c397ce17fc5974cfdad862dcc2fc8cfcad8717fc2f88b74ad8311bcb0756bf88fa11fc8f64ac780b62b1ab5ec46118860f2c1e482732aad5aee31c8554ad53112cab5535f84e64d7ab3bc2732ced5a7632087ff04a5253eb4e894f06da2532b4ec37306e2277a077c0ef00614eb61cc93aca7c70e649f1569b9ffe04ec09f8f8aad1b006c00c8130ad07195c9fd848f266e098aa10c45f284159f621190e2acef09d4169550786da541ab3ad0870612431ab03c13b026e3d9a7e9d6072cea3f4c09a8f8aaceb04e409e8f66907b20f412a5607a00e3edc0a18f709fff3ffcb0390b2a0331ebc1cb9018acd301b41125659834e065c9544ac788be015402c83ce95872b0c5635653832e069c9a6565183be179aa43c07d00fe575a602c461045e2fee8e1948708812b1e5fd8c0506de2b1ab23c42d21c5583e225960f2b9535660798d5895872b0c5fa837115812b0e1b68373158558663208256abf7190423695eb8cc220f412b55e58bfe2c1aaf0c6371d9d568e08f9546ab0f009400c81bca2bb11dc114915c8ec31d84b2853ff81ea161491a52ab8aea187c2cb873ea443121c6e151df823e4b3a8e4d1fd0445343622b8833125a3644ac380c71a19370632c84811b81368e6d184aea2bb45f4440888d04a20cfc1f45061855a535a799d1c90f71368e1c4817b162d2d561c79042862705dc220417b82f60dac1898b5503fa4aac22e90609aff11cc8ae4bf1a3be27da5b6c6371e652a5e03a922101710fce156937d1b790e8e041920882f72d540fe817a862f00e4b49417b87e62d5418b817b0cae0e8c3e987d708ce0084af08ced1a1630e45f8844b219a125c800889b223245f484d83e704a10fce0bd95a28217257c08543a396aa1e2caf0817b19da34a41d181cf18710e8e18b95e119da1dbc0108b6c86b7257cafd431786262d5422e8d7e82f70c4c1f98da302f645ac9ff417b96aa1ebc189865b200a0fcc54b92cf2bca44642478263045e05ec18b94f908c2573c06091c31e410c5e0bd831307e62d54af2865b200a2a5c9679119091e098c6dc822f07460c5c23195eb0e1e0d6c5f88b55062636e43c183f31b462a5c2478a491a990d6e1f99136862f4b3c24790050f5e470c2209619018505ee5aa848f06ce1ebc189865b200a0fcc54b92cf2bca4464131959b1b7208bc0fd802f02f605d41ad84632b2a11041228d33062e1c3c16a435babca0c4c1f98da316aa0d6c2308443091e196c13181c11b721dbcb2955e5811e2d521f9d64716aa123c32d8313045e1ebc09983f32bca4b3c13184632cb2470c54b92a92cbf03dc0d0824487e72d54247865b06261ebc1f9959b04c65964247808f06ce07eab2cc463045e05ec0ba92eb04892db6685844b16d90fceb238b55026657921d1c3f30745594e6768b6d9a1633542348b6cac8f2cf41895619891e445c1458db90f06196c8019005259e446424791171a9a02acb0c4f839f963e0c09a8ffe92bf00ac01281308e9b257c3a6861eac3715b42b38536abe31b1c3b655ef8536015c11155ebad061eb2af2d68907150e8e0bd83a2abc354bc5aa55cf851e02ac16943a38e9e0e8aa26c2e128990a4e38780ab05260b62a5bc38f08e652daa3dc44f0c5651eaae6c6c10ed950c631c81a1286145d60eb9174a31b463472e55898896101476d91a7249555763b494a0a9ef073c94554a388c656221a7c45b08fe0de41a74e8b8c6e118c07b8e8aa88318d49c5537b88f24dea9b7c65525b94c7624296769d4311141dd4b559a5e4c745aa802117e22d5498e936f06263a840108cd519da1114b31838f113a21f4a20547d8ca23aa2a20c02119aa1114a2082e708c603f4ac48327030209ec1db54418926591a750cb55263a4dbc189836b093e2274496889b127245f4010846f19aa33b476d969b1a461654a208ea11871510654b8a93091619542ca86392b36098c8c1921d23fe554ca18c0f9048d313e2228447189d4c769b78b550626433c24282ad0926008466a931d088a50c4ac2836b27fe085caf55431890a0ab444d889d125a3b6c69181a5286230e466e84352d1950c60ee821ca7ef1b7437087c0990b0c8c1c54c7b98f6) (ReplayFast.packedGroup 6 0xc002829d1d3241bc74b908d1f2a0f6c2b182d12732407488785610f260ce41b186731901001627c85792e061d3416782c927324cdc2e4800b0a1e454488e914320f6221c1ed806d041a209c00294648017143c8954003adfa1e843d1800b0032000c06e84f90a0614741478033066a4cdc1164335859e0b0c7cd428f9f560b24896422d845a0b2475f88aa845b14747cd8f950e920ec414780590459037627c915b225e0b2416182c71f563ebcb0e908d227a4cdc3a48215281a037402a885100c23fbca17400380161e8c00190f0802308340ac40038f46000c28190e88007006400587a10f4600cc00880031e863a5c28e82cf1add000e3d187a100160064019801109f24cdc06e96fd0dce083419a851d211a507c16685a3227a05641d990490b660fbc27b808109ba15a48119159027648dc36e80030e250cd600c88ab0f461e840058033002213e499b80dd00da5bf438786e71f5e3e5402d941f059a168c7cf8159074a0ecc14d8f7905e616cc19a83ef8bc24ab219ac8ab09ee020426e85691eea3ecc09f887282b30f6c206888702b2463c33c4033a2b63d8c28e88ab1f690046b7e87a30016006427c933701ba0f6c38783b10d6a004421488ab00664c842d18159041a10320acc889110e24448c796f881bb41fc716851d11563dfa008c7a30dce1e8438784f900320a7413d96fd002205641ed80dc82b312ec14783cd2d9e0f24aeb93210b6610dc3a786350c3e17846a6879c81bb5bf41d884f9266e006438787a301ba4e6401993211ba232d40ac822d255a10dc21883f8845b5c1410f8b6482b305642fb8cd082b319646088ccf038a08845b140ddadfa0ec43c98cb4806700cc02c970528c9004613d933704f2009c00f84f726421e4c33984291ec638b41e483b10021006600584bb09f25bf438787a10dce1e8c21587b10f663d947a286a10a3a140c1398275279a35c47988e991d824e6499b83b10f2638bc008c3db1415002e25d870f0dce1e8c2a3800b0ac60374008843308561ec421e87b31bae15843508f5f04e609d42a2832f1d323b041b48f5706120d144ef401181ba002c2b184f9266e151cb7e87a10f4600447b18e2d1baa083400c87491d7e05646b782d100f600220acc3db006a48dca328ee5059a3a5a00cce2d041a3d8c309861d051e0164027821f1c0a1704a25401189f2002c00c87490021006600584f90abe158c37380190ac213dc2ed8a1481bb002c2b184f9266e151cb7e87a10f4636847f98d9f1f8a3eec455820d00ce3dbc06e8fe505860b1c3a48fe31fd6016409d926d1f7d03762a387a32dfa13e400593371f8a08346cf87a11fe6368414e83db002200cc02d94651fc500462af93370e1e1e8437387a3264215142a192ad230248c401385610e39002e2a384f92dfa1c3c3d087a301ba013c16782d10a8a4c842d1800b1fe63f8c7f58ff107621ad418183ef0501002e38784f901ba013c99085a30a8a0b3c16887a30f425bf400580112266449c885913107621ad424a401181ba0b3c168804f09f25bf43d18011217a080484b90e9007e0c04371820d10c2417c809807702b202e2008c0dd059e1e8c008803f212d004638784f901ba013c99082d10f461e84b7e822d2206168c85e83b1281a213c8288915104621344088849231e43a420880711dd20dc4008422d859e1e8c84b40dd81ba220a008c011055219c433d875e802310341ec83d5066a004206ec7a30a1643a2008c41108960db406c80dd045a0044316888d032620c411d48838f463e4a430c22b1bee204442c467fa1864bda005c54709f20b2416182c72242454c0058059264215142d1867f042a3e4a33fc67f0072503442688511022202c285803922763fb40a08301247919fe1d886b51f3e3dbc7d8849585060c041f7c84d109e23ec48a875f0cfe1c92005d7052096002c7bc8f6f007a14a4a32884f07de4f3a005c039001650321f7c469109e245441188490d6a0a743b7800b1ada3e7c7bc8f6f092a16ac45983010ebe00440b683910cfe3dfc1f7866f11060ccc430880080172144405884f104646fc89d90471fda22cc0a0800b24d9454e7da850b22a93eae7d5850b0a3a454a7d5cfaf0a063eaab82c21504263de2890cf950a1644823a6c74d22a6143c8a5504b875e0ec4825490b867a1b74154890b20995c0eb818fa90a1e3ebab81c51d0a2e453ab80c03928c95bee27e850b1f511d3626f85032df51c7631a93332302185430d85970e9a1c7421a842f07f21f643ce56ff8072025ab7ec7a3219d49d63719274adf7453c27e9152a287450c8a8911d20f644ac10683db07621032b7cc75f0cf64fca939d27305090a1e0238286adef54748b1550b88de190ca859584adeb18bc2de56f3970e2e3c2fe8b809197232c30243538c7e0d4ab78c6350b793e8e7d182150a2e450a7d1cfa91f4613f41068fab266e3dfab77d12109fa4472b76c62f23010f3e22f8289079d5bae7d092fb04a95ba678e92fb1b915a8e1c796a28b0f161c8f454a1872e5282b73c73b0cae15bab72c44f04755b8e23d825a96132c242b95629914a127a97cc76925f146fe01c91be9d6f08bc75b542588e65092743c4611d0d14a60218528895b116c2565555889e55522cfc1272c510e861d0859e85df1ce4177443b887600a438f84290659587601c908c90ab))) (q (ReplayFast.packedGroup 6 0x1c4e7578e0f1d4e3a8c10486a9288917be0268f7b02160b3436785ef1d5e352c7078ea70a1a35e4104850d001a02646c180370636379452d8eb90dcf4ea46b988ee8bdf1b3c0268f7b02160b342f786ed1ea635ac7158f2f0a1a3f7c104885d231e202c47786b3801a02649d48d9d006e3d8418d8a5b1c0517be0268f7b02160b3421c843307f217bc1ed8d3d1c46387428687e90d6517be30b861b0bce1b3c9ac918f11de0b342f7804d1e463ca491c85211aad17be3679359231e23bc166804d0bde1ace69e8e231c4e143491c45ef8ba633aa085c04d05b61c2c139843908660fe402682db0d7e042c3d987b10cf21a8425e822b0e22185c30d84bd0bde10e421983f90f5e28ac5308a6d0ef23bf475e83db1c5508ae1158d530a163c02115c4fd0a2e355a085c7b30f62185c3d786e70f3a5584350404d8f6610fc30b861104e60b04165810b045601343598713097a1bcc8d486790d8a1c742b0874e902301a492f474f8a2a146c70c8ea31d923c2c7878f0500da1c542b1890b1b751c4e21c843307f210f43d886170f5e186c2f3879d0dda0d843a685091d9a3a9c70e8f2907b61c4a3a6c5091ddd1ace026822b02160b0416786b30abe13e42618509283e3bbc7538e1d1e5e175496293931be11ace160804d021613e416586170c3601ec2f493870d651c7628a851b1e091ace21e843306c2185c30d85e908720fe471f8e451cda381c71c8e6307ba175419d8c828cf7146c72a404d809a042c11585151c95013621e82cb058219ec33c86ef021613e402686cb0bda4cdc11582cf0856146c38e85450a8e0cb4359471d887a10cc1b0843907f63d047688eab1de63cec1ee87138676321a359d233053519ee08585db045517863c785e48bb7142472844c38a12145478042a58a8a3d52115c2cf1cb5042e167810b054a08ac79142a582160b3c33d82c106623aba115c10b059e19ec8c78ef505823abc1658ed50986388c3d887af0bb6371419c806904560a9404e86cf07a620447a945db859e0b04165810b1daa176c25e867b231e3bd475787b3087a10fc30b84330c2209cc2b683611e961b7419d82a70bc20f748d48f528bc33c24308861b0d923d3c2de85a71941130e03688d507b64b7c79182a50bc23d2a085c67b2482463c16582c1086610e4359870511e2479c08583f90e3a1b5c9a484c300da4fcc96f8db71df2444c2b68eee89871ec430b87af0c3638546d287131c56130c70e85e700e21e7496f86ed1c4d130e3d9843f0c2e184413984bd0de646a433c86c50d92386471284c31c511c4e1ee9317054e387419d856d1c4d042e160870511e2479c08586cf0dae1c4c2af410b85820b2c33d86b3231e1ec43d7810b0e3a4d249ac83d30e9a1d3c439c6f31023178c3ce474fa482463c96f935907a61ec43d7874f0f3a1bb493c8f288e9f17242748e508e9b19ec8c792df0e9a36dc77c856d06623bba3a6c67b231e4b7c920809d1ba63d742b692791e5d1c761608e388e270b0425e804d0f661ec4308861b04e619e43508ea30d920a4475c8ed31bca08640ba901a82170b3c16082cb0cf61acc38288f123ce463c3d987b1087e185c30887af04e600040858713097a1bcc2f19337235219e43ce86c907a61c7475192531d711c769a482a706761c746dd92531b9d1c76b0d8e628e270b042d6410b8582042c2d6ce5100e238e2085c2c1021638e472283dd1cd9042e21c843305820fec165867b0d66463c21e810b06be16b438993490676372c377867923b236ea389cdb1067a3ad4377867923b23a8a2d6c2a718fe36c429580b51d5604fc56e410b858219ec8c7810b054e38e2085c2c11c720b04165867b0d660cec21c843307f6186c0858527258215b42d68f0f23ae37f2085c2cf05820ccc21c843307f612f402687b30f6209cc3d486c90d4212f4279919b0162445c08546b3a31e10cc21c8e9d1d8a1b5c7ef8e130e0a23c48f386b307f63b8c1ee809d25ee3b343898ec90a4e338a389c001009a475c90a92531bce168c76f83c504324a52359c70511e2479c92087b3087e185c308827324f23b3425e86f3235219e436286c91d923b642618ede8cf723bc16787051cb519e63d987b104e612ec36586a089871ab42d384c28bc30ce42b68dc48bb712f47578ef50f6610f43d8843f0c2e10cc308843904e61b2c29391a90d423d4c1fd86ef07ba0d847a5833b18fd157e36a86d71d4d137679285451e3d125677b85451de510a67918f090a02357a208c30324750fbe0348339051d0cd62d386b30ebd0ad62e886df0efd0a3e36b82b4845b11b4222838f092e457444d40dd88da19042584033913a0066419892d002306fc8cc400b891e5842002c64f0902098a001c7a3000a000c16490aa8007000c27c87a31f461e8c3d096fd00060014b7d97030016145c7c9400ba2a244ac7d4914b05860b1c2b1911d2272408401c946310965032002c7a30006436c3d184f909fa001499b90e8800b1e8c28b800500160b3c7c940058f461e84b7e8003000a13f428b829d22aa456c8408fb50ac60f6c1689399204a44fc2b0879306720d8c643400b8f465bf400184fd0b4e002cb77907d07620042005c7a30f425bf400180050b4e1acc28b800b008e0ec4a0680111092213c83f8f7f231e24542b182d10ebe3fe483c867b0455002e3d187a12dfa) (q (ReplayFast.packedGroup 6 0x27647e8745284d0136026809d05860d7443986f70cf21bb428a85171abd1bb66a985211e110d761ae86ed013a0b0c72d803b05361c12441c5611eb51fa69c1809a86bb392c1ae809d04e61fa2439c35d1ca11fa63658e510e9f1ecc3d884bd2bc90d760268d4306ba02741618e5a8e0f4ca404c46f38f621ebc37a83f70f391bb60268d428d7f146c6ad431d8ac23c3a14dc8f123ce35d2115c54521f10276115809d1cb508ae38582730d7e042c18e8e45009a1ecc3d886790d420a6c780803b04561bb43d18f308ddb3a9c79785efa4fe10a642e880b1d110a6e14d85010e22299a14dc29b1e2e1e8c78d429b85363a8a18ec09d1c8a01341398d5f0d7e1c2c3d987b10d420c746b587a31ae10c766a5829b886610e43b783dd07f628ea085c7b30f6212f4b43409d9c8a042c026831d0536352c6a986d70d524fbc6ab809d000201a469c86ff11e2479c026922b0ac6356a04ec04d27de355c36b87b10f5e10a4477918f013a4d646b583d310e510a635486d70dfd0a6e14d835d8a1a1c1428680650fd10a6e18e804d0df60b6c722810b04e60a6c75180630dae0d7493f918f11de4b442f78f0a86bb3c043d887af1e2e0d742f186f3266e1a8c3ce84f907a60aaa14dc519276e391421485190d520a6c40588f528861bb214dc03b1c8a10a414d86ed9dae3ae2214c5190d5200ec21486d3263d10a636485190d521ecc3d8843f0c2e184413986ed097a1a848d486cf0e0623c447a91e710164bfc21485a3078a1db2376c5190d5200ec753944311ea202c14d44299d7a380c031820f0e250d763d9843f0c2e184478b8f01097a46a218ece45009a1bec16d84290e0e1d3c1ae850d063a1bb401a93831d111d3e1ae85bb11651bb637686a50d4e36642a98f548ddb391402686fb05b610a4383835d063a143494c431d80ca19e418e80351b060c6c52d8eb90d4e23a4477924126123af43768eb5223e151c755431d842a221c497831d0d4e296c75c435d8a1a01941ae8de527064d3a1aec2150a1a019433c888325e6143401b874f1bea154c98b8df91c061a94376835d1bf9220e10a88830a8e1d3a459c50d00ca137c33c86cf0d961bec02687b1283e1db429e83a505120f142a385450b1a1d3c4438215013224ec404833320a222269b4838a910f3ac410a86a5125d220e28693148e9f00d401b8d768e0f10a402687071a951ace02d933a885319e436786cb0976013437d82db1c8a1ecc21f8617086618443d7843904e610a46a58d5704da46a437783fb1ad635941ee85ef19e228e46b086a50e2a4b4447893030ee213cc6754429809a1bec16d84290d6617bc79246b38852391402686fb05b61b2c25d87b3087e185c3088273235217bc75890f900c614848b244299c8a013437d82db02161acc33c86ef0c2e1b2c13984bb0c221ecc21f91a9010a1a94367874f085238e23a7c6a50cf21b3c75e8f5d00c6148410a92e5051e23d41a2880b1ba63c54006809b1c061d3c6ce46b38d4a391402686fb05b619e4367810b1d4e10a479786ed1e521acc47788f5231e202c7868dbf00fa148410a8f15001a026c6f88d8f0e9f04cc18d80c112511ace33c86cf25a110a647b927e853714847444203806a050c04b410b809a042c166829b1a9e3a7c77a8e1500c61b5c1018efd08521acc775938911ea202c10587128d6701346a782cd1dea10a403187b3087e185c308827309761b2c8d48eef0fd201346a782cd1dea10a436b874f1df61acc18e92e51ded1d3e36b93a88d67185c13984bb0c221ecc21f86cb23523bbc52d8deb0abf00dc45644298a3214347758eef0de619e2101c04d0536353c74f80631c2a042c1668ef525aa21748c7880b11de10a42908f4d1df6296c6f58037040510a608582cd05363bd474f8e1525aa463c47786d7063a4b4477b429b82160b3402687b30f6209cc2af876f0d661d3c7578e2300c649fc104885710ba202c4438f09096600ec04c80930852144c25e8f35121a0e94444829b051a220c350429b8dc209b4a93829b1e9e1a8c36287451e8e4c0c38a85611e9522260298d95026a158c6e24887859a3abc93f885d101608243b7867911063ab41d2890c91070b3475780630636365401a8093026a050c6e28f350ac6159c37c474f8216157c35985ef11063ac435285210e9d220e36986b324fe463c47792d10bde397a3a7c6d30dfe1d3c031891c8e9f23d440588ef104e383c1ef82090baa4b5a2f7c7b30bdd1ace166804d1abe352c69e92d5231e23bc42d88c107ba1b5c37f86750baa1dfa2f7c31d2be5157e08582cd009a157c2f78d5f1a9634f46b586d71fbe1bcc8c7867911de43b46a945ef897a1ecc21f86170c2209cc2f78eaf1c1e3af403082090de646a433c86c91d463ae43a787128bdf018c2f786cf0de63d4c7158fdf041221748c7880b11de148435947138a32508a2f7c063097a1ecc3d882730cf21a8435186c90bde220c36b8063044a1c0c70c8e290e2623c2441c5ef1c463c247a7820900764cfa3a7c8050e27479c76b45ef8a42145c784455f82160b3421c843307f201342f7867904563dec2af87131abe352c9d88d528e27157c3a787128abf1ec43d78e231c56387470c855f0f3a172427492e11bbd1d3e1ed82090e9e23547ef8f228e9f1ec43d7885b10ba20ac40592d70132172401d879d1e2d) (ReplayFast.packedGroup 6 0x16ac6c7832f255d176e53f87e4892b042c2ed8e45092a3b5c71c96691c0d125603d8617086619ec2bc815f0ac2098c28a8a271d3e3be47758e15092a1b5c03692d111e223bc90c918f05060aa46c48333068a4a4c6db4a279c72381c36b820d07b64fcc42d918f20a223bc2068f1b076215149688f549423146c791490d8a363cda2edc10b0bb639447228e39120e381a333c5090bdd042e72d866705a2042a46fcf0d1c8917be79683b11ddd042e72d8e730cce042c16385ef0f4a35a22f7cd4b009a351c6a787b30f6210ac21984390eaa0ec41e485ef0f4635aa2f7c3350ede0f741fd8a0b1de9042e72d86671ce60b1c02685ef021630fc46f8e908217013473b8e7d087a10cc21c851d0a2e142c8468e811d0a158c2b086bd0f46042c6d683691d1a0fec74a834507ba27ea46fc04d1cee018c73e86170c22186ca248e810d7a237c9ca93170f463a5246fc04d1cee39f421984390f46042c1fd8e9507ba289a2f7ce5b0cce39cc163803911be30fc3d185ef121a3bf479a8ebc921b00e475387a30bde013421c842b0792391410a8a11076224322f7cefb1d7217bc7b04a119d720ec4a2f8a111d461af40854ea79c8a00e47998f2d1d4e3cd6a06884b1d113cce01c8065237e201440192192482503497787a31ec130fe72d87a51ce5237e46f850b1ca1237e72d86671ce60b1c3d1870f0f621ba43d98c3f233e17243d28e451c72399c46f8e6c9e630854b494f239de60ec479f4f1b9dd60ec478946679ce610cc21584a70c2e18443d787e50b06199a787c4092c9d3c361d88e669e1301347848e7d1d220ecc6f04f09a4aa0ec41da8dea9e0f2f7c66491cd1a293c168e68c2a9deb1c2c9964781809a3a541d78e0284073c1c3c08202910f01dc05c815f0712221a772c0632dfd34d614185471a693b8e92784989dbf0eac76cd04311393b5e02686ab0d4e3a4235fc5210d7d3aae28d8eaa9bef37dc79b4699809a10f421583270aa61a6276ac04d1c693b4e357804706064f2a768c6c70e9d312609b8c489d8b012c03b821901713b060bc91b30846128275fc46d0892189c11e88331f064c2a75ac40b1ba535762ad8d5d0aad3ac69ef917f26f53abe19a832d06520304909443b866a12141738397235a46ac11a843b2c9200c4a43967a9d3b10d421383c698930c0462440ef866a038c0774d05866a03ac9974cff81be06d25bbccfd16ed0b5e19a86c52ae5002619a82d700112dde67f8d050bea2dda74ccc6d0bfe2d2a74bc36b2639398e1b988ce9c5b0b9c7164e2f888a38ba72ac36b06c938be205849a9c5b122ca394e2b8caa1a4a515c4491455389e23e94069c4711fc1bc91ce9c3b42a487e83452021386607883269c2711ec6e44e0f9fa2422c18490e09c0b08a423d95a49bfb1174a6c4df7809a42341818ed08d3310f434c4693823a1a4a6f4cf3329fd299e235849c8d33013419442a7a8864984153468b88a60c1411e44bf809a10f42158379065112ee22e91d2866b12fc19a86990d1612ec5334dd788ba129a6eac11d259d374eabb917f2ad5373e313844901b9372e312844b01b936fe2418dbe9b8b1f7ca3a4dbf8fbe53ba6d8c48f06cd36968f295549b4312243c696850951367e24381dd280d36763b493069b2b03cc9aa4d8387121e426bcc63901e609326bbc459298d35d624795449ae718e4a844d71872e12246f44d6f8a023e326b6c44b2375357e8d38eda9ab71954b284d438166088a69ed1bd047534e622589aa999f24ac76d45a9a1b616a48204a678b02299cb5d4c1191ba2fc64968eda96c712247cb4add8fca1e9a542c63f29b529fe318858323d119b62b3866c94cf45ac3954335866a299a539c481286918be253842f064d12f623f9256866b12f4284862f09760cd486a44bd897618bc25e90d08c5f13f43174a6d8c6619a2530c2f30e551bfe36a86fe93671b44968495989fa3e1a41ec64108e620f234ec907219912fe25f89b28d27122c8c144bf8d2612ec25e90d1097e0cd428490d48d2712fc27e84bf0c5f12f419a851521bd0cd625e862f0d2643a43d2800321ca439c86087450a2e3e24167908b07620cd2349c4fd0c5f12f425d90db21a21e9400190d721b242fc3a286df0a163e1c164909d00e20f749ac885b11820ad22d3c26f04e2200225fca610b4e29fc31784bf0d25132e1cb8e78897f298434e8a670c5a29b433085a70c7618f431f84bf0b02132a25fc4bd097e29cc4ac8a8494db299c25d88dd106624b46c88f2b018e1c7c9ea4a6194ce160434e84bb21a51a7634e8a66945711bc24d469d8af212ec25e87110a6d1a4e34c86930d161a749b1462f897612fc3178a2b0b7e28ee3aa81812ae928ae25d84bf2de9285606387bbaabe3caa2d3c5a70b5255d2265c4bb097e18d42de96030aae1d5438f80c70f75011602286b717e2132a497c6d323ad0cd635a804724e60cd2049c1350125247602f813d0a3e025a030c061123924a6032803924cd247601c82090131245648a90570baa439a48ac5d30ba24172488c9112066169c81e49118b5616a486b44118d621042485c8e921d6142486e48e98a36140c86f405b80b6507c07f8ecb1d59132602384c89167444c70a47fb88ae1fec79548878cce1f92147c063051d21ce03593528ddb1b547a4467980ca00dc107809886bb1ecc3d783552bbd)))) (q (q (ReplayFast.packedGroup 6 0xcd4b2c490d866a594a47fc335239123de19a8bfa91bf0cd460248d7866a555a459c33525551d8619a8760915f0cd4a154887866a47da441c3351e411e5e19a879690e30cd4438485b866a5022427c33529d11cfe19a873e8fd30cd49f54787866a24ca3c0c3351a991d3619a8f728e3b0cd488b46f5866a4d32379c33525511b4e19a94b28d9f0cd4a3746bf866a41a2350c33517b51a6619a8e8e8cf70cd46cd466f866a34ca333c3352ae5185e19a8dfe85730cd415c45ef866a1e1a2f6c3352aa5174e19a91fc8b170cd48ff44e9866a5342271c3352505137619a86a080630cd401844c78dae018c3558039098e4d6426e8099080e4ee4a2144dd8d564a72263c6d70d564d9224ac063289e3b9221cc6531acd0fde03d852709ee19cc2f6431d827a4972152c1470fd1089611289591f11089628b850b21a1042e18e822504ea042c3a786c7009a10e421583c9054a331c13a874f0d8e237c76a410b866a0c74152822504ea042c37d804d0f661ec430b86110c3612549ca86d5098e13741d284e30dea1a8446b86a31e124ad402c88ef2482444cac084e91c16351c02e806b0cde0fdc0ba82191b5a52cc90344e38c36013430b8611272a131c73e87b10f521b1c9cd876d1bc2168c10990170c09137611284950c36013430b8611272a131c085831d054a1bec215843909ba1dbc2f28cc32dbe1ea226ec335044a125430d804d0c2e18449ca84c702160a9413a87b30f623a5437a86a10d46138a263c04d0b9217442e98e950de6382a24ac3350216089418e82a504ea01343d987b10856185c3d784390c361aac24a86c727361a841e386cf0dea1c0c2f288f12432131c6648cc3050a0acc0218cb10ef2380a263c33502161aac11282a50f621ecc13a831d092a1b1c350939b0dea131cb658eef075e37c2263c7811df9125619a810b044a0c7413a86fb0f661ec424a86c30d421bd43d4449582161aac11282a50df6125477b8f251eaa1b5495a83b111e223bc90c92410f520a1488980011c4a13a42e486f2892b013421c842b0792042c3558225063a0a9424a85ef1e121b5495a805911e223bc47a92192482202c14191131c8a0cd413a83b1237e36647148d69010605d410c803119fe02e224ac04d087210ac1e482a5198d0c761528225021639cc24a8ed51c960c7477786d50d56238495a91d71a9e23c44778deb09864904459431d8d56517c18e84dd11c23cb426484c689bb1aac6ab92b511e213268f38ef0863b0c7472844c791e2506c3cf8f2e863b4f64a2f86ab0f621b5488892b5074a23c447791e72482132488985a3098e38043cf876d058a1b0418e44c79c0e130e0ba8219009622ba24ac4951da9043e09f810e892b0894152810b04ea1d3c351870511e2479c7258047098d0d76368931e863b37e46f38e030da63b4a152c225021639cc026843d085610cc21c82a50eaa0f2424a835d0e3a130c2b185210a2a354c740831d1b760b141d88ec924020cf463e435d9ce6042c1ae8224881b1b4490d92d086bb0a943aa804d087210ac1e486a70a42142428d840d1d0a199c6ab8f1f0a8a3c941ae8f290da24b44478921905020c0c1628ecc86bb0134742835d1d9a1a641818c50881b146c29082a50eaa013421c842b079209d437d874f0d86137420686bf058a162a206c0871d661bdc0268439085610f421987af0ac210346b244dd84ea1d3c36180871d661bdc290804d087210ac37d843d08661ebc33d8d61121a103602782c52402103426e467b8da2146c290804d0cf61afc6a392d111e2486469a467b84ea1d3c36182a50eaa013421c842b07920b14427858b8d3237dc8468a1118a1125637d804d087a10ac21987af08721d3424a851b0a2a01ec37b8eb3058a3bcc7759201081a013c26ec67b2c450a9613a82a50e9a3bec28a874f0d8e3baa152c2750a12146c28a885b0b160a94441874f09ba130a441c6c70d823c2a152cf3f054a3c4a42dc5150a36142413a885b0e9e0c7436388831e7d0c7618e871c90b70cd43d987b109863cb479486c724dd162e284804d0da2162c2618f2d1d0a4e6c6f892d1243646522c5c51b0a42162c13a874f109e3cfc363871c909f0b1438a86d10ac64b4447788ff1c7e41346d4467b85ea02e22c5c2751ad2142428a8d571da2354a112c10b0df6013411282d8892b14846a7440f880a598a112c10b0df6013411282d4881b129c2c587e4844b042c73986170c221ebc24a8ed50d560894443879f081a3af474f8de50da64654109921927a223c424987030fca160c755440d9c8a18443d78617044a221c76a8ddd0dae1aac8ca8213075e475c427921920a223c4206944307ba146c3cf8f411e2e151496890f8844b38e476a8e451c0e1aac3d7820d07b601b47ef9073044a215c42d851b243241448ca840f09261f94725939b0b0637d224ac10b1ce6013430b86110f5e3b5c24a8e7d1cee1b5c33d8f09110e382c47b8fde8cf7013473e8e770cf6382c10683db258d19ee0268e91087210ac1e486fb0c2e18443d7861b110e17046f085ab198214243d493372729125608586fb1ce6185c30887af092a221c78487a9266e19ea443c04b0432221a33dc10b1ce61254026843908560f24663804d087210ac1e4843d0c2e18443d7861b0986146c284804f1e3e3cb4443854504323c942e08df10a8e) (q (ReplayFast.packedGroup 6 0xfe47fd908d03ca16842b24e0584ea09e431c939f0496086421183f89bff031ca7c868d0d3e546c3b6869b04e6424c184872b21ed37e623e845d23850fb61c783ec9bd71014a5b4dc981560a2c1694d8f8ca213b412c4cf19dda095265ac62910f5160e236837128163daa1b2c48b26090c4e2368449127a250c4a28833108a229411e83e1026e1272157c46f08d633c46ea8c86800b29fc676858306ca0abc57e8583196a2dbc058951b19ce1d7453f8ced0b0618940028cdf0626321c23582af15fa583c1b5816102d6040408f85791bd532d60028cdf0626321c2358a7f19da38bc44e892d08160abc57e8583242e3b6c38f8ce70c6e161e2c2855a86cb32d4a7c935516de17fc6734313855e2bf4090837f14fe33b418980b50162338c3018b6e8627160c0b042af8b0629fc676800519be28dc6e4836b06e20dcc6438c5b05ce167c1898463236e0c9c1968cf1196a0a2c38f846f0c7e0d9460e85870dea00c415783630e5a569ca7f81c11286251442288a504ae38bc5b780a31e321584044458794fe33b40028cdf08de485c2c394a3032a2dba1b2c2e7064e0a2c2cf812f09160d9416b95f91b1d372653f8ced0c4a001466f8df9183a19642c1822f0c7237fc6fa871f0ab64e2c2bc810b19c61fcc30f85fd1b9233aa6ffc46f08d633c4b218c869bf3001466f846d14fe33b42c186251b9637d42bc871f234137de39686629b17047c9c84be38916047412f45838b0630745f18d8a8ae71cb42b94be38666160c60e8a7f000a337c51b863901e645ac07c838b1a9238fcb05865b091e4b3c8d986f28b07031c53f8ced000a337c3208be301e62bf41b881071ed6210c437858322d6316a5f1cc8722d62f8c0798afc97c7001466f8c5b088e29fc676864108da0dcc5f18cf1093a226c8be893904ae095454287c502021cb453f8ced000a337c6e585d50af24ef46754be398b6001466f8373088e29fc676864108da127444d917d04ae04043a0865710cb15d42bc8dca903b18cca7344ab97c615cc0e0872d2b4d0e9e1b6924a800b0e9c43283a7000a1f8c6764005800a30742558ebb19ce17c42fe8ceb19c61944276938d2a76333c65a44ab8c7212aca768afc89572dbc6fc8ced103a12aa432c7df19e120760028c1d16de37e467691e11bee15e42bd8ce3103a03f467895d118b61d044328c869bef001460e8df919da19046fb88db22fa3dac25d8c869bf31f8c1d34dc98b2a339a40ec47b0c8215e42bd8ce3103a095c6e4810119d619442768570903b21144a194ff0e5a2072432c64108ee041c7b582e106de210c8be886f11b60d346fb872d0af215ec671881daba212ae2fc8cea874f001460e845d0956120c678847f190e12bc1c4838315fa316c6fc8cb5074e031c8f143a7889a0b84257836b103a433c7028865074d37e67658ce71bf233b49c68dfe9bf318cca4c4005946e00146fc8cec800b11743198f99000a12826fcc48108ba28dc6fc8ce71c071964700d1832b361a626fccdf91bff17fc5b74df988ba09247528ce70be233aa6fbc6250cc119962ce81e90bd118ee32585eb0bd2158430786648b070b8423b834d0e5a0d1c12782f302660ccc66f838b1bee095c31d864119da3f2c2c18d369bef111c14e883f1086219c40f830b029209ecac14005800a1a44763481da2fa4dec0838cf1090620726fac44b297a1272637c44901a231bcb6d4df189da5a6a6f5d5fb18390b5e173835f23820b5c1934de785ce039409380c486270b9c3a0848d0f5e0d9409681271bce12341738463045e0c4ca514de7852a237a3f0c64d0fc2120c3eb4de58e8247ea6f0c4491a7a28aa604c833125a30226eec18110663e826c4c5c12b1616f22c3c40b0b0e32d46788d890fba33b42ff85f90c06339c6758ce30f161c449194d899bba339c3b487a71a4a1e2c6c44ddd8c0217d46718ceb0e221e2c3d54587881632d42c38ddd19da37843aa876919ce18a42fa95cb19d624d432487fd2bc629b45e44de18f4e1eb4692800319c537762ff860319ce338c3b48d248b0f11bc3de840b196a084c106849308961f942c38bc91f4220c4419883b22fa227449b849d23323cac1b587550e3e365c62d837306da2bf464394792c9a30722c3c7bd09261f94319840b196a3b2c67386010b0e338a6ddc3732b0936de8be91609b5b13346714da98ca61f4a6cdc46f1b331114b4f4d8f80621bd474143138f5e0c4c9a04d8b84ca321a6c4cce30bf633aa6b5c833125a3e848d787b69ad31cec39a84dc8407144c1014d678072018c8c893589acb50343a2884912321dfa6b0c3df07b644926abd07707ba41c2191c611064520be32b882e814b02b4052803086471cac19185569aa70c848e14d4fa6e64b026a6c03b0a26018cabd4d4b860a0362348c0c100a20cd2347d1830d0f108c12542b98d1e0e5c34886870571351e1b994392a6534d63c68e529593017c5644829a69249aca3145b18e321bbc26e43958e9616c43b6413da1de404409e8f9082e305c41eb83951052074a699c78d0f5527867d089e11b2130fe3238c3e99ff134407c85569963160c9434c439b223cac063871f1b1530fe23d917d12720f843e281010e5a3882602c6570e6a15d25fdc09926863d321aec6a906b90cd619a918497b70cd4a2c4a27866a5af2508c3352841256619a8c429267) (ReplayFast.packedGroup 6 0x2c4b3b4965816208824a9c46d04ea09e44a9840512aa0f0c4b2864504aa07041fc83ff09121dbc73d8970929f3434b32493f906624b4621490b92d6041c50342438486087a46fc92d1066114446f48e988d211ac4fd48dfa8aa0d2c88d48a184ea007c0138273264a559a40fc46d08de276a201c27504f2121c0f8879308051f0676d867fa34e38ba334c3b12ae916b60c5818d13350f0e0f285c6862f113cb5b42ab8bca179c3b781c1127d0a9e3298a4a837706ec2038405130106ee4bd84091419053e00f802f04f209cc1e483c70ed206da067c1330d361a3413a801f004e09e4139802d07a6033c1558755062e06ec1fc814f0792289c1e6845901fe08647e38fc901721ad427c872b1fae27d41818fcb05a20e2c7ea83330dae0a9a0a7c14f143d06ee0a7831701160aac3aa80cf04e611f42448487090a5b3c5068a21137226644fc89e306e63df49bd414f862e0aac3aa80cf0266007c0178273005a0e940a780b704fa03fc31c83c30b42108c46f81bb099a52222d0c27504f21e4c1fd43c3826609cc06782ab04fa0c5c0a78755003e00b407f8639016e0e9413a8027005e09e42c083c30b4206ec12784cd0b7a07dc2aa861525460ffc69b8edd1a49168600f802d01fe18e411783a5005e29fc1e18241037613342de861b2386121c40f43c3805a007c07f8639045e09d4013802f0d3e09e478488df08460fe40fb86590c3e4b242d0427d9f8e0ec47e6414f862e04cc13a801f004e09e405c8dab04fa07943348133004e09d413c8317003e02e46d5814f02020aac13e81e5078612141fd876f0b5a3c9c54e45ad84f209d42428e9a829f09e413a82ab062e04cc00f8027017236ac13e81e50786121413b83690e8209dc13a848506d21cb41af837d062e0b441b5827907f61dbc013869509ee04cc00f80b91b56022c067814f19ba2a720a7c9c51382276c474846f0f8245e40a743c384e604cc57183c30b5a041c334c9c5139e17dc53f89d28b5b27fc50085f714fe280a13ec27504f20c5c099801f004e02e46d582ab0d2a09a413983f9254611f457183c30b5a041c08189df13fa171c1b984f7140219a41d8827d2136414c86081cb271d19a613986688b5b09cc155813304ea09e495183f908fa119c4da89c1136e2b0c2d683b10cd30e2c84245ada10e390476f8e1e878740041d88ffa862f0aac067813304e609d4169836b05b209e41e9871107860e2c19984851cc20fec99b876f0f261e3418b8a3f0b5a43042858f848b5b09cc2d68f8921160854b8045ad844a142c28185471f150c5e13a82731f8e3f247e68f671fa2085418b43c384ea007c13c8273005a0f4c23e83fb07f21e8c99b949308ba03fc7e38fc91f9a3d9c7e883b1042a19fa155c13304ea09cc155847d090a16b445083d3019e37e4155847d090e12140998ae308461a543468275003e009c34f802d01720f0c1ff821d0b8e1e849cd84f70cd2242c07f81a30ed9242e7e48fcd1fa23f047ea8fcf0a2a241a1e1c8a10266007c01380b904020f4c06782ab090e1214211869504f209cc10c81e5078e13dc1e188df1f9a3ef47e88fc7075e19fa46fc01f005a4dc407f43c382662b8c13a82732136420c7fe83c32059228609982ab08fa1214388838b2acd207e4ba89d28cd309d400f8027005a02e4124821901fe3f047e48fb71f9e01b44a790731f960b447ea45ad87160b4a1e1c3af13310aae6fc80cf026609d400f827704f200b41e983fb07f20aac07f8d7d1af611047e682731f8e007c3d0935f1faa10047de83c304324ae2200c3af232a084c90742ab84ea09e41fc83fb019e04cc346801f04ee009c34f802d07a608bc3c9878d0f421e7cab3935f06d60aac46f84410eda18dc6ff82470b5a351420045ad84ea09cc27c84cd0cd216b484d9083205a4f6484e4669a18a423c86a93d920711006045827504f20fe40e083fb0ede04cc00f8027017210046d58a3f121615e42a3814f0b7e206c40f861522fa22843348a6913823d645294a69ab0a29764ed9161153128fe5348a3f2a1629722d6c6d70b4613e426685ad217e42249e090329bff168c13a801f004e090410c85bb1f923f5405c8fcf0dae13e42d6d21520e50aae13a801f004e09cc308842b1c6a38e472d84a10d561b5c10c80b909f20aac8ec85ad0a4e392a6fcc0cf0266007c13b802704f209cc0168fd91cca432c733909301fe35145138df9217237fc2208241207a0ebc4f18373141937fe13a90a7090e1214571894f201d37e6016801f004e04cc0678fd901fe289c7338d4521960e2c13990931cce399413b8279090a1104120903d075e287a4ccc9b9020e27e24a7c94f067227f24bcc9e312f206244cc4d45845e37e2067c9f5019e1a6c34682730e5659d22b2c69b0d1a18e49cf8565049610ac956872b0ab914d60839000819f27d413a827907a6033c29a83fb07f2351413980c70266007c0138dff01724cdc7078e0b06123e044c8809114c5382e13a82732122428c7c792f710ba202c8df4e079c0a424418090b49c0b0c2418290849bff03440639501135d159600f802f0c72249a29ac0c7026609d400f802704e611f4243848515c60e2c169956720b214d405c40cf819e03444d740cf9bfe031ca8d822f04ea09e410080cf005e1a7c13983d328ca38d431c8e0504963e0421181350286))) (q (ReplayFast.packedGroup 6 0x43fc1fc84230bb6120423f84a300521f4457188df2019176e1fc8275214a176c24487cb21fa28dc1ee90c887f326dc1fc87cd0bb526de34d869509064a223e8c27704e603d419343f98d361a5413a89b706ae1d0c24487d107f126de1399097084609dc4db82f3064e5b142a9854d21b643c42878794936f09cc84b90bd0d361a34395802921f60c0c4cec04513cd0fe61fc8a368b8b00fc2e2923a93370e3ca7b4995880a0e3c7504975889211b43208dcf093a04e48ed496788fe0de44db495388925bda485c9af2a8227d246fc90b13ad219623796d48f9f13b46a7460788de11ac50445a1944a11c44fe4535894614d424487e48a6b0dac251869b0d2a49dc1c285350b4212443e78a4f004e00b4098886513ad1686251848d0fc914d65248a3312ce008450e840506ee259c4e98027005a04c429a8a028297273c083814a8807112424e889b113a45f4419823d0c0e189c4e98a031ed6259a1fdc27504ee09e471b90ab1c7250fa121c9af143e007c01782430402102c0c481b52061090e1fd8a1f135e112413a82730486168440f83c3132a26d444e84028b4312242d041bb88da06ea121c27504f2090c3c68a1684870fec4d78627143e29fc224881f2dae5acc46f899513b6090c24d849d28aa0dac41f88dd04ae19844ba813f12a5090e4ed96d7103e189c224827311362274451917d106624b444c8a5d04ae458c1a58661038204040c085790485237e50f89af07f6207c53f849304e6100c44e87e511bd100eb598a850ede112413a849b28aa0ffc41f81c122c2275a1fdca1f135e266c2438403131a0fec3b7899d132a11bcb598a84933b366c2fc8a8c87f709d413c83fa931b1e3451047c9935e26343e48a1e930f57649fd47c9805e007c0de91cd0f92261a4cdc27504f236aa4c3c627130e0c5c2368469139228b42fc840314dd1f268e6827504f2266ca2a8405107e28b41e18dab14de27242fb91610f92295a4cdd1cd089209d413c899b2ad6598c4e48dab1459266e2248273136a22724c6ca7f135e28748e68a7493031d544f147a18c5a112424e87a12c1d25ee224883f22fa343444d836b0939186622f861892f324fc44e48a1a6421552336c66d259d1e863aa889d1bba0f3230cc27904e60f2451d83c68b5b1014294c44b27561eda1fcd5db220906ee3208cf0829f1c7c953404580521a3413a801f004e09e4139802d008a08044ba95672cee1c444be814f074a56fc99081bb144e5b3c1e6821907f207dc4e287a32dfa000c887913f28be44e20fbc01f005a03fc4ce89552b6a27920ddc27504e61e943d09127221e44dc8a0913907ba1adc0239404829f00a402289752ace25f40fb814f037507de3d190bc837700a402289752ace25f4b3b8275037608641ff89c5133625520ddc029008a25d44be82730a51053e3d290bc808b22844c6801f005e09cc0a781b50376425c85e904112f216b418083030b463f7487d855321b6011486741bb931a053cab381f7037514a684290b9217640bc35a87450b560ed430c8528837700a40dd802f003e06d401382730f4a42b413e835f03ea40c495d908721960ed44bd41f7805200bc00f81b50d361a5413a827307a6559c3d287a313020ffc510827d0e8607dc81790b70b9242b484290b92176010c36c8d64829f263413a814f2ace108c4f590ad217a1e8c9178a37081226424f5c14f084600a413a827729ae09f24c6c98d08c23564450498d94fe09cc4f5898d13e6287420590ad210e0c0c34d95672b1e431a4f5ca1f13d62642534ce0514d127ee234846b137a0d7c4fd49eb88161a6c346872b13d6559a534cfc706063f2a4f5c2730e22431c85690870606180c4f54a4b8f8210648e84a3f871e4742510c27504f2285e24483fa941b19044454a0b8c4a572a500d609093525ce118897293ff1124af495e293f30f84b1c94fe937b11b423489bc93c70604b76435f84ea09dc245835e93bf18fc3e249a78c4a583a4b9c7af091e470a2d6c5ad12e6261a2d6c5ad134e285a4beca4f133225aa0ddc1bb14162894205897c84fb281c4fa836d149d00a613c82730052108c13e83c9241a559a4e2c9c513be355c83a49df87ce358489149c5a26a358483b427d805211f451b89c504fa00a423f8467140e29fc11489f5143e0e3c228869b0d2a1a3434f82e1112e24dc9b186252db9273e3208f6a938b00a424089d684fb00a424089d713ea287c01484830eba2a7413e8a7a93730b84926427d805211f451b8229005211fc503838f08ce10cc2189043127a39743398a88805300a421584a6805327d425396770052116422e84af003e00bc13995670f4a287c4d7827d016206d44dc899084fb26bc00f8273005a03fc4b589c501a209f24dcc189137127164e28309060a44324e2cfe106063fa24dcd02f060640aa1afc11d06bd00a601491c32cee117422c869b04ea007c13b8273005a559c25789b90f4a563c07f8151216a431c84890a321ee0d7c80583b1067227e24dcc69b2b1e09cc7eb90c7095e424470387a513c60ec487b49b784ee09e422d96c5175611024b9c97b032225ca4d3c189134d07de13a8027005e09e40fb962703f519a61d78668936b20cc4969455168d253e202894e933709d413980cf217a42b484c90850f4a1e8c85c8db5217526661b989f4930309d413c936692eb) (q (ReplayFast.packedGroup 6 0x54a147c03f21760b447c8804304220a06285931482ab1b8c01f90bb05a23e440aa8507288d055601f90bb02a243cc1688f910a3a0544879803f21760b447c890cd042a00e40318099100a200c90c940d22020a0481f939b0a4a0552140c15121e600fc85d90cd05a23e4401c8063042a02644049051100a48641d78f11050a0bcc338893b066622220aac33121cd054e01f90bb05a23e4401c8063042a02644029219281a44044019241231e39ac73685c924ea439c292939b0ada15ac81f90fd075e1b7414293f30d62417487c85dd12dd05460aa8fdb05023e4428d8075007e42ec0a980550dae1aac38088f111de48648c7833121ce149c05c90cd232a4fcc0a8428182aa3f6c2a990f90dae1aac73480630072147c912828f11e223bc47a9219231e202c3ed828526b2026418382fd071e11c4431888504160fb20aac101007e39a40aa8f9100c6147c0a18e930929055636b86ab007e42ec03a815702aa439c2828281016e433448393c120ba40fc0ba88548503013c05c90cd0dae241c9e0815082ab013c01f90bb02ae01d436b86ab0a4e02e4866851b278259a40a8d03f0432417201fc15121b20a047c8803f1492439a0a8c1510d6e43ba0a8c155202200fc87386bf02aa40441408f91007e439c36e850f1aaa3f6c0248151269643cc296833a90eb15b487346bf8ada43f235bc155202200fc2b190e682ab011c01f90e700d21adc7ed8155027e1afc87741558672011c4d190ef0a2243cc5198a5710ea055252bc2f30606206487c4a33807e439c1408f910a5a01ec37481011611268e35b8fdb00d200fc87386bf8ac243f496f8857243210442a690f88d6f1adc34ec301026e02f42e242818502436428b828121b21adc01c8063007e439c35f8fdb0d3a40442b190ef028e353234ec13b0d3922a6a1684111fb60aa62a990f8850300e403182811152404419c8ac9100a200c90c918f08220aa487c86710aa64fe47ed48a9807e439c2b1856d21de28cc87e42818a3a0a04877469d807e439c35b869d082243e42a68d4d21dd1a76031884910a2463c40592df159243f4289856121dd0a0601f90e70ac640442a38fdb0502140e2b090fc85031b749f8403f850200fc27e90d8807f0a0401f850321dd00fe371807106d609ec2a2854721f23f6c5348283007e21844249011231e4b7c2b390fc85031a741408f908d3b00e445490ef0d3a3f6c0a092fc915300e40a392fc8d3b151c86c833111523bc2140c281134643ca2dac5b51c110a0634e8fdb066221244548ef121b214cc2a990f90d62104418190cd00860a0481f83b12736440234ed3d3282a132688087a522090cee19d84c900ee02e410c8a5721991326873869d20b90cee14e807b0172433452e905d07fe0f6c57b833b21fa15842b690ef027e404219dc36b053a1cb419d84c918fe43bc2b18362899347148738a331f2201ec36e8133028a3f6c0248a4921b24d2c879852d0172433452e905d27e6132442b4a5d8432295e9ec903e94930dac13d829d1cd639b445582d49467051c772926b2af928b681f84c311e128862cb9222943b1c3cb334a17845e194c2ca930f16d9000e3d380030f591a1e130825f0c1a1a1a504c3852975280e237863f2d4d27ce09f958493df1e4c9b049eb8eaa24acae549e58892226c44e917d10664584103823a93c71cb42ed43eb888a0faa4edc63919fd274e2228eb493931f7c6d049b7880e5a8a3cbc4850f2d199632a8664933b116cb2b48738a0a21ca143c6b7050d25ee32396e2887b10bc21e4967800a2f224a7c7dd1a691d3e13a874e91db1c9c9eb48df889a32ea14fc26d053d213eacd94a8883f106420f47d188325a021f5c40507d50d2e227834a8f9b121442747cb88c22f6a3cbc37f20c11e5624487968d7f00fca2d46b98d7223b2335c47319c910f621e86be8c3316143399063046a08cc27a80ef0062136491f45db8b0a4ef22ecc4310ce515f62ca8df08acb4c7444d44bf88da398a1fcc89b1c5d0cfe24187df06cd052e1b7814a84fb09f419f845b06d609dc139832701fa0fe225ec27704f21ebc241844087f30dac1d5c27704e6116c19380c72d8a1c7c3dd89ae867f0fe413e8a4f067e281c1b8896a867f0dac1398277067e1f444d7845f07550fe61fc8a4f066609f413a827704e60dac711896708b612f425f810b064e13e42a9856d04ea09cc2b285d91cee1e5475145659d0a1e5478043f987f209f227bc48d08810fe68b589af04e60dac30c83ab943e0eac53f8a93048628da1d5c449129d0cfe2318e1884fb0dac014899c84070f8419e94fe82b709d48558273212e112c34a868d003e009c13e842307f20cec1a290bd104a404c44e815702a6056c7c98fdd21e2018c749820313de43d486d90e90a4a4c846ac863509ee30244d7427d9b8609d4855846b09260ccc13989d7067e09f419c916b14fe26bc549897b2c310cfe4eb866b0cae1f6413b8e731ce209e42208275215609cc84b8e6f08d6112c19990bd104a226c44e917d125a15f4809833f111a1594ae583ab0bb6287a335c27521560ccc34d86950e862a7487f833b068a59e441245658c4218b431286290cd626bc53a846301e637cc2b2457d849e09d48558027005a04042b3856d0262095c87890e90266055c320857d0a0e3e4a2edc27308c21e844d743f987f2) (ReplayFast.packedGroup 6 0x35482e891504161c1a06ac0d5215209d401b809b21e6142c01c808b00b205d404190cd006246fc0a980bb100a201c880880f117e4e6c29790ef02aa04f42bf415584ea0b1c34890bb1fb63db4a0840d5806e026c879850b00721af402c8e6b1cda22b4371905d02aa43bc2a3852f0a8a3f6c99090f9255a1ac4141830901aa21246b389290402463c1e98133026a3ba4808833304ba0d6a0aac039013643cc371827f02aa40420a9c6b5007246fc1d894368137026c854821121ce060c27c808b02a643bc152807f01064334808813d20ba21cc92c922882a7150c2a38183099a026c854808b006e016415280250106088449381b68137060c27c8037219a054c26390bb212a09cc18082091fb60c6c52d91010d4e59a482e86910a8e13e4045813d042a026a180c6d7030613e401b88031016463c47a8fdf27524174880817514b645ac3594209806a13e47444153a19a1bec045836b06023f6c16d8035030613e410890e700ca514c84a82a500fe020c808905d0412054a180c30306020846043821086070dac37d808b05b50a9615290bb0422439c36a818309f20c047ed803502824972180c08b03061bec2a3853c854b084487390cd042a22dc15f9094842309d40c184f9006e148c877821121fa1b4415290bb057e425401c931911ea202c48e9011219a0854030800d20ba1a447ed42a58306148c87784f9054a08548664211a19a060c29190ef04ea13e401b8e6b042a0a9485d82bf06aa42548f686ab00720f4ca329101042243e406a87051fb623c447a921910160a1403083a520ba05d4a1942118d8e199c2a785690e95060e37d8095806e4e6c3d44043858a42a201bd0cd0306439c04a90f300863e442908037217640fc1089095098e4f0420090a90da20f4c87e835523d9084604a90f300863e442908037217640fc15f90a927063c520c1d03f00863e4404a90f30a42019486693570cf1010e0219095030600dc85d809521e640fc16290a9278643320c1c09521e640fc284851b21ce43bc2a2856121f243f4866840d2329010e01b82cb217500de04a8183006e439c0218211212908ae93c90a8842343cc284870511de0b0419890a8806f060c01b9011012a39ac736856b26f21ea20c1cf91012a43cc81f822b21f21a9418090fd0da2060c873850d00ca1c0447a880b269d060e04a90f3060243f4368822b21f21a9401b9011207e08442b1870121de23d44058182860308ac87c809521e600dc808903f219a21d428686d5148619e2115c09521e608ac40588f50a8a50f4877422b812a43cc81f822b0307147c0a387f8808700dc8088095207e010c0c1827b06d60b72108c51f0ac643ba0c1d0f311524864478818304220c748734211a1f243cc2b68210830700fc85486ab1cd639b4361854521de382487386f707ed00de01b9095007e42a404a90f3207e010c0c18333067a43f418090f9060e0c0c7c84307882a0f4c183431d8d561bfa183d0cd012a43cc200903e860702548798037212a40fc021841110a2202c2908ac8860300dc84a809521e61aac2a9869d1fb5060e6248fdb0aa6060c87c90e708220c0c426921910ee23c41ba813f21de1584108c9b321f9060e36a86ab0aa643e49dd8410806f0254879903f030600f401b8fdb1f220b0485483392692216442e918f120622ec477821121ce21cc2a390ee8307060c7c882c103063e4404a90f321520ce49a4885710b221748c7880f120622ec477821121ce21cc87785450a8e43e47ed8137017a352a108c09521e61b2c7358e6d07ee1bbc9bb90fc83070254879903f0422054e0a984f90306439c29182a521dd060e0a984f928c6200c920805f26a5054ea318803248220a4854813b1cd639b4a0f815321ce060c43990f90457151487741538ce63aca04ad03f1cd639b40a99011045642ec04a90e711563e4401b8301215200fc84a8281010a417491b90cc860339b473588ab1f2200dc04387490502015484a8fdb0602433410a8f111096518a04ac22b2176054c808903f012a43bc2a38fdb007a0c1c85485471fb602f409b854521f2352c409885105860a0c84a43078a8e3f6c371854521f20c144304095845642ec04a82c9215200fc1679094855323ec4894095a07e08ac85d8153202201ac09f809502a608ac2bc81691f2242ec24a903e812b13e42998f91006e4bf410890a9012a201440192192482139c33882c3219a4fd484a427f8a0e0c72115c22b05a23e42115c153202240fc045805f006e084416690cd044642541d7809321de04f428e809504fe201487392190a4a0a1455686b10552058a049d01100be151c7ed8093100a4864141822a84ff017c04a8803248249e416390a882a740fc0a9807d00ea020403f905d1f22439c2af90a882a739b47358153212a0a0413f90e6851f0b3485d42818a4a467c339941e84ff054c84a82cf1f220b0c854903f042200dc1404153a07e054c85482c721760a3c87785470ac63f6c873830100860b247c8814100ca433410a827e851f40fc0a990a9051e0b1c85d833b060e125604581470a3a08441118aac867740fc14782c7217614cc7c881470422457c559428f858e42ec147830785923e42147c1330af2010c045851d042205ac04d8553100a43e490c841082a700fc85d82d11f220a3c8738525233e158c87790cd0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3446bd8d7d2386128c7ee405f935e089c0138a4f12d61a6c3468275003e09cc016845908b6287c39580ff019e27d44858a3701a220c41c78fd71f8e3f347e482fd07b22232017c22f08ba12f2013c96b06d600bc249865d00c228dc0328a9d00de372c3f989d71512123c13283670716017c013406f92d618941b5802f093a37d438f85790af6298c9a38a7b113a24b476d8a1f0bfe00cc4c8938d135d0196312849d113624e472e88650c7e2a242bc857b0f8a298c031c72d2ba101864b5862506d600bc24e889b127237d4b0786ad092619744a3827504d2033c179898d153a1f9431f8a8521561f143a293f726261c548b7402f8926197434d86950d1a119c234846b08de11b451b8a07153a275c06787af04625a24367805f0485009e4c689af0c5a29fc225836b04ee09cc01389bd1bea1274201871f113a031c197845f136a287a013c9af08961ebc4b5836b0d2a1a34013802f0d3e09e4139823112e6123c967865b25da4bac50883210202287c3e4863527b6488c2ad855d03f615e42d98223136a022c0a6405f88c608bc3f287af12e614d48e140478c4a37d2021d17d12723d6401fd4bf1cf500ee2ca865109e6178201cc3f507e2110201bc16d00ce1f9a006c067017a1fba000c03721e6003486c8515006e00e400680010a7e00047c8800d21b200dc87986a90076200c405924111ea1bb4021403b80023e4401c803721e6003486c803b0ac613b4277901100be45a4389903f0402082c931905c8077003486c80011f2200dc02390f2800300dc879803b21521b5c01f90bb0072003486c86a90e020fbc47888ef2022479c19890e70a5643bc9158001123e1afa01dc03721e6003486c870511e2479c1608ef1212900e601b90f30e0a003486c80391f2200ec01b829b21e5011e47090e680871c0c873803721e61b442814039806e43cc02190e70daa00e4854800d21b20b0484a90cd008e377c9e08a2c808f4174037803721e600347a890d88087003486c803921520b0484a90cd27b240fc01b90f3007e42ecae08eb30086130c9da4043801a43641609095219a517c880803721e6011c35492dd0bd2166c02188f12432104414290f9074a5732021c0370e0a43ca01fc043007300e484a82cb217600fc873806125c64042030c03721e6003486c86a90072425416590bb007e439c9f690fd00c2159c8774061806e43cc00690d90d5216d201fc039212a0b2c85d8061007e4042030c00d21b200dc87986a90a2201a4877891f0a0500fe01c9095059642ec01b90f30dae003486c86a90ada43f448f8001263d00e601b90f3012623c400692f121b100de01f8f91006e00e4854403fa19a00dc854800d21b200ec0308429006e42a400690d9007600fc458880d1d1100fe0329095006e42a400690d900760264808803f20ba48dc147403f806e42a4031800d21b200ec04c808b007e439c04a8561027a025c401881521de40440329095010a026c262903e813709cc01b90a900ae05d401882cd017642ec19c810e813300fc8738065212a00dc854856d21fa55f4147403f80ca425413980372152018c00690d90076235477492f720ba0ccc1e9809b117a203401f8099012e40fc100813300ae05d406a86f306b503560329095202204ec147409b806e08aa032c06100ca2014049d1e70125025685490fd1c3a500a049c00d1de24362032c0372152003486c806100763a22030c00d0a2e436201bc00d21b20b247c88517001a43641648f91007643341619095006e201490c940d099100de01b903f001a43641648f910076433416390bb0586425413a8ac900c2404482e86911aaa3f6a01bc00d21b20b247c8803b219a0b1c85d82c3212a083c4fb88511016518c808803f21ce158c87780370a26360201fc5010cf100de8778f91028e0b1c85d400d801a3e4401b90f3007e0b24854403f806e43cc0068f9100730b4416790bb007e425201bc065212a00347c881830a6243bc27c803921ce1b5401b809311de4904889887320ba40440a890a904ea0b1434890bb1b8e3f6a049c065212a1aac0c184f900724ad48734065830600347c8803700ca44042dd8a5b078a45ac05b81b880cb060c27c803921ce1b5403286e720b901960068f9100ca0b048544065801a3e440c1803702ea086403291010d4e01dc27c803910aa439a032c5bb10a500e60068f911cd639b44558527012900367358e6d013643cc01c909500ca417400690e7010a0a02006c037013643cc01c9095219a39ac02c806520ba0b0c854806304da05d410a8273030239a473684b50a16024c808807d0d220cd47ed80bb006a00343f68f3128d2201440185c90b96203c8c792f707a60f641ea81ff02e60974956941f0a5e43bc0a180d701b2114c1708420812700e484a809b21e60b0c854850b219a085414788d90276515c42e4065813643cc01c9095219a01948738949058642a2032c037013643cc01c90950116070411090cd042a1af402c8e6b1cda1494140874927364c8401290a92202168c0ac83a51d5a45ac0da4039806e026c87986bd00b239ac736806521ce149499085b90b66024c82e820b267200e2049c6e90ce6581a01cc03901aa024c87740d5806e016404d90f31cda019487387492152018c292939b220200e428e8099100a4864a0690cc80cb142c03284df0072) (q (ReplayFast.packedGroup 6 0xfba209c63f0c4a12e425b8ea508250aae31f8625097212dc4c986030bfe0aac52c85110827272c114847b1122236c20945118bfe553451784750c06296431f8625096612e425a84b70826236c44885111c9a391c10a85271a7d104e31f8625097212dc3308579082621ec2d9c93d00c7018c3e24413896a104a288c4b9096e3904448441d9122104e2768e4c855718fc31284b9096e0aac114847b10f624f42d942ab8c7e189425c84b70556104c20e8475112224ac3db87550a22537c4e34511aa9a0e5451442ab8b72144476585950c7e26ec4e3865109da0cec3c989bf080e0e3c15545b98c7e16e444d89390b6716cc3e145b99d9616e41ca8a131c5e29021cac6551d96165431b822f0b8a460425085bf0eca10ac1ca45c58caa16540ce81af0b76487406c803109e20f122ddc6550b2a18dc11791830866187a2dcc9bb1c5e270a13cc12504f116d60e0897a8b671dbc19d45b1854a098a2d0c48f0f3652422c5c1011b1d15ae0ef81a30439144632a85108ad316740f4819b2741132633982b9046a08cc724811b0991157e09082b88aa7075c0f0827c8a9f045c34343218496108c08b825f03b60c841044117822e0444018453589020552299c2ad007d14c629784870c6e097c0f3827d0642147a297c1172a8514b624393b28a47148c911452b8cb61442291c59902a1147e06a93008a271f940bd451188ba120414145098cb2047c9a8450794fe2a52282cfa10c5a3f0a274c7af09d1140e967856d2d0514069c68ecb131113a650b951a89cf24b44198fa11302466226fc64925b913769ed8595046a08cc26e81e309ea529a26ec0d7006213642df44c989b200c2263c4030987175473d44bd8f260cea255c48f02a91256027807b017110ee0ca820e88531124205935d1e3910861cb9502882b0e5c79e4411a68e1c7c50a8ff6881b0fec3dc4403845212e425b860b108e0952200c0b506490fee38f934687eb1e2c96043f18baa542a1f7c46d0d0619f449e883f113a39ec12a931b2ad50f76059816287b708a425c84b70c8e12ac65a8101107e0f821ecc4ed09550f1632a94a687570e5cb15810f280d099e0a6826686eb11bc17084471dc50d8624282ad06c210d466e4367a2fa24e4101435f9e3a45141f6433b8c6e08bc2ca92c102164f6a19ac4b7097221ea198c4852a250c8e040919e864309f480a80c4863b0ddc6de43078c9e084413143038e160a248b886b91b260bac3b18098860311f41be8e612a2e0ab421a876f0f7e0d8217ec63f0c8230ca166c41b05fe0be4a8e823c84f3196431c8151059a10cc215826304f21282166c22f1d82187a165c37109610b0e2238864831b0b0c0c68b2503222df20c6c189031a2f5a161cbb916ba062c660401f803e380a15cc01f0c310a9600f8690814b007c052429b803e16c2147c01f1ad10a1600f82b88507007c7004281803e10ea13fc01f1d5d09f600f8d0481df007c0774279803e0cd213bc01f0f9509d600f893284e7007c4864269803e23fa12ec01f11ad090e00f88b28457007c3b04211803e22ba107c01f110d082600f888283ef007c3ca41b7803e21c20c1c01f10b505ce00f87cc82bf007c39f415d803e1fa20adc01f0f0d056600f878082af007c3a64155803e1c720a9c01f0de9054600f86f2829b007c3694147803e1a8209ec01f0d3104ee00f866e821f007c2f740d9803e17b206bc01f0ba5035600f858a819f007c274409b803e185a04cc01f09b900c600f8030812709141238423008b183413140298f164fea013c4792315007e00f802722d600a40228a4e8053009c8b58028803f009c00f83ab0051007e00f89ae805b421481783b52171007e527801f0892009c139802d093a22746868027008900b6013827d05e6011200fc093004e026400f846913f607dc4cc8954803f009c01480cf003e00b44f3899f144a11cc23a89c114a6375404d897d01fe56d2067c8e90b4102660138029019e263404c409b804e00a434d868d003e09cc0168dd5129a25f407f872b1c0e3f2a04cc027013211bc40f860706be25c204cc02712ae294c23d847913820d7c4fe40938132024c5274099804e119c8e3409388ce009c179827d1c7e009c4d782f30d2a1a3434f827904e609f468690851c7a2274508849f0cd2287a037c4611ab1009e049802700de0dfc527815b140d025607986390cb2047c3474093804e0e140378a4f00de009c346869b0e56025c4d784570b0a024c1b5809514fe031c3f291df131a26f424e95c51139025e2c280f323410256346801f0ab6156431a93210e224d7a049c093004e05740ab81330d361a3413980951c66369c6bd82d1017a39643558a610b890256049806f004e05740ab815f0d361a543468097012a0c8c2ab96ab0e5649dc6a940978ae2195c32587e4812b1a5434683f70a4e042a049c02702ba055c0af86950d1a156c2ac86110c260fdc905406f8712009a032c6590ae901860e184092a9d017e3208582807f24e48be8647007e0952017c45f2031009e013844b08aa293c1c189f4804f009c53f8a92804f25ac34d868d04ea009c527805f045e11748b5802f0e56033c4fa8a9d146e18fc1fd80612386128c24090cf2bb6275c1ed92c280c311d476a8d311cbe0bf472283dd07aa4a3202fc027149e017c1c189af12d6007c01680ff13ea) (ReplayFast.packedGroup 6 0xcd61fc800f08ae141c3138227097212dc343860b111e0cd441d893511ba1a366c887b90cc2181e063871f0c0d1a1e1fc8507001e18f44c98603067e19fc52f4681818e06043aa871f079d19fe2c084108cd3141c320800f0c4e089c25c84b70cd2115c33cc60b111e20ec49a9199037e29f2338c6bd051d19be0e082a68cd3003c22b800f044e12dc25c85070c4e19044478935295e003c28386270c8212dc25c82270c1620ec11e80c7066a237433086078af248d21fcc01107f2141a155c0110556141a008c669001e089c25b84b90a0e189c31f888f126a181c41d8a7d08ae0042334c5070c7e003c31384b9096e554446e86610af2089c44789350c0e20ec337823d018e19a2337c457001d19a63dc865f8e3e48d2325c76929bd186608093bc8c2f141c31e863f151d184e3b48d768c0f003c2838627044e12e425b863f0c1517be4178a1d02b117b63c78785013117862ff85068ba7031c38f85868b97196408f85bb8b0a15d22dcc59528f914160078227097212dc28245b18892073c3228cf08b5f166ca46452b83be0a9a293c4d709b20a3c29181572c824fea26ec63509b9149627685812b79060e0ca81828a0318e42c6822f0ca2363c4ed861f022a046c2ce8030878b195411785811b1e187c4ed859d02a1090624086550b6229ca040c2410b760a9409e80810789003e53f800f152913a633f92a6898f16049a344bd930e31e2259c7690f31003e00789b0880716546c79635054a3fda1cac4f501f3039c07c803083a318e42c08d8f13b6574403e8031051e0304706400f83a2003c1ca43f987f217fc2fc8a83067e29c21fcc99713120cfc2f8898a872b0e544c985ff14f90e56312839508ba100c30185f907f212cc4ee8a8f0452190419a883f111612f451e44b3867e1f7c4e88e6f2926190419a8a31107e222a201c45d132e0cfc3ef898b1cde2cf4a49863d066a25dc4bf883f26890fe62958402872b0fe44c986030bf2100c545865b072a1e2c2ca842b8a061792201ca6b072a2a3a1fccecb0c4a12e425b840313ba265c52a8a2304521904236889107f1100e76583ef0c4a12e425b842b045219044488335113620fc2018983131645849a285d512fe1e34000442b92ee17e44e844038bf2291c50d840b2d510fbe3c5833a876b1904312844b08da198424e813f04ad09263fb89170ebd003e0e88625096612e4124800f15064e342fe8a23076a29aa007c24914fa189425984b90bfa17c40078a5f271a286c1dac75d1db624c446385af0302457a007c249076a17c42fe86250d0619f425a8d750f1600043bd89232656003c320865f138e13b42c090dc801f112c10084b3097212d425b800f138e4e344dd8edb125622447268e470a4e0fba007c015001e12e425b822908da2244201889b03a60f7c24d43b5876a10ac6ba84c70c820cfc4e144c79aea189425c84b7067e29144e1916b271a08a44f48a0f112211543ae892b0f6d10ae1da8a55150618e4a1891e30bfa4e9c0738a6b032a0f6e052950f00610ed61ed8dbf05572a3c2f88a8284933aec52881a50c4a0924320846d0806070410e42498492108c155954509d22772155c24908460aac31e89d1075f50c40aa42ab834a189415582490846546ca1880e7099a0ebc4e88a8f0cb6082413143af8bee2992155c4b3097212dc72385c3112227aa0e8c1d1151617dc2f885f908560aac2f085d313250aae54585f90be217dc21585cb0a0245ac31284b308de0aac72383b5099a0ebc4c243b58966391c25a8e4d08de003c003896314b227c41b985250a4e542c4d38e5717f634fa1d7d16b0966391c7568e31034a13346ec895d13da284c1d783b506e635b2155c2ab12d910ae312863f1516131c2fb85f9096616e421589c712ee03cc75d84cd1296270c72382aa898f12e425b8229290a131a2f0d1e3273e29140d289828ba7039c07c86390412174c52c83db274e065405282208ba73aec12481a51482108c7ce96348b9703cc1908989130a17162c68ff6864335cc0798639064116e6215951b12ed0c86a188195064115ae469865904f2460a288c71f008d131e23d84c6885727442f889ca87b7291c2f88a448557112c237863f0c4a12e433e86770d0212dc448887b113624ac49e958527be1ee43e283730e664f9498941d1855608bc0e88249085619ca0e8c2ab03a217f41ed8ea503be5514aa684670ad61444276862514262904514875d0b59144631f84b9096a12dc2f5876f0f8624f47268cb4883b030410d89a9009200c21edc5fd271a18fc31283db097212dc50989c71db608a4a6143db8c7e189420e88db1256198476d8579137613b41ed441d897212d425b841c8827068c5cf94f904fa078c04f821a87df12cc25c822913763b6c3ae8931118e16bc0c0822283a30aac31f8625097212dc0e883ef148a3a944e5822908f6224443d88db127a20fc33087c507c215ec39681010bb6258a1f7c2010b9218fc3128015001e12e425b846f0896104c4e5822908060fbc448887b1246226c49e932b09361f0c1ef81d2882711bc31f954d0ad628bc50c84050936228c44c86612b4615ec4b141d1855608042e4860511922314413891911ea296410085c90c7e18942598015001e19f433b84b50826291422583ef139607440ef905520ae149437e905a87df12e425b822910f6))) (q (ReplayFast.packedGroup 6 0xe0c6fe46cfa0ce16640a9430788c20c1a361c62d1e3904fe09f8d288d3b24b4953869d248d1ae6231801e8d3b182446f413f827e2e2a30bd3df2b0a32a20a5c469190504fe361844b162a1a7409f814b0af215ec68b865913b6185c63886b9194e04bc70b96432c7e15d41088d2d0e5a001431f84092c591ae61b9846b008e1c7c9a382c28c2f1afc161c5ff1a3d052e361814b027e185c58a862506e60b0c6969643162a0dcc179838b0c0647c468b46178d861a7409f86b9025e122c22586250d9e31c469682e70c2e20b2367d48b18e11ae62258b150c4a1ae4365cca71a5a0dc443246b9891e329c63886cb08d6118c66887c10d711b2e2ff8ecb1a3d1b0e0a58d0687db11c41f646bf81fa4e5a358c79f27f51a7634e8b8a8d53237447194552c511a7609f8265194e2c540a58beb1a0e1a7422b862508d60dc49ef8429134e011cb7b889d0eaa1c7c0c088332d8e031c1e78cd08d3b2c543128c7122ce329a2f0c46b062d027631288d108ae18fc23796c12b0a5bdc02385ff1136084c35689392c5a4c4c04e8a84829734a40a58265027d052e09f85e102951a062bc857b18e2347c68b83fb28c117863488b8b2c2a329c6758beb08ae002c5f5822708e21aa46688831071e2234170869c8297052c09f456b8af210420a5cb8b09022c54340856b08b6052c69686bf0bc1052e0a585790af633445f58d17239a1ac20a5c6250d862fb46698da502951b0e31f866111ba20cc354ccd12aaa2faa2b5cb15090231c4354845d0ad51afe66888dd125a3b6c35cc01f1a3d1a6e23c8b548d031a042bc857b0d36345c8b58beb0bfe1ac62088d1e8d3712046968c710c7e056c34d468189021a040add5d502b51a065f586b102962374419892d1b223e848cc86811e55052e312814b0cc11ac663886a98d36052e31f8d2c827f34a40a586a9027e30d432086b108da112c5c593af19d61ade20494188d6b195c2ba433588d2306209fc14b162a1aa419996d7186a1ac422587e51a5a2e2c5438e711ce63c3c35a8ceb18e246b409f8cd106d60cd235ac0070c4a11b41b98dbb1bea583c44d86ad0e4224e454294ff0e8a1b64473413f85ce0bcc3128b1508da1ad42bc85ff0d6e040409f8fff1bea561438f889b22fa24e490889f908460b0419446b788da18941f08f27107e45f4422892d1136250c50592a71c5e53fc3a286ad05534c4c154875e8d6b112c78782e708da189433088db11ba238c908892d114a121450592a71c5e1d5438f8d9719651ace46d88e322fa22944f983e08d63052c68346ab800e115423d86250cc2198c46d88dd127224b473d96dd0f721d1436c86ad0e42239a354cb15186a341c225805f194d1a9e225805e8d4b3afc4ba869f826e0514afd414b9a52052ca788b8b029630d425d869f0d4334b41a78bea8d3f190458a8c710d372faca9f94610af215ec38f85ff1a2e4d1c68f414b962a1a6c61a869f194e34ac58a89cf108621bc23b810718e20dbc170834d23c61cb4063814b0af2195c69b469f994e273c5f5883f1066550434ecd2b18e11a6e34e8c351a5a1a6c5c585e111b645f49bd8ca68d3b30d46968b8b194e18949bd8beb107e115c419892d0bfe180c11e8f2b1a3e345c063871f28811786312863f0cc217fc2bc857b1a3e178468b469b8c7e189461a8c7108aa2e2c653937b107e45f449688db0bfe180c3dc86611a3e345c38f8579268d1a6623d822926f6041c1708f270ede2e5a34ad56f02a91a463ef8b3c829b122c1b2826303aa0532183c6331f3212840288487060e0304982468da03e53e406082088d0f1f7c2574045a03e4694a7c81a30c1e03941048045085a05fc1074683907e2104400888524a119e632b86788cfb35fc445467b9066364406383ce8cf31f5c3c181588cef1f8c6e8466985123432333c0e70411185e432872d1ca9178607e8ff68b5f1f740fe452b86da20921f2c47b045245f449c83e51119141e22c8505872e39e400844b99286040442283e0896f0e5c66e44b58c5a20c4495868b1e550cd6003864708f6111424e889b12721f143e186d9134e011c3ac875b26690a561bc93e0842f118c14495e705ce0a548db81a3079a0f1c216839907361b0410b86670cf50aae2178aa48493108c5524011907e24f473d8f590ede0704713400f8fc6524a003c011153e001c53e85e1132609246ba8007001e141c3138227097212dc22b86790556141a003c4b5066a092428282a703e2001c5288d391471141625a85070bf22a2a25ac4b50a0e0aac00784570a0e189c11384b9096e224441888db12561a3225ac2490a56264a19ac3351326141c2fc8a8b0cfa1a0c283800f0bf2004433b84b50b46227441986271e3a24b48cc875f121e24643bd878b000112d653e83350bc2264a1fcc29725990cd644d8249091e003c2838627044e12e425b88910c7a551454542ab8c7a2a2a124c66913b100562d78098800f0aac19f80070cd2274415584830cb6460c25a87df27ba4012003c00f05560cd410085070c4e089c3418015000e12e433b84b70c7a17c4282888f126a46643aa87df0f5a1e9cb7e83b30492064a155c011066a19a44ee8ea500222a3c30b800f0a0e189c11384b9096e14144478181055617dc49a8a6b2792466219ac0110a0e003c1fc8335132e17e43018a8f14d61654a6f8a3b2c69) (q (ReplayFast.packedGroup 6 0x24f44969585254e282c1b5871f0eaa365a3fac60f27cd1fbe394872701311e563ca80308fdb17fc58847eb88de38ba1dec04d07791fa621691088fcf1f943d647db82a2167499c969a8e131c2438680988f9b13cc3c785ea8f97180c2ff8d1484cf122c13347c98ce64e5c08547c18b2a08ac2f687bf89ae5bc23cac4e301891e1e2cd87528f0707949f4478186ee0a2405195248eff3b6c3b9c92b126a24dc8be8899114a0ed237dc1e52a2d0b2e22282ca881f111420740f783c61bea072c0e501ed1d86328969b2a6a179225cc4b900c51d3669385fd1a391d2e320882d0cc257ec46d88dd11c6041449688a5127239ec8be916114164a9cb5487450d5a306c009474986e256223a3c44b10c91cfe1b88c0a8e3b165431a8dae8e0f13d42f5470580f617aa37dc1d900611ad60ec819504391ac6276853a8d43101c51f418383be060cae1469f8c821ffc4e746958ede1efc1b146818bfe319a33dc2c31715185e2bd8d168b5f219c222846b05c257d482140f781ee00c2293c5750aee160470843139056005a10bc17d2c3d00de95c9030804f009c1b58b15006e085c993869518e1085e01b802706d64c9c10b8037162a09941998d0708962a1c61a916b17d618b42d78d2d2d5e0c4c6758e7b29fe468c3b98777254e572c38a86ad0df9085e58a867b004d00de6948037162a009c10b86170d020dac23f8dd717d653c461a85271a591a0658a8027042e099430bcca706de31c210bcd2922d600dc0138b15042e116c1b58beb186a149ca4b8d2c8a4f1904312847b1f0636440a281372d91085e22d836b113d04b622594552ad500de0138681006e2c546838d290c4a2fac61a869f1d7d00de11b8681004e0dac01b8b150a4e19ec34a8c711a0e112c6948c350c4a11b4320812d1a5a085cb578cd112ce1014294849b242e185c44d412d9bce08dc2468de5275e1d040fe9341025a259c3cf91cf0ede1e8c14e96b507d6289c668469586e6341a340cb15004e099433dcca70a4f0dc468343f9889e08f219ac76707f105663b2815902970a3c358405f8e3e52aa013ca7f00be124c013405f9a52009c225805f066600dc58a86250a4e052cb6b87070962011c4d3849d0af215ec38f889b22fa185c61b833504ae4e3409c8ebf17d9185e49c86ad150a1f143a286d90e2a1ccc48089050df6230413789cd07ca1dfa0a5c527004e052c02f452784ca017a19acd19268e334c3ae8d208297052c9d783348297112c24e889b22fa30d46e586410af2095c08087410d69017e6948027162a112c02f8027162a00dc293838b217a1f9432d900302960eac350414b88d6052a293c027162a149c33d8617113a24b48b5868117d519ee2938027006e1a54118867b17d51a5624781550d1b118cb2f4527804e00dc2938659008a400c5f5828919121e82293c027006e4bb4967868d091e149c5d8846b134e1d5434a46cb80c24c4a02fcca700be30d2350c62517d631bc63846818c4a112c66886cb239a15e42bd8d1f081a345a33dc67b08d6329a33dc44b134e5bdc3aa818119a2473468f85a5875e170a293cb15194e112c9ef846b113a269c02396f70eaa1c7c0c0867a875f1ebc32d92230b3228842478526841312041d7417f8156088a081c0e50c1e083c104817e804f009c6838d29162a1a8413284bb0c4a1c145438c3518e22fac11486412ad24b6ca3086810d5a20c42d287210eae45f449c889129e234b41f08e7b29fe040c36c868590f21a12382c62529e25b5c33088dd10662fac96d8c708de71bcc34246a188fe116c1bc899d113e375c3ef86a118690b9637982e48ccf20cc8bb43ab8cb250c431c82792722199c347431988be08c41cb81dd090e5524aca82750755009e6838d29162a0c6438e8c35045234b4323847b0c4a1cfc6388455194e2a1c08389cf05c23c9c41f8843004e2004496886f0e621cbc3a387b9068e1c8c1f187048e7f0c6438e8b1505e630d4696916b17d6327c323847b194e2a1c6758107139e3c9c41f88450eee1dcc496894323323cac3e286ad0e574c4c38a80608e3b2c5424187df1b7e05ec5f591eb186a19046538c710e273dac381d2fb2a810c66694803709022c5432c81552b3650c45f58319090219648c181010c4a227c8b9845b18e2249466891cd0d010c6600d8383015631c413495691a3e1d548e695b319a10a4e3ef89510cf20a4c0aa431186220c6422046d78f461c3c14793fa82f305e49164037971604fc36a8b15006e1c4c38185af0dae2c541b98707119e226c6968c3f18691b5e2258c730e3a1cac36b889a8e5711bcac28e2f06e6313425b8bfc8dfb1ccc48186fc8e3b315c7878bfc8d9b0a3436647138daa1c0c09f80370b5e112c6968c351e1e5abc675470788de11b461b47058efe230437b433588da0cd2381c265006d018647d86fc806f329c36a8b15027e1c0c01b813f0daa018458a4037962a1b5409f80370e0725e49ef4037827e32c45f54007800e00da006c00700191c0600389e0853f001c14f4017800e005a37fc0070fcd004e00380128dfb001c4494685800e1a1237dc00726051bde00388948deb001c47246f3800e1fd2376c0070fd51b9e00391ee8dbb0ba41084061889630d46538477020e3ac41b88d2d129e01844b346d58daa341a36bcbfd187e31ca36ac677027d1b4e3d8815e8da3) (ReplayFast.packedGroup 6 0x165432e821b07ea1f9210dc65d0ca20104168916b0216086c26e810b0b2a194432e87e507a219cc31a84370862362494290e30eca0a3a168c2a70fc9086e2ca87e504331e2c215414983b2078c07b84e31689050655f91cd15e90106020916b024f2bcc58891cd157902ee55b8b07239a2bb2045c08b017613fc6b740bba1be14647c4408ba1a243542868f86810703ec27987ef030e049a020c0bb010619448b587cd00824a842f387ef0b3a022c07d821b295501b630787ef01f6049ca5595790281010605d87cd0432020c100865122d61724276810b087201b40458f390d8e1e143f790fb0082152c2a890f121b615ec35788cb026b331c8e68bdc80833f7402090130ac6257c2ac941f06ee0caa020c139026e04d487890bd1f2615842a182d121fe436c87a80410a2a0d72045c1bd043901b68b58083043202ec21c84ed021613d43e686511b6256a424a86650d8e1e4c3c2928f0a16152c2a89547018e1fbc3b781010ada23b404c870f0d9a1b2416c808b05aa0dac0a4881b127214dc2bd907f225e451c8a7915700da41ca29bcf070c7e322c3e1450b8f9a13d424a86650f0a1fbc276850b0ab2158caa3450ba3264c8427ec70f0f5912560a884d488731f3407d80db0f0a1fbc0c3821b1fba404c86d8559026e04d42b090bd1f2643fc168804b21ea41948204127824e40220c3c7ef01f6158c2b68559028323b426d8098824f108c217828b065d036e07d86510fea17a41a2859b09b61fbc04c855b0ac223b205dd16b010608640ec8141037a410407b80e91fba00f40f184d5024e02ec0f2843921d20bcc2e484951ac642ac13680710dc613ac45a880f0dda036c0c281871995125632892a10f4e59ac3d54141a2d6020c10c84390282160426880ad0a7105068b5808303be086407d8fdd087243a47398e7103ca19440a0876f0f16177c30f874921b613f4783863f0ec2305c3e18b95181e5acc6104141a2d6020c0ef821901f63f7421c90e903c607640f281c10a6e1db408084950c4a142c0a081431e0e5a7431f8c17172a5b4c610476da02604d424ac0ab1f2510e60ef81e303b213b43b680f7037a135409390410ac615b487884390af6125464c8c2f1d6233e23b6c0fb1fba02ac7c981350286404c2b190f08e93150c027941321e114de07d8fdd0ca254643e9968d0a6e2fa480942198106197410c84c48bbb13b427a85dd232613542b185548d8f08cc62c45dd81f6086c2ae44c58cea17ac3e686510cea17a42cd87ef0c3a1fd479c84ed09ea042c26284d502a6158c3ed92930ab5131633a87cd0ca203ec10d83458fea17a42ae859b0fdd086e02780590435086632e808303be194410c84ed1b1e160495084c501ee03a43f283f5058b183c2f142198cba45ac04181df03c6076410c85dd192e13140a99293037a088c3f2865125421e2c2f2860f0bc6159c8718423068a0b14a5582cf05821b1a162c327065e0b1416886c78df21fba2f1c56f1c1a0a3a262c4c52d19177632885770ae214dc3f242198cba45ac04181e303b2079432885dd0bc613cc00086c7043202ac07b84d509c603a42b181530ada1f94871842d08460d142ac87ef0ea61e94404857b1a7632646718cc70e92344a363c5e30bba077c0f181d903ca53042798651098a03ec904968d1fa61584476828b05b21e9438780990fca591c3a946758f161f92262d5190fc912566648bdf0322345215acb3f031b17fc6184083a2d61974262818d09da020c0dc86510b921e4c950849500020f4c27c831f21d21b7c92188b51172479c4608675056913160c684ed0ca219748b58083254213e40dc87e5208243a42928d8f0e5a44648559279116a479c26290db099e1db488185ab199634046938a0317c919d633a87451dfe440caf890da892b1f94820418d810645ac0dc865d0fca06348204083a2d6020c24a84ed09f21e6c00086512b921cd41e987bd03721724950877d0e120a3c48d89211182479c45d88f30d8e40e492290348d8f1a8c27c80010f521b1ca0d8eff21a9125604193e30f361944ae4873b092a17a42f587f50b36167427a85610ada0a3c3f784d509b6155224ac6512b921cec244879b2a9a5a5c0f981eb0a6e12542b6929325421794147860f1c19125626a857101f63f4c82c8495058a1564b5c87ee8a6f15842b3882d09ab1e540748030831b20a40c64083810613b4328878b2a3249ec96092a102fa363c1ad93fb02a2159c39a828f09aa1c2429b408381064f8a1a2d41f298a0cba041d16b105e211c3c580012a32020c2f5882923da06e40c69037204e40b42b1856107ce3fd481d834518fd020e965951906b6070441786250f1600043d787bd037219442e48b71105246740c690371fea21242f2903502fa01ac36f92ef03ea22e445e808300ee230442f902d1eee1dec3be88d90e8a20f440548499bb6021490f80b90a963ddc09a8fbc908f1e2c967812527f6140c976882d01b120be2bd8cc71a264e1467c8a4b170120b607d873b0f16194495085e5051e1fbc26d94aa9053197430196f2903f0bac19644f78f5e0b9c27b467189da5744adb86710a790f1631c83c490271904af5480d88ce34ecafd80471841202e4d38c209013434c81b892f21d5201e1b88b56900b07cc0f58030900717f458847ff89da4c8a3fccab50bfe2c4a3fbc945114a)))) (q (q (ReplayFast.packedGroup 6 0x1d44aca809881b702e403b8704813b4dd43d4406da3da1e8c37583a30bd5010629085151f4900e60a781e3008201b406d80392bba027413991b921e10276292809d02bd020e22b821880db00e4581865d22d6010401c80db077e020c0368e711ce643c42c082c916e1020e2bc857b17a632446808d0f19f211e422b863f0432018a036c0db028a00e45b886250082577401c865d173e077c28680830f9a13f4b4d806d11da055c39684670cc65b4206dc31f2a32036a10cc0191279036e06d81e380722c0a06dc65d00821f9401c82c504e61974020814f01b61f946ba8b9f0c4a00e426281c103c60f1c080969d184d053e0208219029d09ce2bd8cf881b7197402087e5066a45ac06d409d85ce117c17986a3052e1ca41948537065e03a418d40398a1600e41fa80412bba39cc738809d0c4a1944339827307ea39cc7388673050e00e402095dd05ce027422f8329065a0a5c074815f0a850c6e84b84f91ce639c41d285c906ae0d5447b90ab09e243a493a941711690a1e285803907ea0104aee8e731ce2027431286510ce60a1c139c7290fde057c27985250aee15bc9f1810104e615e42a295fb0b522b2a143c3f51ce639c433980390082577404e8287052e0c6c0af859f0a850a1e020803905ce14dc1fa8e731ce219cc04e845f05e6425c19780e9050e150e2a1852527c5150e1738537173e00c40a99522850f19447398e71074a17241ac835706aa23dc855805d09ea43a42b886e309d6151c45a828721b514de22f91b08a17099401c44918d8e054a1fac31f2a3200e2143d219050d0efe32895dd0f1636a43eb87e9051d00e6020865d00720fd43f28e711ce6138c164c7e5077e1244b5883c303ca0b2411043bf8512577422f83bf0f1e13f43f782eb2b2a0cbc07480fb01ee52c44ac43bf8f4e1eac3b3870b0fde284418183bf2d15138e0ef954704ea08721fac03900820274312865d0fca39c473986730ff24f8c31f846f0b021fdc03143c789aa05fe0d3817e8073010401c871d173e1e2caee865d078e1fd42f587cd098a1fbc2ee87a6878f00e40f18041058a35d438e8b9f0f16194caee862508be0a241e381a71d8a052407b84e309aa1c7c39487ef298a03a4080828f09e60c9c871856f044a0dac2bc880c807301043c586530f5e117c29b859504321da4153812f266606cc0cf8038858b1e2c32995dd0a16363c2c0927b07ea13b403e9293058914de8b580410a16036e3c586532bba0f1c06d8543072e14da06dc78b0ca617ac3e685e901b65b322a1d2cb209d14de88481b689fb19d42f6876709f9020e27a80830929143695f859b03be17ac3fa87e50f4e1eac3b386e90fde0264476856109da01b445042d18ed61efa097c5950bca021496e409d825e02740a7c0410ed2165422f865d0e3a537c99981b3029e042c0cf86750fca194c15385e5010a00e62718031240e08d401c8b628433195411887690b2a537c99996f102164ab2097c09d0cba04bc3f2814f80821da4a6f82d0825f19542ca878b0bca13b410c409d829e0b9c32e809d025e189c352844900821434a8c87e5186239c40a38537093a0dac60e8d39236e2cfc07480fb0a322e7c1ed453788de11a460f45198bfa30ba286c6270d4a30c42248032829f027409786270d4a11240a784e51815053e097862700822274419892d2d8e458c06381810512053c95b43c788be0a24add83c7051e591a04ec265013905162c090f0813b04bc224804108420cd4644809d11ba238c452849d06d619a204ec04108420cd4644812f0892189c04e849d06d60dc46508caf0c7e0a2433085fd1a1a15e42d98c98813b0cd444e8833025e458c0c086272d8e031c02084211912577404e81df0f9a1fbc14492b6813b189cb63865d0fca0bcc04e95e3100e0a243d0409d8c4e14340a28b87013a349a286c66121e218fc2c08b890c06345219ac50b008104be097804122d6189428695dd11b645f419a85190a4a057c14b87670e1a529228cc10b11b645f42e4865d066a54643f28e71235a2fcc46d917d1732259c359927d0e95143647188a522d609949ef8bb48a1757743c592cf27f604942b3873b051e1fbc3b392ed158e036219acb99139e2ed2097c6250a1a45ac09783350af2142c6c78b9917e60404320846d291e018a285d51917321a9c5da4335a2d60104aee86610c7e190419a8b9b0bfe160458d80b70ce104be286804122d614dc2bc850b0842363c0978bf3176a322431f851900c514de020916b0a1a1974330863f066a17fc285842117962cbc2928d8f0b02077c3f29119228d142e967878b0cca4fec276850a866b57745f385250b0213b4b738735051e1fbc38483348a3345b49ef450da2d613fa285c82d02a113fe5ee85fd17c913961b88a668873189c352442ba6de0f463c787c086ef06446f0435d8f4e1d54ae5414182822c4a16cc8dd1066236c8be8f071eb230ac59b8e751729086e61585ff166d01ae06b85c0808301042ca85a322d6172410d82d109f213b49608df10f260b64874806b11722334302820125960d7495c904080d7139493c924300d642ac36d9013223243fa1aec8b9119a181410990ce85b3165496087931be213b427c803b0b4617246ad81e903de09948749209215649e445c88cd0c0a433c1098215208259847c942d1821639c4339421b8082) (q (ReplayFast.packedGroup 6 0x8bc2308285072e57749f481f324ca02640f581732c5658bc01883c905da0e7a2a4c4470d6d151ea9f857910660b222a2c447088a2b3a2a1c18f030a003229bc48524e1149e0898119006114861bf82ad016a545228ac4490a2a0e8cab58831041a36da28ad16308920e8c109956a8a1b16243e7428d82420a32285c1c12dd513f611388392a65137634d883e89ab250c03142d585aa20c2262c4ed07e90c9e2c4963a8517180c64d416987125362043c087019e533c193828b0061029e22b80a6814302840b44441871245ca197c32f0c0617fc64940798cba5bcc301807888772e4c2ff8d2687eb1944a9d43c78bfe32821e0c36f18ed0ef630a8526875f11cc2d843a7834210ea1d1c62713c909fe2058a4a817702ec13f427386e209ca05dc133017500e634b8038873f0f041de438384620eba1adc45f29a50d563d88a20868b0024013431d85ce0c7219ac48525b10a162428284865b115c604422d880a08b2195c44914010ca62368cf08067115c019428188be0a0218ac46b08de11b460642fd88d611b460542d988d611bc57442af88d20aba16ac93900c50b2649e883f29fe0f84396861885370624b75428d8b1256ba130c36d1691036606c826283d3111c1d341ad819e46da08bc58903d21e3c3e740df8caa15a40d680eb01be045c06c8260835b19542b481ad0a9e036408b8224835b11840d68244850f18943a3427f992209ce1b78c60844b460c21780c4824f57743b38098817735241b98c4480ff15b401487e480734a7c14d400980720d440044075925a52bc333402b8f664f6a004c27300720e0c22d94d90056089401c838322d6002405b827f2a2900ae01c8c9f005645ac112807f00ea042c01c838308b6129c217843109024a4c33991b7024d01fe112916b021600e41c1802b08b6129c217843109020c54339828700fe47b4036909f2502531404580ba850f00e41c1828c844b363c112427fa3da0e0c22d806d094e14f429d842f0a8e256a112c0390706116ca6c827f23da042c01c838308b6129c8b5843108ce120ca9c828705120892143c02b0c4a19442b895390ce615e43968663028109fe0858039070600ac22d8651094e45ac2178431090619cc13f8289050d09fe16a83270652153413f8574851b0b4c16d82890f4600ac9f18f3929810a1e40180ba844b0894aef41e989da418c27686512b5e07a49b982c884ff1c643728742844b0bac34440b98ca6572203dce9d236d013e2ca804f00f602e2027c04f009616fa03dc07700f6529a10cc65109b907a6276920a83c7194413181e902a106d659681458bfe2f92015c02b04e504d6041806281d34ba477840db9e561ee4053c451178100ae01c8351005502267958b98805700ac8b5803907061c4404480b705b6363c03f821909da00ec9919208811300e41c1802b22d6116c06d94d9001300e407480af014e116c1c1808907061c441aa82d500120a34144804d0202116c32884ed24f637c43e694a70bda183c2ce96cd028a189417587db04fe119c76e92bb2ba22cfc2bc881281d3116c1c180890e220b6c03f94d906a9036e6c7802a813b18740f14019803220fa044c4a729b212041ad40798bfe344a015c03906a200e41c1810b22d6116c044802b00ea01e475280ab12be49a484f92930ca2137414391b7064e1c9ca6281bd059e17b404e8563000204d440440798706116c44f8a968057022403c80ab0146135401587a31e7100ae03c80890156028c26a81d9005600e4752838322d60cfc22d80db29b208741aa80d705aa507c5cf810b0ca23ce4363876f0a9606d42bd80e91e0d06d687590d3214242cc408900681d330bcb108c9881b7022403c80ab014613542ce823300720e0c0859059278e15249484079811200e41c1845b00f21e943d1870b059e03a407d80da81d30cac19387ef086a1e1a03cc08900720e0c8b5833f08b603a407d80b9004a01ec03c8077094e29cc2f582d508ce1e3c3c28289051a02640da88ed25761cb432885710af2189419a40e9870603a482c93c70e4e1ca42a286510f9a17b41a240e98706116c03b80b9051618ba044c0390706042c8b5808901d23a944af968d0ca2137410c87a50f4601f41ab94c0826b15ec09a8d1284333a94b46895f07064a04a6040e98706116c10c87a50f461c3c385822501321fbc17588ed2d5a0cb42b680e900fa03642f542258b361d4c21684a684330e0c22d82db00fe129ca6c848106b60d52044c03907060cfc22d8089044a1e8c10c80fb01d203dc2f58f3909ea135210cc70b0e1e1e8c3d2821911da3ce404c95230b361d4c1cf84d500da3722112c3832d6a0e8c07480f70441022601c8383021645ac19f845b078e1e943d18fff0af219441d180fb0a9615342a386c71b2e536453984d5036a01b448884f5025e022417e82250c4a070416c8660878f00e41c1810b08b60f1c2ec84a6878f00e41c182db250245ac19f845b0c4a129c7ff84672d7e15e441486511e0e37dc2bb43a387063dc21abc289297246da1aad1ed251e17aa19ac66316821a7c5ac432f96a217f45a7431ba98a155a164d55b0e8501f6949807d0e0d0b16384853c850f0cb4362832684e709cc257803884e70e0c01c42198d2e1d0c3f7881e83e70adc0f985c683c7186c3a88440829f5744085409d8f521b2404e41458b36) (ReplayFast.packedGroup 6 0x3369ef889d1066189423583710c7a112c2f8960f008e1ab4451889b044e254c73c96c7071a0334064888d05c61c9447c88fd0a82208c447859303250aa6356950b0f8a1dc415445618ac22bcc2b0844b08d609ac24985d9093a1894b07889b0eaa24e43738d75004e17c436d8b108dcf124c32e8b190fca363454245a59626397457c456184d61584628862522ce0eac5e0456184d615849c6837108d608c422584e5113a20cc3738ba70c4a583c4a98755030235d401385f10b4a31aa373d5411aea009c2f88be50db70e0c6ce456186e2124c32e960c87c7149419742a18ed23f9a135c2a10896189432e826b16ca2acc5ab8421100e4f7c235813f0fe622742bc857b125a2e042f8840d170d09ae150826b0ac231f2135c65d04d60f8c579426b88d619741b893df134e011c44d889d114624e44358867113217e4135813f068a10846f1865518a2336408086a30e5a4aca2b0c65d07c710842fc813e85431584225862505422acc5ab8b6f100e4f7c238889d125a0f8c3f985f10af215ec5c38529881a2e021f1cab3100e2d5c23893df113624e41f18b930f5e1894249865d027e0d14aee80291b620e2c5a4828f22ce2cb462f83c50dae4a5c97a43e38c4a2acc225865d0c7e39743e28865027e1cb42bd852517010a8631282a115fa259c643916718b617e41a242a18c4a124c118865d08d217e409f83450716176436d87bd0f5e25443c582a115ce31146378bb50ce60f1419742a19a7211a420492170c4a14a435685f9113a112c7619123226a169c15083e30e8a200417186e68db7124c2fc83450bb20e2c204865d2c651a76640864b18fd1a0e31f84690896189490b96630a5258b4356889b0e2a24e454287450eee1bf22f3c635065909ae356844b0c4a18fc3e28a850cc217fc398872f0e8a180c3af890f12261bd447d88bf04de09b413593130afe541c1b6813906151586249865d0bce1f9463e8af316ca15842fc8371068a0e2c77345e78f5e1586118865d16ca17e409f8673067317fc66543378452070c341825106720cdca79454b85b60b4c38795ee8a370e3c238904325a510a6316842887730e3c226889d0a3621f41dc451d8c5a07cc3fd96952db1146e44d889d111a24b43da41ad871206b224fd3ff06aa1fba0d6c1ad1a15122631a92352536155a1a5c4890f1a0c860eb96a0835b0c8466a41638b0a533c0d6816286430e141a5849f06fe102c28d8321171d146e63a8cab0a3614aa24fc34b06fe0dac04a849f0a37227449688331136111463a8cab17de11ac17082272332179c7d0434b86d60e141bf834b088a1e2424e889d18ea32ac17080970e3e1a721a5c4450f12127444e892d1db6219c419844518ea32ac6918bef05c218d41a583b68a1f18e436d44f78202107a08bd0050f464fea020c117008213da08bc50f0a3614747d340ed81da4ff2086c11f022d01a6034854b02190aae23685611c5d00fe8be82ab007e0f84158810101de031401846ed908a25ea101c93d107e080a1cec39d033252d2372c53f1d5a0b72366c1210ca21b32371c69b12790c262bc816282d7123c08f825f061207b40f380ee814316140b580a101dd1b7614785748db71ae46bc42fb88d2111c24b82fb11391b362ed861f0b36057a17dc22705f51b1608f86590b0a1b12364c11f0b0a19642c386c58aea00e42b845d3890e047c32c825f0b0a15d40f681e70ae203bc01c858685f706241c782fa877713642ab43b7ab56174c18542178cb208c408f825f0b0a187c10b9372861316141c18556847320cc2d7823885f721f44198239076e0eec18482fb11bd16ee32b81210b751ae632880f3045e16142808d5c8b771d042dd46b385c214ac6f795aa8acb159424d452786fe32921adc4630d1a03c41228689032a149a0d6c11b0061065e0d6819706b51abe237918c8d4b079411042ab886a0aaa175c2eb2b711a56a8d81a50aa7154c10e4303870a02c4181431d86f60ab48ba869506391a8e2448a3486070c0c9404697813e00c234ac1190226372401841ad86f60b9c0d6468981620dfc0b04675832e069c01843dd8b120f72333c1c1225106b63c081ac80f70e14144807a85d30ba4a67427184de09c4446463b88a2115c590462f8e5a37a2130c26116f1036632a80d88143046c05041b78f1a06da30cd1cb2d51181622b8d6a86af0a248db835714763a722f6c46f106220cc1b3930a8bcf0eb444645dd906236422dfc46b080a0e3c76c81e88ae704042b9456186ce226a1bac36d080a0e3c1ba4531ab62536a297d3451715145e20283ae89ef453428b8fac810f021c3638eb289bf05b4380428388c60a0a212c7dd0f1618ec6c24211845e118c27b41f78fba547a09ec1c109bd044631292a6805f0e5c11885bf005e0bac884876303ed03ae2978531022204f428f80d5084a03ac13e821129690e7e22f8231090e0e5ca63947f07925654884839f021e15822ecc0bb1aa1171e9d78c5a8b7f08c40178289297116ce3b4949e8b6311ac71743ed838e0fb2254c7df095116a6223844518a5167e21a8427079515a63f886f68ac31b7488a4551890e1ae22a7c45f09951536148810e87e70dfc156869507e5152e3768816859b370468742858e5a5aaa140c46f03e6112c8d183e5059a3caa0f9c89b096a233a0a3c147087e0a020f5c793090a))) (q (ReplayFast.packedGroup 6 0x84c10696ea826b002c09a8b572c26302c0fd85f90bfe04fc13b8c9d033e2ec213bc5ff0c0607ec13c85ff0c06116413b4279976e328c33f8c9a827f17fc30185f903f6116432e813f195e09de13b869d0022132c5da42778c06070c50695a7107e1cb41f187690c6a0cb4a6f8bac84b3237446d845908fa0e5c2658aa5176d08261c3807483f71974a7685f90bfe04fc0d88ca082ff00f4006413596ae002c09a8c0b192214545da4135826a05fc6ca83c683c71c7c04b417f8cba45ac0a5c5d92c1904d600587af026a365419785010e8d04d631c84611d963adc1258277065e1d1c3c5865309e201f412c404588722c7a005c045001604d463e817f192104d6022800b026a3704648413580162d5c118865d0bf217fc09f83f719410196159922e8017002c6e0813480170194022800b2d4a32f2032c00b15e6019409a8ea50016009c31e82090a6a2f040a585790af6331c26880ab23b9052ea9f8c50826b002c0228cbc80cb002c022806516ca19742fc813f067e32f2074c72d005101960058045197a00bc074800b00ca2d92074c58119b22f0420881350af901963018cc6805f196422e88d304f25812005c065091e370c0058065029600ba005c065001600bc032838b1bda254424795cf02a900be03291df00ca584c017405f9b223cac063805e80e32af473a8b10805f0194022807125da0024247865b2b3600bc0fd81750b6633f2038c65d071617640388027259e196c02280e90f1a1a8c000856d0ba242c2074c48f0cb61ebc427863516ed01c6967848f0b92168401495dd0f16078c4a8828f0ada159c00084db0532426485890b3215e4214370807109d613ec074406580ca1bf416646c99cba337a166c06502fe01940228d0f059a002401385f10bee3404259c4b319f10b362ec86c9160611e431f8c6105c25504a9f82cd106215e42bd8cdf127233e472e875180c6009a364c6c902ff05fc29a46c9a71a2f4a166c479072e55246cf8dab02021dbc14e87c3230e0d1a0adc5f11a010196022806502b637040378bd282b70194022815b16f2056c5e9865d0bf204fc0d885ff1a01056e0ad82cd1659179e2f88b2682b712040ad8403046217fc1fb8be4880717e401342cd8902056a120c639274e0904125410d9a02179c6834065880601141668dc100ca19745bb810d16e1019623c863f0c4e18d42c280650d921cb406384572a79100e201857d0ba7009c2fc85f70ba51d0e2b58ab08ba719fc5c0457d804e15a62fc85618be22e1a201c23107ee10ec09ac009026a31ac2ff8b48826b11e431f840327c62c442c08134880718fca9f857908f218fcaa082d500f10fde339810b069b1604201857c84db17e42fb84111705059e2bd953e808b01140b38c7c82df1cb42e54065823e0192034cbbd0be22eea022c0450dfa01a20b2c16f0ad101a603491df008901a60348167008a059404a8b210bf22ef20b2c095023e363c5908603177101a60b3804500d211ac08f86590b0a15d4396816504da33342f88cd284db11241a68b5f0be22d820b2c659023e16142b885750dde1124118849f04d901a632a844902ce0114099824f0462047c2c285711b1e15d4279810b0e5a19cc034856101ea1b1494f855907ee0e140b24561989617fc5a1416b906624b42b04167808a1bf40b380450e86174c0b587468e9317c4650419f833e16343a8874916a51d462fc874a8ba7174c3a3474b8c0632522e9c7690c6a124c118865d023e19642c2857106aa174c2ba86ef0f3a2b723a3c7470bf217fc64e419f833e2d4c20887498bee2d3a0cfc5f90c06104464a417da75a067c0be93328e8f2d442f88b528e87059c0228231023e363c0858673065d059e02291df02cd1c661b68ba6842f1634208416b891e1ebc31a816b042d1a2e223836d2c2d0d5e1c2835682cf011434580f5023e16141c281668e0b18942f885f7164e1034592468b808a1a2c37ec11f0cb2568c6c581d503b616142b880ef0aea0f749c3468b808a01bc022868b023e19642c285750e5a2e9c235852b113624e44ef8bf28d17112c136c659023e11ac0998493049e08c42c285750e5a01a41368261069a31da034c62708d60db4170852b12a6226c44e886b0d1620cc95996c7017a00f403446f782160ae21a6c63f2c5a277c10995fc84db189c24e89531136227449c88332d8e031c4ef8b4b0bf2062c63687c918e501a61a4834d04da01a2345c22702de22322b0c68b02210c661c585d921790aa66358be5019a349a135c92d0819052e967848f0552055413a956f2b3a1d8c0a540cd8c4e11bc637404584d603340228c7c832711bc31285f1032501162b08319008a00241a286e712a2321c23486f706d656442fb871119311bde22586250c7a12c402385f70be215e438f8c99268e3282373c45f092619745da8caf0fca321c33c8e5d010632822b0cae7188a18949c68bb518de11bc2348caf1bda321a066c561068a0334579846b06e21fcc02385790af61c7c2f88cc7268e332a066c561068a09ac06682892b7e1b6e2f88b108cf31da4aae94a10f5a1e9c1cd965a8b27104458644ab851256fa0c9c44b0c7a1274b0780470326226a154c48f055219e2066c37104d61584022845f068a0bcc23582010fe6011c06685790af61c7c2f88bdd268e2f92154d59d034e12aa0c9c9390551) (q (ReplayFast.packedGroup 6 0xb42181cb9f02930e240a442f781521a5a178c71d05e213b42c08711016e14f2178c51918610b4600582d1167e17fc14b8c3085a3002416682b50ed2192c31a81b3021619449ed804f046a390c6a080ff042a35ec5518b1b01a22cc2166c1b1056909de32987af0b0a18d426482b907ee1b1c260811b01de48fa12ec4490c8211ac29581f3113a00cc8be883304ee458210dcbe10bfe2ca200cc4570031062e31c809701e60c6a0c3c44b0b0505c621f8218829f086c2fe86031671052605880a080bb04d402e80271a0e05245f5814f05ee31c20a7c44b08d60db4170852b0f422274019827b10ce347c31a83b6829336549c6867a821b05c4446405d801604d408695dd031601740a78345052e0b345cf8149030e1cb4168882506d60972168c89b127253fc17842cd852e053c07a83570369092e320889b22fa095c0808d8f00f1053eaee814f173e1c741258d4906da0b3463585fd18c9092e312844b0ca21904235882501ba226c2bc917d1272095c8b0810103824ef42b8872d09ea53fc12580ef05a20bc65f980331a4d092e320844b0b060bc40198b10829f19741258303029e1c62181c825036a0e8c0198b8685e32af41068ba684bb02c418184d125021bac3f7414f8a2a098202ec00b026a04342308639029e00246a4805d173e068c12e824d1b1e26a407c418b821a0bc45cc832f052e30c40c58b3f173e0b3428c418b88d627fc0c5840912a655d460e82590eaa4ac2197c62700122b348b38bfe85e3053c086863908c211ac0048acd1a922ffc9ef89a7113a1d54433805d034654ac126827b018e1a2a02ec009071606c471f805c821b309c23b864105e22f4c197810d04ae04046c78297037f33e42fe8d00821b115c313883f106624b408681bf0f6d0cbe004832f18c10bc6613814f0362340431184770c8208a40048b0318c23dac1708455107e17fc400892d16f20e34acb87b685a31e2c14787f51c1909765cf810b0ca208bc230863903460bc430f824d0bbe03e4051c0a3043d092e1fb825d0fca39c202ec65d04960e2c168805d0fc90bc65cf84610c72317c0d1824d01ce03e407b870685a30024a0042cd8b0a0b3214bc7690c96165431a85bd02161304264414fabba11846bc80970496053c3f7861b02161e3c9604149abba2e7c12e858508be061c39d8735051e049c3f782972ade0524178418781ea0ba42c285db2a6256f401884f3030d09763c587af0ca257743b48595007619cc0d9812f05a24efc04c424b88c2143a03ec92b126a45f43fe82550cce3e8202ec78b00021ef4aee84610c72128475b824b04ba017427a90b10dbe13ac45c88c10ef61d1485c8767051e01f4a91432f8c822c0c3898bd28623042c10c42cd89da02cc6c785390236045416642998ca21614a82414f8b0a18e435c80970f5e30940a74259984e0db45ff420d888e160a09ac03f18f9021e2dc883080eb03d48db403f826a002c01f8087041a11646578c0b04b237ec1c38bb500ea20fc7ac81c112c909666058caf041a11641a282590a0a45246434259868a452422c85f104b20a645d783972ab9096675d827919010836605832f06220cbc1068caf188a09642bc8ae719420f8e2bd841119310cbe320820d065e32bc23d85fd19320f5e6a180b30302142c110425988ae08dc32086250cc2236c46e8259106624b46438d911e560bfc1f2432f995e311404194ff0e5a17f42f88027065e149456f432f8c82151c96d4311a9923282106d38d1769021eb09803f826a002c01f820d19220c54188842f07c60cbc22f865d0fca0f5c22f8c87072e07948848385010d10be1068caf001604d401f820d19220c4418a83e30896468c088871f06050f8e197845f07c610bc1cb955d175e10e4570442f80121b9c1a243e38346528a1ebc67919410cbe19784ab1bf6112c22f865d0fca321c1cb9109176a00cc26585f1093a20fc1b591610382329c043c7932d620f0c99182f50fea1c44ae0874f085e021a197c4ab1bf62ed425586410896117c04180330bfa5aa424e836b00ea20fc8b083df0f86326c05887112501083609a803f07ae0cbc1f18dfb173e1e2c2fe8bb5041a3262268c0b1299912ae2f8834487c70d142f883d78956328217bc0f506ad0836ad680cf819e0d5a01fc1350016197417b803f0ed21f946928003193100fe188813500160bdc01f41a78346154ca7c403f99223284106832f19422e7c2098bb500664924622846d03e632bc8be8c1b22c2321c05881c1007e069c10f420d8cba1f9423685d90716269c10685ab03464112188c00b18150bde6058641192211b417b81ab1b6656fc3b48291062237340589563038209548be8c4503e62ed2188c46d089619042ec8dcb093a15e444d917d2666095c2cb81010db90bde605831119420bdc197c5f1194d0bde6488413082a11b42258229188a2ed464381f3006649248be88cf22c20f5c44682f905ee1eea188cc0b192211b422586250bb2372c24e8df5134e15e444d871f0eaa45f48b081c105e21d2401342f18f1617ac3d487f50ab6155417896e0859b13440184299976e45245d44279a34a18440d1822f08b211f41cb8dfd0622441a13bc2570427019c26f823a841b32445da843915cd07ee33a822282ff19048be8c1b22c2095cb6c8de1039205fa09ac13518f9067e35c94a2827f) (ReplayFast.packedGroup 6 0xbe408642bf802202b4a758b11057719042f885fd01062c540facb191616160423d8062815b16ec58885f10bfa2c540fa8b0a80230aec0088ba7026610e40569519004e17c4a788c5c815b10e409980ad004e17c462e8c6d2292141c62a40ad98d631dc2fe801918ca162c1f04011826600440569519057d02b60088133015a0afe01385f117c902b615d8011009a57745cf8641066613fc5f989ad0d5615e427680ad0a4a14e4150c53d0d7a057a008c2bb054253c415d82a10c4a54cc419883122fa04cc15f8027268a17c4693801119cd0afe15d8625009a57745cf86412a7e15e4a99883328c21c7c16482ef0e9a1c2427680ad0a790a863129533106220cc320953f08720afc09982a11a010afe21c8133057e009c2bc82c91a1d0afe8be93450be2336c0438d028577092c1328b9902660994026946118621c7c2f885fd05de009c61795dd173e02b42c084ed05890ade3c98782854317c40fd41f5abba1e2c0fa936a852f1a14aa8424b84ca2ffa0fdd519004d07d6ab8815c815b02b40a98d8e83630864013419bab3e12fa0b9c1cf065101d6091812903f5013602683a500b602d41bd82e700e902d61d2805b009a0a5408980b522d62cfc5bc8ab308722cb2089c5f9074a016c02682e7068a0dec03a40719b761a0c60d889a809b01c47658173009a2e1c2f88b8a809b05cc038804d1d9607d41d2805b03d6044c5bc8b49033601bc559419b849612fa0b9c071009a4e040cd8ecb03ea317c230822f046e0e9402d81b1052e259c242839724ca05cc1dd83c905da00c415b854d245d0a5e32e84b916ed06c6038804d1d9607d411b83a500b607ac4b38a0d22fa17fc44d8d391a0101360fa807129da06c402682bf0c4a2acc2f88b871d0e4be45b78b81039e15ec41e404d836201c4a7681f50c82317c31c83a500b60cccaee833f1566263c5a48b930c4a1aac22a85790af60b245c0892d0a4a363c3dc87b702be0d8c38f87550e1a013496641b180e206c42fc82be836301c40fa8641046e0e9402d833f036207ac312896708e6070c50682f1107907d603880b5167e04fc05a82cc80e302d41d2805b00e207d43128b3f16922cb45bc845508da07cc8be916103820a5c5c98d7116de14bc0e0878b054e00045c3803307be55aa14bc46d03e60a040438b6e83eb01c40fa8297054217e45f542a18a2a17e46834297816a04fc0fac071074a016c0fa829717a6132415d42978a2a17fc680876929be180c67c41f5816a1342043c485072e2a92038c0b5074a016c22c961300e22cfc5968b930a0e2dbc8a48b8b03ea0a840c080871f4107d65c98b3f22922e2c32e83592de501c603885f9004e2fac2ff82971a3d04fe2fc8c3480e3584c03885ff1a4e1da4a6f81198c063472038c0b509a204642ff850700e231ac62d8635065a20fc50641198c0606d43258bdc80e302d426895dd0a0e01c43b4863529be0cb441f8a0d0c06338a038c6410bfe189423d8459016a0e9402d8ce703862834ad392c3107e01e409f872d0ede20cc73c90532ae254cc0388399023207d2268c5ff18621da4a6f8603185d0d6623f8359094d13263c98334898310c459244b988da190435b84470bf21a02248cd072292343a21ecbe722922f1215dc6410a2a11b44b38549174d044e236847316cd0316176811301c6031208cc38102320aea218c1211b1d10be1fb802686b3363c1ac852486c7194424842bba9060d8c15d843c87770e5c29b804d07910b5e2fc82d6874749940b943878bf22e1a1abd5d30df10b5e2f885f716f90b4608e848b04620dec173845f1c5a03d47b482d6816b0e94132805b801604d401a80b505a2584c1ab805b29da0e1a136c26d165d0e1e22c8b3f17261414596405b870e016c59f8b2d0bee085c5c1914916d10e1e765805b8be2016a1abd613167e0e1c23e839706ae20c42f88b870c263a1c0c08fa116590e1e2e485f10bee016c1c385d316590e1e97c8b8086af45f4552956d1569016e02d8b38865f18d408d811501de0eec018431b83025baa168c5f9006909863d786570c3d072e235836d0a560fc4ac940b5806a002c0e585f916f20b4459f8b2d08722acc2fb8b8105120e1405a871105b9072e01a863d026a002c18d85f904c22de4235844b093a226c44e917d106617c459f93a304aa04240e5898f0e022cb218dc5f905a317c47658b8680bb17e459f405b96d645245c44035801604d402e8035186a016c23b8641057e009c5f583d71a2e17f4a648d1e80b7017401a805a857f53b4013405b80b6009c5c5867b052f180c10b8d16841312242ba405b804e53b45f5404f925a0b2201ac05d006a0c0c09a805d05a200d49c6833f0e3a0024320804f0c4a11dc320805b0412006412b81011b1e17f458542098c8200647b5405b88ee190455e8bf31ed61a7c422857909aa13fa027cb1117ca1c4c635403580ba0b4401a8135052e01e423b8585067e53b432084591b1e1494080872d04ae20fc421917d108a21bc4a1804f00c63a6410496c2809f4acc25a81b4806b017409a800908b2194418d85950c6a0fdc1a68235086e10c411987692052390c1e484a7009e016c91382bf1a8235ec27a8e37006a0854a348e4e8637189419f8477063619043fc93e31b1e160425c431b88ee19047b5869f05e321142bc807909aa10ea168c00b05e2))))) (q (q (q (ReplayFast.packedGroup 6 0x34468087df04c6460c7ee80c101fe0a940248222857f068c5f241cb95aa2ae457f844d044e55640e58af8855309940d186fd18d62c445f2862722ce32820d1c2c51aea061e15f82c70c4e061c752826503460b3431f82a918ba3234aa0953f08f220c42bc857b1272018c67942cd859e340a0d1c2c704ca002c22781871d4a089c15f86fd15c22b545898aff08f214ac1708375113a200457c838d090e0bd20c3c2c7057e1bf40c382650016068c1668d27004e120432c8263038257fc16c8c55071e3974945945512790b66aa088311272397467342cd8016113c3138d03191a3174aa5847905c2550427e8831071a0e3c49c8cdb0f860774243946a8347099400582c7044e0afc37e8ae1162a068c56a4187858e189c15f86fd0892009c31e82cd0016061c167846f019a09bc6208c5509ca0dc40ee84871136254cb69825f127206042bd8125150a087c631876f06420292167cc6d22ce328a0c3c2cd00160b1c2248227057e1bf457082d915aa14ac1b682e1030e226c44681dd090e552443584f6859b0b1c15f8011059a0b3c0668c4b04de539462a42cf8c4e31b4637846929ca33a2166c2bf0dfa00445898aef04de539457c42c797ca0afe15f8265239a002a15fc2bf058a3a945e942c58dfa05fa15fc26500160afc22284930dfa2af45ce82c19abe127215fc46b08de2eda137ce5d22da103a12ec40f190614ac62b424b87ce0d1a109c36d080a1aba0e5c38f2ab22be496781010fbe12bc802836b2d121cb4a268ae0834757fc0c3cb1315f21b8c2d2417f8be2009a0b4cedb08e20e3c4dc416598ba1a6c66d415f8e322ed2086c8db127239745b740a384ca002a03bc2330b320982008c62500ee0e940088035001617c461883a5002200d42fb80a3007e092c03b863d001601340d587692b7e09ec12c810d08d6111c25886b30c0e084a086d2c91841028e03b83a5002200d4005804d0146532412640a3ac2611641d28011007e092c1708077001601340518ebb2aba2e641c68455187a11e427e8acc81470e9400880350be201dc0058c3080ef01349c68625074a004401f8477009a00d431e824b021a17c40b2807717ca057c0e0825522fa226c2958bd280ef0e9400880350be217dc01f8477009a18f422b80a302be070412a883f22fa24b444d88db0a5619842bc807719f1028e10080a31a0105961d28011006a17c42fb810d049618f401f804d02ca05a40d5915f156e1a9c5e64169979e061c55c4165874a013410081a302ca06ac8af8b0a82cb2bfc4b0825c821b584c12583a5002200fc23b80350c7a05a40bf83d304de17dc2f8810d08aa05941b680dd039637d42bc8be707f62f7a0b2cbcf057e2f32086c3a5002200d42f885f7007e0b8423b863d009a080422b810d23321ee43aa87230e42028c22b83a5002200fc23b8229006a18f402682c11a02057c0e0825525865bac41f87750ee2169c0b288008583340c3cc8cfa857f1da418f8d2484df05a4008814b8cba052a0bfc3a5002200d401f824b02d217c402685c9040219743f2831904de115c0bf81ab0ed21e9c3d6870b2d224cca0bfc17f014714ac8de80a282d3092c1d28011006a0afc2f88459074a01341cb955d002200fc01a81691622068c5f242bf874a004401a85f10bee1164125804d007e0afcaae838d29920b8423b822908aa200441f93452ada2bf215fc4770c7a013421e81a31a260f5c58842bb8eaa535215bcb6308b21f7c25482c71a65092612484ca84970e940088035009a17dc12581ab0ed24b2463242a1a2be2b4a137c3a5002200fc23b80350c7a013421e815f038209548be88451136250c29586c917a905fe0bf8cda842714ac6f7868a836745fc29541a38e0655b20bec36f0d31057e0589562821b24ac49a917d0ffa0432051c62508da19040f980a31b6d043612a80a3a2fa08a412b8271042501de22a840c80231974026826500221c74adf87690356028c10e919700ee0b04167817d03fe2d8c3f340a3809a56fc14881ab0ed2167c0d9845908fe55741cd839902be054cae34011809a004405181a31ae5028e132810d0146009c126c5f11861066e47188a5033611a460e419b9cc62b320bfd1490be2340a086c04d0022068c6b9804d002205fc051810d004e09342f8800503362c42126c0a3004e092e2f88c6a82ff068c230822f072e12141d194c6821b013400881a32996028c013964b02b5028e0268011173e068c2308c5f0c72093407380f901ee028a056cc310be230d2041cabf17da0c9c5ef407d8c4e10e4236817f04de0f9200cc7090f51004600c824b00322e9c0868019002201340568ad918d611b424986410cba020c2fe8c7718ca39ec3b7807c851b1c3c97a410d803231ac2f8951918e102b600c801115b253ac6304087abba1e2c9b5873d0e6e0574093963d0f51006600c82651862099400880190be217f45668c35185e013405995dd051a162427682a12b6d006600c8011157a13fc5f285f108622faa03ec0b315ba01f4a6e40198022189415f80ad00323404693846d010e07ca00cc2bb0c8200cc00c85fd0be20e9402684530452080415b8d171a0e34b4059846d03e64584467849b07c201f4033810c856f048402682b7058a45840e083270e9a0a0467142c59a1e33e42c283d8810f0a040438ce6821b114c8cc8f2b0eae) (q (ReplayFast.packedGroup 6 0x161408a811b065e035c266859923f102265e9800d82be0424006864100020404236825722fa226c41f883322c6060421c808900222b3c2078ad1283a04b4150415f801a04243208001020211b412b917d03e50036024800d17fd04b62fb8026801b01240448109002200345664089821200040448641020211b412b883f22fa226c0af846d0c82040412b917d113620fc0968187802231420afc46d0892057c24e416b83ae0e720afc62702d5022608480010092048412c8bff0242057c0e585850242189c0248187113a20cc49696c718d2031c618865f0111061e2c2840f0a56300c1a591cd065e301a0afc6270092004418a88cf113a20ccb6380c7182609a431a85110b0d04260008101002204240ea864108da095c8be889b1782111424e8ba706e62af2084c1d50c820004080846d04ae45f444d80111782111424e812102bd0376a7f872d06c1001e49e883f032100060008c6101ba000400381090c822c0ca9f85790af633e46c780270be2104468041098002012461340dd97a6000606e800108720124008800d17fd005e5fa93af17f1003621c84490c4e0344a99837318de351c41b841b10d20c2c60983b12ad100060038ad9000e03740ed8109030e00041b585d92a424d0414e876f055a0fac57e40018402001c06e81db0212061c32b846d0c82112431382271b9e254c24e8579031e061444d889d0aea45f4419874122c2095cb63831900ce032c3e382710002003400b85d50b7e29da0c3c01115e5042656c801115e62c640c3810906d617641548afc821311b432084490c4e089c4a9849d02120b120edc00701c7012456640dd83b607540718ba70c4a1904223858306e6195c06e8579176a1d042ba40e3974e001c0ed81d50c4a12fc44d917d22c224e41b9844708da190406e85790af62fcc5ee80e31509076e0038abc81c717543a840c188d2030203ec38f2c4a4d1201cc1a31255001e071807d000e2f4c0ed8d0704ee0c442c2803881c701f400380e3018a076c68382c10ded076e2fb821719f1074e30a861d0485038e5e9807d800e0afc03e82c701c6074c63b81db04ee31c20edc5f7042e31920e9cc450892189c2f696c7018e076a071c007057e01f4163801101c61ebc22482290022074c2c28657057215d46538cd106da14ac44e8239018e12220e9c011059e145c2c286570ae215d439d82930bee172467196071d661e341ff40e38c6a074c16682d9058213342c680e30aad0b660e986f7059b329c66881091a59074e2fb82cf0b0a0b3401cc0b3099a4e5c263853901c600e483381d2859b34740848c98858f2ed45d3852b11360b1c5f9858504ee2fac2fb80b1064a2f72163d17d22c224e42dc8a850baa2faa149c0b3099a0a4a03ec2c7057e001c2dd821702160b6406282cd066611b4320855f1a5a01f4b5983f319d50b6606282cd0bee085c199846d0c82347403e96b307e6338a166c011059e0b3466842cf8bee085c66342c78b760afc062800717e60b1c5f582cd85820c42163c5f722922f742908966858b226c44e818f030a45f4419916104ae5b1c2d3800c858302cc266858d2c6e14e427880d6857f001c0248b99042e042c61785f7043230d2149c4c7103214fa142c7af0431074eb1a84ef01ad001e0038d010bfa17c46838d8f19f1068e8be89390323130c7ac4109830e1124313846d0c8208a4295836d0bda226c4a9823d22fa24e4138818f030a032c8b082570f86175408483132679061e114837500fb1124207807d1135030622480c082e710140b9408388da19048b0829304ad001e0418187000e473463540078346020c0c3844908da19041148133040206441428a790b763284295836d113622746e7895322fa08e40c7818522c2095c065800700ce230c00b857f105617dc0e980c1871e0302142c2010346020c0c38191089211b432082290266349c2c282bf050a328215fca790892189c236864106660afc44d889d22fa20cc8b082570476150c11e42bf88da233c207836b19ce0aa666e84351b790646313846d0c8204cc63481910be217f4418883312a645f444e88dd06da458412b840f0cc20a4e033857f118620544139330830f004466585fd0be200446638d8f19a1020e0418ba30be217f45d28d8f1741020e0d18083030e2f92046c48d011a0da43b7829d07d5061e149844508da16ec0af82c081072f940d18293030e111423686410266188c2f885fd0cc215e4154815f093a226c8be893922c2070404187c50e5a4ef45f542a99abe11b420788cf09fe259c1b580b1055a54520c3c46d11b6238c8be88a522c2103c46781c1030d0a4e0088bbb0be217f45de8d8f17710a16295836d05c2226c44e8953111a24e443383a90f8a0a141db4269862a254c0c88c3084b3096460541a38092068c0ea91cd1861076e2c294fc83ab01245cc41cb8092068e0088c12830f057c2938966830706f4119935a8093012400d81598462196c1aa848f02b2123c077815482970774b2e411d83521364b47906c81ff19842fb85790b25006e02486fd0cb209940a584810a6a566c00d80ab04d103be0d484d90b850306202851c81272f8c08e81db03aa03bc344401daa8e077c0c1801d0342107404940498756061c0d182650552123c0248c5d2ab20a4a024c6fd030e068c132800b0552072c247865b057e) (ReplayFast.packedGroup 6 0x339a082c0b3009230c206ec0b300d22c4205dc0b300d200040248b11186219045f29541017620c48be80dd139e349ca788ca081bb068c2628d1e817754fc2bd8d128167000405d80b300d217c401386b52862478c07383da817701a40008105000201a405980bb01ba04248e6800100d202cc05d80dd02122fcc76d85f11256131401341098c4600445e09533106217c4013833f098a336206ec06900020374082c33f02fd03760088069016602ec5798141157a31a42f88831098a2c5205dc0110092304c8e68b98816701a402485fd016617c401380010d6a36fc0088c2f198e1d3476d892b07ea0e548f140b38092000403480110bfa17c4663802701ba0cfc78380b3239a2ada059c64117ba151c63440a997b2185c61686412a7d01a600094ed00d101b64b294cb03820c6a034c06d015201a422680010092004405991cd0c4a041468f85f71a2502ce5f285fd0be23b6c5ec892b016602ec6a1917d044207040eb81bd00a254b45f6897b02020f72082c0b30c8202ec6a18221030207040eb81bd00a208ec418883322fa2374129866102020c22054c049015901a600080490022304c0348641067e2f0466c8ccb08f617f41eb8cc680d300440248001182601a46e28ccb0c8217f42f88cc319a611ec1eb406d800200440549475071202c42a58965299607640de805100ae058416e812100d902a635281e50f260f0c991847d283a02cc05483212b8216da071c45d29f503767828b948177350c0599587044205d40ff40898c821a7c355408383ca259200bcb110b063282009c4692afd0006000822f01060fdc0008013002e020c32987af0c7208bc130859b037e1b1c27685810ce2178c07380a48107005c0098089000218e401385f10bee340432b807719f206949cb92c9098e160407c876523aa090a00bc01700263182027c04f1db501c638b873310f2242200bc08300e201240098c29011200041178011017632f4687844d0c4a19842bc857b19f2005c01383f705922fc46804017802618940448001009217c48a48d0119be069420696351fee4b24263892b0c2a1d948ea80171a6d02ee04180710092004c614801111b623748be892d1ed6343c65e8a4d0d5611343128edb0af215ec680840d19f1020e0248013184d01c600980891605005e23d85328027020c06e844b020a005c320858308da00040d280130c7202ec44d889d22fa24b48b08257038204045058755188a01c42e040bb80223144207844b093a171c05d40178106037408285a30026000411780490c4a005c1fb8bfd0c7a096433040178026012406e801117ee041447188a527be103c00b40dd8002004c041810501c6058c04480dd113622748be8939125a282c63b81910eaa042206ec0110896314420783b522f603720b1c04917fd038e47188a511b60414009804908961394071801111c6229446d893917ee30045fa840f08de2a144ef958517f21dbc396836b06610416044801315b1020e009804901062ffc0c3877f18d5038e009801101c6103c62840e3a2fa273c23689390026004406e84450b52311c299813481bb11b424e836b017631dc06e8c5a8107004c0448001009208045608ad501062b6c2f880270bfa0744569408395aa188c3208011159e151407185f10cc217f476d892b234639fc8be808281c700446088ace8027038c2368641088e0224000863902c612fc1b98583113645f412b81010026372c4d380470af21d5438f8105034a170c2e084d70c2a165c36e4105a2c2070431c8105004e194c3c585e90bd616741ca855a820b19042368257020217c432b85750e823282038c6570e824d042bb95650779004e071864108da058c25f889b22fa095c0808373011208040cd80271b9615ec0098d8f1a39004e1b9846d008e1c8c1148447097e226c13889a70c8245f412b810522c224e42c18a8513be01c43a280128337038c320846d02c612fc44d917d04ae04048b0889d125a111c2c18373000218e40cd81a50c4a1fcc4d385790af61d541f8840d0b8617040858c9b09ae074a0cdc0e302c612fc2f8889b22fa45841b983f11a4d058e000822f03361ebc0b18653114e066c0b1878b01c611b43128089000200445798b110eba269c2d685d90df600120e5d17d1136103a0b1c0890002009c2f88b110092058a0cdc089000208bc024819b07ee009c0b1c5f7034a2c2c2c084c7259258d49cb89db0d82475430a81628337038c044819b004e19040088af316223b6c2fe892b127207d20cdc0890db502de05b86e481c7076c0e580e301120004117804904b2066c11c802684b3195c31c85790af630c461781a500ee09620cdc63d03b6038c1b98089009218943f9866105fa4ebc0cd4259898e4b249cb963101f21cd4121c4ef0add08e61fb8c3083b7072c071800100920dcc0ed857b186230f46178625034a4f24b6041db86e60a1c61e41cb8396038c04480010092076c2f880270a320746117863904c2166c32b87af0d8e1e2c0e8927a83b7188c1b98c3d0eba5b02071c08901c5058e3678d3682134af40134089800200366ac84271ae60654a1880f31be61614a678163014a062a000c089001a0004024801118c2309c65e8641239a34040848b032a7e15e42bd815e821318d408481d5021605ac03b82190922337a0eac585065d057e2088cf88213))) (q (ReplayFast.packedGroup 6 0x6603e805d02061ebc32b8019004e0d14a8c800104560e2c71e88a7008a2c6c8e68b388033040c02e8019275e01dc59f863d088a05cc5918439155101de00c934103fa1e7c9d787410cae040c00082e702f2093460e80ef00ee054c046417980324d043b793af020601741d28179087208e20bcc63d088a05cc57e40198032040a022cab30d4e011200cc63d0c4a017400c8acd0e7e2e6435485f70cc215e41268111882230ba00cc05d00321a9c21c8bb4803318f422281730be217dc00b8afd00322c2a081c07d020604441a2800116f1040e03e81030223058c5bc410380fa01742f88111091a07f49a08741275e1dbc3cf8103166a308c00080ef00ee057e0a9920482072f4c0818cde822301f402e815b184e18945e98b0319221a7c2fb80e78af2057a02ec05d23be017407980e702f2067c08889d3049905e602e91df00ba03cc07381d10223017431c80f302c6067c11783a50b76195c04b81792a521c7ca51929b022209b435189370f16229412e41d180ba03cc07385f100ba18e40b1819f16723b3c138405d80ba196c11787af03e217fc0e885f90541074630185f9004e074468941f180ba196c11787af03e20a840f8805d01ca45ac0cf822b05321114154964316ad0aa631293df08d622743f985f7125a15e429441f180ba03948b5819f045618942b08027170e1d742d6960f000a11ac0f88e1716ad0a6602e80e50cb608bc3d78ab30bfe2c4414c82a1914e009a14cc05d01ca17e4559427b81ca2aca135c37317fd01768b5800104d609ec11787af0ce60174013427b8c4a00040cf822f0f5e1904236827b045637d438f8673098e009c149c5f7170109ee222840b13a60ca4337802684d709ac004800103a201e2138c00113a62e1a135c0270c7a067c22285f1186205cc67393af002d067e13583ef033d094e11787af114d067e135878b0ca6094c0b183a5033e09b631c80f3045e025c0bc95291af24a6cb3e419f84d6094c31c87af033d09ae12980f301ce01f4129816319f909a62b3855681fb0e0cb21865b045e0d5403b8637091e03f42a88e8b0aba254424a81570e521c9c3f7808502760a3c1ab40e581ca0002129c22f0f5e094c1348653114d09a6013825304c201f42fc8b7884c3480c0004259a2d60002129c07d04a60744004800116e1094e013807d02b5090e588837318d508ae5598373169105e6a94817904c101f6a78807c844b00040088b64834317e46684195868a000203ecdc500fa0cfc20141558c4a2d945598451167e17c434f89cf170e15e42bd883f011f09ac5c0407d9a5601f4348800116ae01f40058001002218ec5a48b2d011e3704559408f844e0b84aa0883119de1f7c0478b6e80fb1f7ca97833f000200440aa8b6500022cfc0008b4908a211dc03e415580022d5a081d345170a52da03ec2e1171601f45b740b5816a2a9a072c103032a0e9c0d0802301c9040e3468155085a118c12281030941068632c81a1032a0e9c0a8822480770f4496e402b846218d4015803b0b2a10ac1158d8884832cb45a48b5704822dba03ec22900f9090622782272a820b8466b423b8902514211cc967173237ac5e0421984f6507cb39830c81cf03d407342098bf2058c104800b16ca0b440084209a3be07fe04a81631b822de42c285cb0e5a17c40b18b2d140609b45c441f5842e2e020f0c58d0801076e0b18b1d0a56227449681630e0907665ac8a03163d075e0b787c483a70d0ca7f41bf809a2d920dec265167d06c602d800b1665027e10e8221013e035a0cdcd01239a32f20c8cd010be2341a021c47b22fa24e4021825729fe3acc2b9418b973e00c20c3c135239a328200cc657003103d632b80f50b0a18d49ff80771c1a1c9c0ea813b0aea1cec147849f086e4a120bfc45f2ab905d622788dd274a238a0b1c001029302c42c28a0880331e3435187350e7608ac8358018825b16140c541138c52538a024c6590091004e222801280ef18d403b40e188ba090206ec11b0531000e179800281770804089405b874a016a01ac3a5006900fe1d2803e816f038417440a98c8e1aaa044c2310fb501a61b685ae809308c429140018092000403480030cfe319201cc5790cc22374419892d0071012627c8088800301a40008ebb00062e9a01cc05f0c09000e01c80690cfe000a01cc00100d23aec01c80a917e500e60088049000201a475d8149178211340018625069a16040138039081902a624180ba809300040018011016d000e044814900060004034804901ba5504418917d139e042c75d8c99043253c405481a31a39037606e8b0b0113037403483110259000e00080691d762f74312800101ba052432080691d762af44d6857b011219845f988dd125a5b743aa87df0005052600080691d76012406e814917322b34a30871f098d052606e80690092042c61785f7036104265cc8acd187a15ec31f953e816f0e2438880b6820b02948c4803081cf195c31a858500ee0cbc10440dd800201a4a658199029102ee3ef85ee80d301a463580b3816601a400080bb1b7e061c06e8c771db617c449580270bfa131463240dd817653b400040b78b1202da05dc069030e47345d340b382c601a606e81050166000405d8dbf08ba01a43128a791a4e022431c943123c6039c2bd84a11a2606541ed80a501f2009c110914903c2) (q (ReplayFast.packedGroup 6 0x8bc1fb8b8a821311443128163000e2cb449694ad012d013e2c2816308a2030c0818b27009e2ca2081c5850c4a53b404b871f0f7224b473f82c91a0d030e0b18560816700a40b1805b018602cc2fc8477002e040c66c858508ae189432080172aaa20c441d917d126e180c12b840d0202042c15c8d18820717fc07ac0171a4d030e23b802902c6016c05985f9002e030c5f685ff00be2f9a061c625002e08bca7680970e3e036c27480c307ee342206dc01719b1030e31280170bfe13a468140b382c6027600b8b9280bf0fdc119843f03aa0ae2022c0f30b8900fe113847906e24f7ca858193113a1dc43ba85cd14065544397892d1066115c6c891991e56169c06486ad0d0900ce2928b7c8053005c0148033181600fc0228b9900be2cfc2fc8345186a2ffc1a68109185d017e3128635002e30f423c863f13aa00041a2808d0cc20d4c02f88dd0ef2304c2a78c1c811b15e42bd811080bf115c31284790c7e1984331835311ba1cc43978771106624b4302823d2332163c064875b052d0116117826107ee04fc59f403f805230c401f84ab000100fe2ff8b3e806b11142724033959a00a60148011009a117c01f80350066273c41f8833125a17c42fb80452292017caae8d9d072e36b202fc04d139e17c441f8833125a17dc02291490022117c67386a70996340413c8be4808b013400880171a4e34740d5930d099a58d402f8bf2806700a401a804d0022005c58c914915fa0e5c2f8817f162100a60148033008a28140468345194e311404e80a90af60d3464c409d806600a4022808d068a00041e38b56811b17c465085f916ae09845da808d0af20f8a046c6250c8219840d188da808b0174019c6250052273c4228943011a53fc39681071e4e1dbc41f869f0af215ec0228033013a009c32883f7277a04bc11a8130813b17e40aa40338e5e1cc4001800104c20d143b88579125a00cc66380a7081900ce4968477045211443db80db0b4e00ca022c69f0af2273c422894329fe1cbc39881071e4e20fc49684770c82011403c8569013a17fc0318d1e813b018c5c54045800600041a285f10ee2332c53c84510089023601489cf107e219c00b8cd9011a189c3118bf31a4e09845c986031a3a1afc263939718ee0f0438f80c7089a0c3a046c9cf107e20cc00b869f0af6347403e834d272e34b406385f907f22e4c1308bf280fb005c693843b095602ca03bc34d17bd00a6573802900ee2c541a28001156617fc58895370c062c2a03bc5f10bf20554588800124062af42fb867f1615017600b8cae80a71dc43ba872f008b1edc3dc80338eb61b2a014c017163100664b38c1d15fa10e466f40178032013400b87af002212348d581fd26821d043cf956f02bd006600c85bb002d006600c80170052000403b8b64805300645798029002e00cc5e084392916304a019c01704224d049d78177294500a600c807d1979005e00c800b002e058c02d8c13002e058c02d8019005200b428a8bc10bf233441f78338805b058c5b240178032002c00b80bb1826005c05d8044802f006409a802908d6002c00b81b100020d14566873f22d61fcc9ef8047173215e42bd871f006630c49a38c2e802f006409a8029005a011402d83450c8200a422582892b7e17c400b40458052006409a86a715e500b6320801100022d0c1068aa68053006403e802902c6016c5ad85f9197209dc2ff8cb68053006403e8029017632f2014c0290b92006403e8b79197a17dc25981908053006403e8035068a00045ad4019805216ec01491df008a00b400c8627062e11ac28a8c0a808b00642fc802900fa011413b8d06808b00b41d2807d033500b602e80190bf200a40a2827717d500a600c820100ba0e9403e80450816023424792ed259e00b431385f90312555418b88d1004e0d1441a84190bfe00a4aa68465018621fc7508243013a1d5431a8d88805b0234132805d00fa0234967848f0cb60e940168027068a1e2c014954d08ca030c2b6809d0bc900b600c808d091e017403e8201259e4bb432d82310f5e17240a2863500920e0c1aa884f036e56643b2856704d2580c07d8053054a32142ec802c811b011400c808d0c4e14542fc88d1068a09ac566408d803203d4022805d011a07ea07ac04500fa006407a86270a2a17e44688345158503d600c804500ba01f404683450bb20e2c02280190816080402e8e3d011a009c22283a507ee06e45cc902f040e06ea046c9d31731011600c804500ef17e40fd404580ba01f400c8201074a1ebc02285f90312009c1a285d9071638f4b00902e803301dc132801880ef00648ef808d00ee006402e80f50206201c3548153004e0d14aa6824082a74734313863d0bee19845c0857908222e1a081c077156503d603b805d1659023603b807d16f101de00c807702b20234113816300020d142f886252916111431e80031622061c53c93df08d60dc444d889d0962269c023895310d620cc2fb85790eb61d641d6871f031e06141fc8d1310020bac06380c902720b8c2ac8725099e23e409d86ff0dea4fec1518c3a811b058c00083450be201740ac8be480ef006403e816300020d140ac815a808b01f402e8bd280330064022805d02c62cb48e68b8704ee2e2a022c01902c6040c2f880450bee07d45c340458b0a16ec0b1844500ba2c9c58f80f503b5) (ReplayFast.packedGroup 6 0x4cc014846f037e45ac115801f113a24b414380471db615e42bd871f170e4d1c5c0402984b2006c5bc800304ca544459f401f919e007c24e401b802e09645c9400b8006002c0b18029003618e4079822f04ca16140908e0d1676176c36986cc8037006c01f80290016058c02680030c4a025c090871f16ca2e2c222862f0bb500fe014800b29da058c5ba805f02c6000c01ac43116e100a6005816301e600a42e282928053030c005401f888a2d0a00dc0170016058c5c9400b84b22aca003c00102c60d12001c007000608c4005801f07ee006c653401f80060f1a00dc5f90017000c5ab8007003e3704001801b068a00d422d800b074a013c44f401b802e006c5ab401f80062d5c00f8029007e001c001813304620fdc013800b008609bc643805b0bee3262021c003192100fe099800316ae065401ac0030e9100a60148003000e2b9c005801702c6172c5a6872d03b100a6001800701ca2d5a00fc05d0007007c0998003000e08c40398007000600a40178043001600d4312863f0bf217fc301820108f219840da8d131a3e15e416a9554806b001c0018029005e002c46e88332aaa0512014c007003e04cc001823100e6000c100801f0266010c23c863f000e002c2ff85f900f2009c1a285812a9a018c139838b127a251471d88a50fd6059200fc003000e08c400f8dc10bf200a200fc003008611e4003800b0462007c31385f9062e17fc683803387ee340200fc01f000e000c021847900162af42e5872d13be251445287eb17a5007e00180070462025400f8029804e0fdc3f6401f8bf2000e01480030266007c021863f000e002c118803307ee1894013898f165a00d446e945d00a500d62fb86610ad62e02019c1031659000e00180071b822acc014c001000e5a94001c01f008611e431f8007001619640478003005211141b880351136227449c892d0f8a1cb431282871bea3b6c2bc871f0aea00cc2069603246a042c02a804880670dc4143857b0c4a04cc23c8b27006631bc01f802680532de4001c08f0266007c02184790c7e001c005800300020d1431285f1013a0dc401a80292d8237d4a85889b0af215ec3ac875b0e3e1dd449c803f0f8a1cbc98988f90dea26849a389a4813b007c04780070086002c04e8625026600041a280030c7e2f4c52680530bee039c330409d811e04cc000815b0689014e228847911b6237449c892d0f8a014c3e1408f803e010c23c8007001608c400b808f013a07fc2e5872d13be24f44968edb014a280c59640a596ea0fdc5b9409d800e002c021801f011e189423c863f04622a8455591cd02ea2abc33083f70e85023e0478163000e002c0008345013a010c137863f0c4a11e455e8afd02ea55240ee816b0cc204ac24a8579023902760b180010db60d12047c1631605016eaa481dd02d604ac09280d7014a087a00fc05b0266001c04780e1004e117424080e5003e1582047c05b0266010c23c863f000e002c11880e50c4a1144047802707ee2de427283710052226cb6085790af624e43ae806316f9023e02d80430c4a001c005845101ca18fc04e8b7909ca00a444e85790af6023a04ec0070be2016c021862501ca2dcc1b8950b2d821dbc15d82d680b7001c04a827a8087010c00385ff00b603d4099823100e70fdc201405b80b6001c02185ff002e01cc2498201046237041fb85f90da901ce6e08b1280b701cc003800b0086016c003800b008618942ff809d002e001c0058659023e172c362858500be15c426386ef2c0e097c23380b317da0c5c68440b38412001a04ec0171a0617845f34073802e001c04a8b1880b7189400b8abf0bc22c12021c0430139013e31a845b090208c432c853506aa098c0d480fb09b2052c2ae95ed23e5010e00380012d4a058c00083450c7a001c00584510c4a010c00b805b08d601cc2728029113a15e42bd892d009e103468e404f88d60dc44d3875b0eb21144272889d1066058c00083450c7a18946fa88a5113600a42f88003002e2a040278be680e7058c00083450c7a18941d2801702822afc0ba80fe80b7005c687404f844e254c6c8818f030a0eb4064814302722234171872511f21bfc37a85410546138430585cf00e5011600b8bf28087010c130809c8087001c005801704b22e242f88edb171a24dc07088a516f614ac8b58b4a805311ac1654007800e00a4022804300be04fa022c043000e0632021c0070052058c59f40078052001c022805b08f604d42c280b3009e017c02140b38b0a189402d85f9026a17fc2288c9d059220cc4968f1d0f72078c5d7405b82c62d5a027c05f0bf22ec407993970e950116003802902c6005c5ac85ff194601145db867f0515011600b80070052058c5ac85ff1946180c0228c9a800f00a40b1805b0166013c00384770b0a044402f81a1008718942fc84570c8255540c4883110765bac49b81c30c0610340218ce0822316142ff86250bf20b0c16488331e3a332a003c5850222017c00381631715001e22b862502c6001c496840d052504460b1805b16ca058c081d1cd170d013e0598029009e058c02d8111178217e4a768103089632f2088c5f908ee0444097805f17d504be312822f29da03cc04b83f7272e1c7c274860319e904462ff84510bf2040c5f2404f82c6016c027410980be2ca2027c163005a013c0848b2d02c6)))) (q (q (ReplayFast.packedGroup 6 0x1745f791cd1a4501760008a7f035a532c05881990141016e321846f044e18b40f9917d12723d641f08e7b29fe1dd42eb8891017e01c202ac1010b6a2592029c62b06ed013653f804980022c5c012ca7f001229fc0008005004e45ac026801d009e1e2ca8c80490f120cec012404f8002144a012c001093a2274496802519a901260248001287501360008c4e809300045808ad706da2b92023c00115e22c0457d8405008d00a60008028808f00045788afb02262c3a022c0010fa900169c68a7f000900d6327814c800b000466a8005097600d2021c00102f500d601a8009000a09940008c3900021144322817319d900fea12966f07d100e674b96c0806b00040028019275e144a015c451093235b430483b8800b00aca86800518fa00aca4e83ab006a00aca8680050072304c7588cbc807300aca86800515e500d6015881d2a1a001465f83ab089600ac40e80052a1a2bd400b8c14804300040104033800234ba016cfb90f6d00ae00080050056008400c402b80023352014c513162d00161d58004804b3b6c00840238c86536a002c00514fe002e0008c38800b008c002800b09261144012881d24061764236849d1136068c6574025800232ac011c0050016008c9018493071617640d292e7018e114400b881d08da08a4817849d113622740d1806915b5008e000864508a2160c58b400594fe001400dc0011955001600580050c8a11442c1400580322c44314875d001611b424980050bb2583a002cedb126221fc3ae863308c6026c34684a1004600940c089950be62c2c08280048017006ca4e800a8037000461c80011956000400d8ebb1a15006e0008019020e1914228801b0012004476d892b22fa5094676847d1bfa0dac0008477045224ac49b917d10d6096c0e0841f112e0b8463a401b80020064083800900223b6c495917d284a1b44676401980022c5a00bc6450b0500460008d22801729fc004c0011a15001e0008da28007122c12f8263024604a430a860d00d500060018265000200440268003052a19740b1800908be005c3f280070cf202b2003c00100220134001829502c6006c00580072292006200dc00300020044173829508be005c32e87e51ce239cc29b400b80360004008804d00060a5432e8163000e002422f80170fca343c2f8800b0cf230ca005c001009a058c00b8439163100060058001005217e42ff8cd100be332a005c029005a00060148033005618fc01a8043000231440b38047198d00060158035000200cc2d180488003002c01480030002116c1bc802b113e00d41a78c12801700cc2d18029008a002c01a8039007e3144024c04f0689002e00580170052000c57a8bc3197e10e41328c14808b00cc01480070c7a00d402385f7198d010e0148af2807f033465e4039805202d4575851501462b12019c0290066332a01ac02900162f02019c0290bfe17c40038b648057036c014c02b005200cc2fc8603006a085c02f8d16806b00ac019955510662374313802902c6000c01a80390c7e19842bc8431059238ac0a740398006005c21887ca806b17e48e68d1e806700ac0148033042e017c0b180350bee2e2a01ac163170100ce01591cd0052058c5c3402b805200ac30185ff0bf2002c01981e100be2f62019c1630016000c01f8042805700a400581630056078459285f7021100ae0b1800b00062c9c01a8042805300a402280330072012401386270c7e002c02986350cfe0cb446e86610af215ec01582c9185d014e8e686270c7e000c5c39555106623743308579059201e4b2282b4809317dc2fc863f009215a2027c5f70bf218fc1c380499702011e31a8627009100e60198029008a473431f8039068a009c8e6862715665554419883b11ba24dc3308f2b0af21c7c92d83f7162100e631385c90bf22ac455784110c6a133401c40338052013c013800b006617fc023834d0c062f72027c00b0bf22cb2022c029008a473400b80f50cfe04645c940458016005cb618b2f0bf2180c03b802680530004014804500a6000400480550c4e001c2fb85f10c7a000c02d846f04de10e40ba866100ba013c04694e519c5017667394e51861016e00385f70322013c67c4055800e17dc2f88b11009e2c2a029c045000e17dc00b807d1a3a013e31a8627000e18f4024c4cd00721042022c0070bee0004001801b00920d44022800b17ba1144003804f04de259c312800b00061604a72840d0ee62e62027c00b17a5012600385f1008f002c5f2404580162af2021c21b0bf2179a01fc43117ad00d62fe84c08067002c596402986a2000a00dc0450017006c00580290005002e00d800b045e01ca00dc01b001602ec19c402981e603146ac8ee10a3d007e091963e8037006c005840b0926005c32e8a9a8037006c00585ff045e007c09985f90066009a00fc00b0bfe08bc2fc8603003e03cc01485c507ee33d2014c00b0bfe17e400f82010006197401a8b76803f08bc2178afe803712ec001400b803609640018333003e002c0df8b6f080a263c341400b8052089400582590036007c099822f00062dbc01f857b1702099459f9149004e0fdc2628ccf170d00fe12c862500522d244c7800b003618fc5bc801f0266000c19980a90cc22cfc08680e1004d00a60058133068a007c00d825900062dbc8a481bc803f006c12c804d0016) (q (ReplayFast.packedGroup 6 0x10427686b12542010c38687e5051e045a020c041003a011c0358069005e029403b80b304fe02ea020c07300b2012c03e804100ea022a03ec07d0032010c034802f00fe50d203ec019008601a4017865525421b5c02740758caa158c8c14073803a011c0358b9101b101ae0348655035e06740a8863701021a3a034d54d00d20074118806b07ee0042035d1cd01521a8405f4069808e01c200cc019012a01a400c8dc10012011c00e8071015a3664047406980323704004811f1bc60aba023c0470042477c0074047803a02b4023811f1bc63704004806908120232034c047023e378c6e08009019a037c118808f00cf0fdc4ff8010808f008400c401d94fe551c0ef8221043a012c092820f0b3a5a6c2b6827502560074ad187cd2a8a0af4aa695a91d4a011c050809b0132027405f8371080a11140098e412136432444d834119dd011eaa381df043a09d4110804b2a8a10cc0448621030255346ba95a91d4a011c04b807d01923782023d54703be087409282750256035cad181812a9a3a94023954703be088410e804b2a8a10cc0448621030201a4224806680d33a9400440679a7a1392032cc5f0259013622595a0807b18b42378a2b065622743aa892d00d21eb201ac46f0a61003e01a889d0032003c49f8abc801f00640078cb1159900d600c800f159a193c01a8b190fba123c33687d8806b02f4581844b001e2b3400c846f2b0a126c1b5803d15fa10242078ab300e2543455e80350bb219a449e8e5d09c62c5201ac03506ca02ac03a403d817a2c0c237958506d6003c5668019292a2acc7178071060e108455e8b150c8600f43b787c3127a24e433481f315b100f61cb8487245e0cd415985d900ca4424035400f803218c400c949b007a003c5598067074a0132007c06700e62c5400789d31605003e0398b150c8a019c00c800f16321f843b7867d0205003e0398b1500ce11ec0078abd0c5a5ba2007c073162a019c00c89b715fa1174007407380ce00643248073160603ec57e840701fe2af4a408181022651dc58840ff81f62bf40e1847300e62c0c03380190c5a06241af96eb0ede191c3f08b1881f700640398b030fc6006432480670f2629b43d38abd0eaa5952039c0190c92019c236807315fa38bc13f889b16221654754894f163103d619b802c80e7019c20581c3071e114400c8f0f13562c6444d81f722ba2b9a033c01900e2019c05e950d007b2af401e8b0280cf02f45818019156601cc4a78067163207040e28b150f264fa45738e7f01ea30fc44d40739566093c00c8afd01fe2c643ee807303f203ea039c019156603fc58c87dd2bba36143c580730f5503fe05e8b0308963c3a07dcab301f62c52033c0bd00ce2c0a07dc1c520bd02f633b801880cf02f458c8f5922fa226c41f892d01ea2c540338abd1d0e17d458840f589260e5c033844b2b0a2af474381eb162217643149466817b253c00c40738f4e1aec1474067807a2c0c07a850715fa01cc03381811f42386c867407388f6191c41f8845125a250c8cc96710f85019e7ac81c115fa49f410e8ab2807b18b422b896908da01cc07d849d2c1e37d444d889d0d5a45f449c88331b223e8401e80ff1632191c3e194ff1eb20f8436c87450e2a019c0b680bd0de503fe236845700e603ec24e889b22fa03d400c80ff162a4d14081c94f15f903fe316960f0eaa361a039c49301ea00648e68b1100e62c6432694f515fa103c28b889d09ce009a07dc62d08ae01c407d8833125a36447d091990f72031c18281810eaa1c7c1e78ad881f701c423680f5003220fc07f825501f62c64081894f26d903ee24980fa82070704212801881ff124c32386451632009c0fe83bf0bb103d600c80f50fba2c6207ac62d08ae00644b4847b0fc62c0c0398b11239a01c407d849d1bea226c44e80f522fa24e44198afd1eb20f84a7f8d911f4207240e683e5050202f438a803d06860b9207dc073162247340388b030c5a03ec56c85d9050212dc57e40fb86d6117c07d96a90c32226c1b38ae681f70dac23d86470cd224f441f82030f863d6457383df028e2bf2039cb0308f6191c316801912d201cc58a914915fa03ec03896b30f8653fc3b880ff05e6040c0828831113624acb72966d249104161b58367263a2b9a081d6b30f861b6431696c11bea1d6c39540ff88f6006456c8c3f03e503ee00c8b0300e62c548a48afd01ea56141b580fb1566384c41f917d0cd212d456c40fb872e05fc07d4065872e121c118845f073e56548848763021e019450840fb896e176207ac3971136092444e40f388f65ba2016c1c30459000e016928b0eaa070400140e78302044a072c7df006503861be867700350056148801481b7036c0cb807081b7103c18e808c800300040d640cd80025a62064c00118f5030e0008a90817f00045e340bb8002344205ac0011a5102ce0008cf6815b00045c740a980022caa052c00116fd028e0008c74814300045e8409d80022efa04dc001157502660008bb2812f0004647408f80022fba046c00119d901f60008cac80f3000468d407780023312039c47b0c8e139c49e883f1cf609543b7813c80e3000453f8cd480d71ec43d9809880d35bf41ae406388464f1202fc00102662fbc6768d2f187233548e69149085e348a01fc1cf22fa220401f405d800229fc66a800114fe) (ReplayFast.packedGroup 6 0x34007810700390036011810100660034aa3800b13c605240518229002a0234a7f893d0d360c0c0384023802a023401980390046011c39680190292002c05182290162088401b81c100e213744bd40478072008c019804701460db40048ea50162002ca7f822112860704376404780720524011c00f06e2008c0044039806600e40068ea52bee002a022c1490145007600e800a807300e4006c0190066013c007814901460b8400680418012112c0058015011a11d404783e503e500e60198019001608a43968015011a11d4011814901460b8401b80710d3624f441f886d1cf6092c4bd4037973e03742c293bd022a19d402c4023801e00840078019001608a400a80710046023c8e6805f02e20042011c07108a200540468ebb22d600440b480a2802f01c434d80a2802b008c0078045001200dc005801500e2111401c80b5002e010400d4039808a008c00a803900920794328879313de1ffc35287f5283a042c0258182807300540388045001200dc005846d015a008c4e980270816390c023808f0f2600e2023c40b00cd00e603880ad067609fc0084023802a01c40228009088a00dc00580010046023c01c80ad00a2274c13f80b500221e6c19d4039806e002c01c8645010602d201cc0390046023c00a8001006e002c022800908da01c43c6834b0d2a004476d892b22fa095412b81c102020ffc15880b104fa058201cc023011e011400480370016005403880330d2a00443148edb0eba24ac73f80390035008e01b800b008a0024236801500e208dc6cc91cd004602b44f78010808b00dc005801508fa0114000806b1bae006c0478477008e00cc323804d00da02b2026c0370016011c0198647008a01ac00d847708fa00540008dd7011e01c402b81c10535011e022801500021a1a022c47d006e002c114801500e2003c02280ad008e023c6fe800522d60dac07080270146041c23b844d02fa0b840198f3d01720e343968820808f003c021847d006e002c00a807101861f7c019862d008e006c070931d069e20c4a9980a2808f113c9bd810702fa20fcafb892d0e5e1cc479591990d5a4c4c3ac8060808b003c02180370016005403887df0066011404786c3106254448be937b0035011600780430fbe00cc00a807108a211f401b800b008a05f436880a2808b117423e80e1094d00de0239615009a02b401b801b002a01c4004846b008a09fc6cc801101d6023a022c009006e003c022801b002a01c402680ad0b62226c435889d081611ac02384872b3209fc6cc878d0e5a004404787d10aa2028c1c58ec320850136aac8046806f011caac80470cb600dc349800e806f02b4020806b005e00da023c0472bfe02b2023c047244200de007954d006d011e9108047001d008e004846d016a01c4047805d0c5a5ba405640158042003c011808f034e02b400a92210015008e010800f00e600241cb8023001611b400a8077009a01fc01986471eb20f8473d87c503821dbc9f494070036108c19e8e79113a5612011c021001e01cc00483972a0602d4011801b00c611bc2dd803280c70084007807300120e5ca8180b50046006c02685bb072e540c05a80330c86075a011c021001e01cc004839708d60134031876f0f1a008c0194063890e48bc14e911503da079c010800f00e6002423580cf014607cc1b682e110d605bc1a4404d927a24e403a40158042003c039800908960e5c2368015011e01dc026957700661f9405a8f59219e1e4c0e0820527d23e842f6801a802b3a1c00880150bea02d200ac021001e3a1c008862900e60024225801500661e4c0f5801b1cfe01943dc80a30e3e03c41c280ed016e018c402940680cb07ac00d8021001e01cc00481b30042003c00a80331eb20704743879324f6019200ac461045e0e5c80c879b01724df4378871b024e00541e4404d8042003c039800908da01fc1cb80772aee02d405c95dd051e1d04884801b2b76028c0c0836d009901fe010800f00e600241cb80ad2ab210540d3800b016a023c2368d7103824c4403bc83f22fa01d673c81f308be028a039c2b7006601cc6e0800a80e7141c034d4ed011d015e038800108a21424005822900ae11f46eb806b011e006c3618477139220c4019806922fa24e4323879304ae0ff41c681d31119015e284800b00e211440008009081601cc028c00908da102c01987e50aca44dc155801a806f0804047802100e2062403a8051042a00dc1059052806f008401b405180ea023c05a8215012201e40108071031217d400884d32062015c02890bf210e3f340688f0280eb023c01080710312010c05a8075081600248e6847d00221f7c034957528aa1d5449e80772766080405a85fb00f202bc26994d50e22170c475967e80ef010c3ef80330c8600841008077257201f62fd85c3099a01e203bc47d0602006c23c87c302ae1dbcb504075811e00840388189040202d48188f8500964ae482981c50a5a002a039c44b1ba609fc05a82a7002101a60478033001601c403480b480d711fc1c084a7084e1e5a034c62d01e5016617b822280834ebc027401980b201a40178019009e140c034802f0032013c3c584bd03de199402086550bca183c07c824680b301a40178019009e1ebc1e2404180d200bc00c8041091e013a023c02f009d0106034802f00321954039804b00b2))) (q (q (ReplayFast.packedGroup 6 0x111400a808d08d200040568407071e03d2001c01d001200841b8800f002a02342348001015a00142038d9900050086004801d0032001400a808d08d2000405680b50852023c00080ad0bea03f4008401d801200540468005000202b4051836d005a002c00e848f0cb611a420381e9113621ac4408023016a0fb43b793fb0e5a0082011c89b10d6002400a808d000a000405680a306da00b4005801d091e196c23480e900434dfc959401d801200540468005000202b41b6802d0016005e0198013936e006405a400580e20014010800f001a004c00584592c2600cc7ac883f088210b473c8068802700846c1800e801b00040568015011a07040e181c7001608ec05a400580e2008400780090896003405a8005002a023400080ad0812374c8ef800a801b002400a808d000202b469c800d0042003c0048015011a00040568469113645f400c800b03860944080878b0026004400080ad0c02143403c40138f5e008415c800e801b00242258015011a000405680331e1e00640054005802a023400080ad0012102401987790c8600d2001c017011d0006002800d001e00041bf801a8003003400780050002000c8ef800b002601bc0474013844e0034007800500260e1419980a305c20054046800908d21154000836b000600740f98015011a22341ea8028803b0b8400a808d08d211543d78497113622742c2917d285220cc433934502023e846c880b5277a0ae46c78c050302031c39d8219024e0f32009c005001a003c00096130005003600180430fbe004a002c005001a000c009c0210026002c0998015011a00240388025071e101404794e102b20042009c133002a0234004802100e200941c78405011e53841d78011050a009a006c015011a001400484690006003c225800d00e2004c047801d0046002c018849d002a023444d889d22fa20cc9a28fa1016a06040434031801e007401b800d00e2000c00a808d0b0a00c405882db0dd2195c16982912b9e545401c8575022a046c0c5832280731cd4147813b2bba581c4e24031801e02c401b82d3001a01c42c280030cae0a44ae785710ade045408d8735051e00c409d8763074100de00780050012004c047801d0046002c00680710896005404684692a3a0054046829d0036112c2348fa11b220604063807b01460b840f9802980360054046917d10d650a49a283490202278c05a4023a3be000a00ec00323be0014009800b011e00340388009000602c4146801d00360db4022401d802a02340cb80a3096a45f49a280b526d657740ae4013803a0036002800908960054046846900060e3c202800d011e005c0518037125624c449b887f114a004c0f4801b091a37540058229111a0b7c8da803f0eaa1d7405a92bd0021005e00a808d01e25784231824501ce0042006c009044e005404680c1008900163438003802a0234019800d016a008c0078e5d128a229400b800501c2000a002c015011a0024010840f00e1000e019800d016a008c0028039002e006c2458015011a003c72e893d125a20cc04793e106a2129c03880a308860e3c068947b0c5a1edc008823f0766000a00bc033001a02d4011800500720054046800f1cba24f40478227009e00a400a808d113e1e4422d8016807300540469149001500a6011800f0086003405a8005011e18b422b8015011a00cc72e893d125a1edc3aa804f0946129401491f5014500a6419822708ea0b84068869b100208fc95280708047008c00680b5002a023401984751cba24f4419892d0052006ca7580e306a201c4053808f01460e3c113862d1e564664400809305fe002c11f83b3133500a60228015011a00cc00680b51cba2504437893d125a20cc011864308ea030c170845529da023c113862d1e564664400869b0e461c843aa838d07260e440388459079606040d5823f0022032c18280d30b220a7c65a83490e621a12011c033001a02d400a808d0012112c011801b0292028c10982e100e24e3437e8040804700cc00680b50c86005404687790012536c49e8023011e017401483850cd100a6019800d016a0024011808f0666028c02d82650015008e3218015011a1de4a6d893d125a00dc00ec06f00e1003600a808d006611d4006801b003a56a400582290c8e008c00487e5089600a4209835b00e20004051838f080a44dc01b892b126224e4446887f29b659c48da40379db637cc0084029801256a40058015011a023c3168281007a028c60d889b01b5008e019800d00360074ad4800b0c8e0054046847529d6038407194fb084e008c495917d12721f1439680552905008e047807123323b6c3aa8011018a03bc07b809e803b003400d8015011a00cc23a800f003a56a4005864700460024070847f1bae023c12b883f10660d3c96d80a2804700540468021273a072c038401d8202003c006801b006600540468019001600741b58137004201c4014847f1bae023c227946d0bb9007600c800b001e00540468475003a105c0118009093a008444d8071004a16e460d808f00a60042011c2df0032002c328800f0036038423f94831bae1cb439c808f2b4e00840e08071239a00ec008401d8016003c00d8015011a11d400e800901c211fc6eb808f004201c41c7844f069e18b427e80a2803b08a400a808d08ea0084038838f088a493c009400d8046) (ReplayFast.packedGroup 4 0x405680090016070c23982290006101c1c7801b01c211fc3ef80332b4e3d64396883f108222141f4947110010036006800301ca000400a808d015a002400581c308e608a40018005080e0e3cad38f590e5a20fc420888508a20fa4400829d0682388c00d400d800e000a004c0030012010c006800f095a028a004c0090fbe000a006c009000600bc0478227002a023400080ad000a101c0218db9001e1dbc0068dd50a36006a004c015011a00cc0028001002602b2001c005000202b400a808d0006006c008800f0012005c01989b71c5602d200bc003003600440078dd50013002c00b80050012111400080ad002a02347878032802f000c00d80050012111400a808d000202b420395191ba602d2008c003003600140048445002a02342348001015a38bc44d88810022002c787866b2b1a00ca008c001015a005404680050012005c0518373080e0bec047804308d21f9401586a10cb61d540088253016a01f402187e50cb600040568015011a0014004801701460dcc20382fb011e000c00d86a10022094c05a801f035e067406a85fb04ce503c04280790e22133429d40178006006c2458009000202b40028015011a11a400c80b5136e00cc32d8d990d42023c1418010800700140048015011a0004056801d0016000c00b401d800a)) (q (ReplayFast.packedGroup 1 0xc0038005001a028c00a808d000202b4004800b038611cc1148003080e0e3c007904320a620fc0fc927d067e00ca007c005001a028c2268015011a) (ReplayFast.packedGroup 0 0x14fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42233 : (runProg 6 (evenMask 217) (s42233,get4 s42233 0) p42233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h62 h64 h80 h84 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s42233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3340,(R (R (R Z7071 u16 16) u80 80) u92 92),(R u1 Z3 1)⟩,⟨Z565,Z4398,Z565,Z565⟩,⟨(R Z1411 u92 92),Z5221,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2257 44),Z6224,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R u65 Z127 65),Z3572,(R Z7396 u64 64),(R u65 Z127 65)⟩,⟨(R Z905 u20 20),Z4669,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),Z5525,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2500 49),Z6364,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z300,Z3820,(R (R Z7486 u16 16) u80 80),Z300⟩,⟨Z1107,Z4854,Z1107,Z1107⟩,⟨Z1822,(R (R Z5734 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R Z2651 u20 20) u56 56),Z6536,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,⟨Z1235,(R (R Z5017 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6050,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R Z3024 u60 60),(R (R Z6779 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3408,(R Z7136 u64 64),(R u65 Z23 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4466,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5258,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,Z6270,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z173 84),Z3617,(R (R Z7415 u16 16) u80 80),(R u84 Z173 84)⟩,⟨Z954,Z4733,Z954,Z954⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5568 u56 56) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3856,(R Z7538 u64 64),(R u103 Z336 103)⟩,⟨Z1136,Z4908,Z1136,Z1136⟩,⟨(R u44 Z1838 44),Z5842,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2743 62),Z6578,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z496,Z4149,Z496,Z496⟩,⟨(R u93 Z1299 93),Z5092,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,(R Z6100 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3080 124),(R Z6837 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z714,Z4515,Z714,Z714⟩,⟨(R u93 Z1499 93),Z5424,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3668,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z221 65)⟩,⟨(R u84 Z1018 84),Z4769,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1712,Z5610,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3884,(R Z7687 u64 64),Z365⟩,⟨Z1161,Z4936,Z1161,Z1161⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5970 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2833 103),Z6624,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨Z1350,(R (R Z5123 u56 56) u120 120),Z1350,Z1350⟩,⟨(R Z2185 u108 108),Z6138,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6917 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,Z7307,(R u1 Z90 1)⟩,⟨(R Z772 u80 80),Z4568,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6334 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z276,Z3763,(R (R Z7456 u16 16) u80 80),Z276⟩,⟨(R u29 Z1044 29),Z4819,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1785,Z5666,Z1785,Z1785⟩,⟨(R u49 Z2590 49),Z6486,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4021,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1196,Z4985,Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6012,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2975 124),Z6704,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z546,Z4316,Z546,Z546⟩,⟨Z1374,Z5172,Z1374,Z1374⟩,⟨Z2232,Z6180,Z2232,Z2232⟩,⟨Z3300,Z6956,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R (R Z7076 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z573,Z4418,Z573,Z573⟩,⟨Z1419,Z5230,Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z6238,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z139,Z3582,(R (R Z7401 u16 16) u80 80),Z139⟩,⟨(R u84 Z920 84),(R (R Z4678 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1592 93),Z5531,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z317,Z3824,Z7495,Z317⟩,⟨Z1114,Z4862,Z1114,Z1114⟩,⟨(R u44 Z1826 44),Z5742,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2662 124),Z6548,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z471,Z4095,Z471,Z471⟩,⟨(R u84 Z1244 84),Z5041,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2063 103),(R Z6060 u92 92),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3030 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3424,Z7174,(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4475,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5267,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6284,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z178,Z3632,(R (R Z7421 u16 16) u80 80),Z178⟩,⟨(R Z959 u20 20),Z4739,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1654 u92 92),Z5576,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2525 49),Z6418,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3868,(R (R Z7587 u64 64) u92 92),Z343⟩,⟨Z1143,Z4915,Z1143,Z1143⟩,⟨Z1850,(R (R Z5853 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u102 Z2779 102),Z6588,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z500,Z4171,Z500,Z500⟩,⟨Z1315,Z5103,Z1315,Z1315⟩,⟨(R u44 Z2151 44),(R (R Z6112 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6847 u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R Z7271 u64 64),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z4534,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z5433,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z249,Z3725,(R (R (R Z7440 u16 16) u80 80) u92 92),Z249⟩,⟨(R u84 Z1025 84),Z4774,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1736,Z5616,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6456,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3976,(R (R Z7722 u64 64) u92 92),(R Z374 u16 16)⟩,⟨Z1170,(R (R Z4962 u56 56) u120 120),Z1170,Z1170⟩,⟨(R u102 Z1964 102),Z5978,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2921 113),Z6658,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z4226,Z524,Z524⟩,⟨(R Z1355 u92 92),(R (R Z5134 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨Z3243,(R (R Z6933 u16 16) u80 80),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7314,(R u1 Z100 1)⟩,⟨Z830,Z4586,Z830,Z830⟩,⟨(R u29 Z1554 29),Z5489,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6341 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u102 Z283 102),Z3769,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u102 Z283 102)⟩,⟨(R u93 Z1076 93),Z4825,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5692,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z6494 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4033 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1200,Z4992,Z1200,Z1200⟩,⟨(R u103 Z2020 103),Z6020,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z2988 124),Z6719,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z551,Z4327,Z551,Z551⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R Z6190 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R (R Z7080 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u44 Z580 44),Z4430,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5242,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z6246,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z159,Z3593,(R (R Z7406 u16 16) u80 80),Z159⟩,⟨(R u84 Z924 84),(R (R Z4693 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1604,(R (R Z5538 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z6392,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3843,(R Z7512 u92 92),Z328⟩,⟨Z1122,(R (R Z4885 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1830,Z5769,Z1830,Z1830⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6558,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z478,(R (R Z4106 u56 56) u120 120),Z478,Z478⟩,⟨(R u29 Z1266 29),Z5050,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z6070,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R (R (R Z7191 u16 16) u80 80) u92 92),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4491,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6293 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3641,(R (R Z7425 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z970 84),Z4745,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5588,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z347,Z3876,(R Z7626 u64 64),Z347⟩,⟨Z1147,Z4922,Z1147,Z1147⟩,⟨Z1857,(R (R Z5894 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2805,(R Z6600 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z504,(R (R Z4175 u56 56) u120 120),Z504,Z504⟩,⟨Z1322,Z5109,Z1322,Z1322⟩,⟨Z2170,Z6120,Z2170,Z2170⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R (R Z7295 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),(R (R Z4539 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5439 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z261,Z3733,(R (R Z7444 u16 16) u80 80),Z261⟩,⟨(R u84 Z1034 84),Z4801,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u102 Z1751 102),(R (R Z5639 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2576 49),Z6464,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,Z3996,(R Z7767 u64 64),Z380⟩,⟨Z1179,Z4972,Z1179,Z1179⟩,⟨(R u102 Z1968 102),Z5990,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2939 113),Z6666,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z534,Z4231,Z534,Z534⟩,⟨(R Z1359 u92 92),Z5143,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2197 44),Z6162,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3255,(R (R Z6937 u16 16) u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,Z7320,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4651,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z287,Z3794,(R (R (R Z7467 u16 16) u64 64) u80 80),Z287⟩,⟨Z1091,Z4833,Z1091,Z1091⟩,⟨Z1800,(R (R Z5704 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z6502 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1209,Z5002,Z1209,Z1209⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6028 u64 64),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z3011,(R (R Z6733 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z557,Z4343,Z557,Z557⟩,⟨Z1400,Z5186,Z1400,Z1400⟩,⟨(R u44 Z2243 44),Z6200,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,(R Z7030 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,Z7085,(R u65 Z19 65)⟩,⟨Z593,Z4443,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6256,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3613,(R (R Z7411 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z929,Z4706,Z929,Z929⟩,⟨(R Z1628 u64 64),(R (R Z5547 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),(R Z6400 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z332,Z3850,(R Z7520 u92 92),Z332⟩,⟨Z1132,(R (R Z4900 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6566 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,⟨(R u93 Z1286 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,Z6809,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R (R Z7196 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),(R (R Z4499 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6300 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z189,Z3647,(R (R Z7431 u16 16) u80 80),Z189⟩,⟨Z980,Z4761,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5602,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6440,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3880,(R Z7651 u64 64),Z357⟩,⟨Z1154,Z4930,Z1154,Z1154⟩,⟨(R Z1866 u108 108),Z5960,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2829 103),Z6614,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z508,Z4202,Z508,Z508⟩,⟨Z1329,Z5117,Z1329,Z1329⟩,⟨Z2180,Z6130,Z2180,Z2180⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6889,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R (R Z7299 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z749 u16 16),Z4563,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1527 93),Z5449,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6326 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R (R Z7451 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4809 u56 56) u120 120),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u102 Z1756 102),(R (R Z5649 u56 56) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2586 49),Z6476,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z386,Z4008,(R Z7814 u64 64),Z386⟩,⟨Z1184,Z4978,Z1184,Z1184⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5998,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u62 Z2953 62),Z6690,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z542,(R (R Z4239 u56 56) u120 120),Z542,Z542⟩,⟨Z1365,Z5151,Z1365,Z1365⟩,⟨Z2209,(R (R Z6173 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3261,(R (R Z6943 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R Z7342 u64 64),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4657 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5514,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),Z6354,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3810,(R (R Z7481 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1099,Z4842,Z1099,Z1099⟩,⟨Z1818,(R (R Z5713 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2626,(R Z6520 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z4062,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1229,(R (R Z5008 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨Z3018,(R Z6763 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z561,Z4370,Z561,Z561⟩,⟨(R Z1407 u92 92),Z5210,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2249 44),Z6216,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3328,(R Z7067 u64 64),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R (R Z7072 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z567,Z4402,Z567,Z567⟩,⟨Z1412,Z5223,Z1412,Z1412⟩,⟨(R u44 Z2260 44),Z6228,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u65 Z128 65),Z3574,(R (R Z7398 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z906 u20 20),Z4671,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),Z5526,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z6366,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z302,Z3821,(R (R (R Z7487 u16 16) u64 64) u80 80),Z302⟩,⟨Z1108,(R (R Z4855 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u44 Z1823 44),Z5737,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6538,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,⟨(R u84 Z1238 84),Z5020,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6052,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 Z3026 124),(R (R Z6781 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7151 u64 64),(R u65 Z24 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4467,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6272,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3618,(R (R Z7418 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z955,Z4734,Z955,Z955⟩,⟨Z1641,Z5571,Z1641,Z1641⟩,⟨Z2522,Z6412,Z2522,Z2522⟩⟩,⟨⟨Z340,Z3857,(R Z7567 u92 92),Z340⟩,⟨Z1137,Z4909,Z1137,Z1137⟩,⟨Z1845,(R (R Z5843 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u62 Z2752 62),Z6580,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,⟨Z1304,Z5095,Z1304,Z1304⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨(R u124 Z3083 124),(R (R Z6838 u64 64) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R Z7204 u92 92),(R u1 Z43 1)⟩,⟨Z715,Z4516,Z715,Z715⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z232 65)⟩,⟨(R u84 Z1019 84),Z4770,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1733 u38 38),Z5611,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),(R Z6449 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3885,(R (R Z7696 u64 64) u92 92),Z366⟩,⟨Z1164,Z4953,Z1164,Z1164⟩,⟨(R u102 Z1961 102),(R (R Z5972 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2835 u120 120),(R Z6626 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z518,Z4211,Z518,Z518⟩,⟨Z1352,Z5126,Z1352,Z1352⟩,⟨(R Z2186 u108 108),Z6146,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6918,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R Z7309 u92 92),(R u1 Z91 1)⟩,⟨(R Z773 u80 80),(R (R Z4574 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),Z5466,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,(R (R Z6336 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u102 Z277 102),Z3764,(R (R Z7457 u16 16) u80 80),(R u102 Z277 102)⟩,⟨(R u29 Z1057 29),Z4820,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1786 u39 39),(R (R Z5668 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6488,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4023,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1197,Z4986,Z1197,Z1197⟩,⟨(R u103 Z2010 103),Z6014,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2976 124),(R Z6706 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z547,Z4318,Z547,Z547⟩,⟨Z1375,Z5173,Z1375,Z1375⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R Z6958 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R (R Z7077 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u44 Z574 44),Z4422,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1425,(R (R Z5231 u56 56) u120 120),Z1425,Z1425⟩,⟨(R (R u45 Z2312 45) u61 61),Z6240,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z141,Z3585,(R (R Z7402 u16 16) u80 80),Z141⟩,⟨(R u84 Z921 84),(R (R Z4679 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1593 93),Z5532,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z321,Z3825,(R Z7500 u64 64),Z321⟩,⟨Z1116,(R (R Z4864 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u44 Z1827 44),(R (R Z5743 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6552,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z472,Z4099,Z472,Z472⟩,⟨(R Z1251 u120 120),(R (R Z5043 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2065 103),Z6062,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3031 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,(R (R Z7188 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4476,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),Z5270,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),Z6288,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3633,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u84 Z181 84)⟩,⟨(R Z960 u20 20),Z4740,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5577 u56 56) u120 120),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2526 49),Z6420,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3873,(R Z7596 u64 64),(R u103 Z344 103)⟩,⟨Z1144,Z4916,Z1144,Z1144⟩,⟨Z1851,Z5856,Z1851,Z1851⟩,⟨(R (R Z2782 u120 120) u126 126),Z6590,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z501,Z4172,Z501,Z501⟩,⟨Z1316,Z5104,Z1316,Z1316⟩,⟨(R u44 Z2152 44),Z6114,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6855 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z7291 u64 64),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4536,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5436,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z255,Z3726,(R (R (R Z7441 u16 16) u80 80) u92 92),Z255⟩,⟨(R u84 Z1027 84),Z4777,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1737 u38 38),(R (R Z5634 u56 56) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2558 113),Z6458,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3983,(R Z7740 u64 64),(R Z377 u16 16)⟩,⟨Z1171,Z4965,Z1171,Z1171⟩,⟨(R u102 Z1965 102),Z5980,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2927 113),Z6660,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,Z4227,Z525,Z525⟩,⟨(R Z1356 u92 92),Z5137,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2191 44),Z6156,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3244,(R (R Z6934 u16 16) u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z7316,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4587,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),(R (R Z6342 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z284,Z3771,(R (R Z7462 u16 16) u80 80),Z284⟩,⟨(R u93 Z1077 93),Z4827,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),(R (R Z5694 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6496 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4034 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1201,Z4995,Z1201,Z1201⟩,⟨(R u103 Z2021 103),Z6024,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2992,Z6723,Z2992,Z2992⟩⟩,⟨⟨Z554,Z4330,Z554,Z554⟩,⟨Z1382,(R (R Z5179 u56 56) u120 120),Z1382,Z1382⟩,⟨(R Z2239 u108 108),(R Z6192 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R Z6981 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z15 1)⟩,⟨(R u44 Z581 44),Z4431,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1468 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6248,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3594,(R (R Z7408 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z925 84),(R (R Z4694 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,Z5544,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z3845,(R Z7513 u92 92),Z329⟩,⟨Z1124,Z4888,Z1124,Z1124⟩,⟨Z1831,(R (R Z5770 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2681,Z6560,Z2681,Z2681⟩⟩,⟨⟨Z483,(R (R Z4107 u56 56) u120 120),Z483,Z483⟩,⟨(R u29 Z1267 29),(R (R Z5053 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2096 45),Z6078,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3035 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R (R Z7192 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5297,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z185,Z3642,(R (R Z7426 u16 16) u80 80),Z185⟩,⟨(R u84 Z971 84),(R (R Z4747 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5592,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,Z3877,(R Z7631 u64 64),Z353⟩,⟨Z1148,Z4924,Z1148,Z1148⟩,⟨Z1860,Z5954,Z1860,Z1860⟩,⟨(R (R Z2810 u39 39) u56 56),Z6606,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z505,(R (R Z4176 u56 56) u120 120),Z505,Z505⟩,⟨Z1323,Z5110,Z1323,Z1323⟩,⟨Z2171,Z6122,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6880 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),Z4550,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5442,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z264,Z3735,(R (R Z7445 u16 16) u80 80),Z264⟩,⟨(R (R u84 Z1036 84) u92 92),Z4803,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1753,Z5642,Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z6470,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z382,Z3998,(R Z7775 u64 64),Z382⟩,⟨Z1180,Z4973,Z1180,Z1180⟩,⟨(R u102 Z1969 102),Z5992,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨Z536,Z4234,Z536,Z536⟩,⟨Z1360,(R (R Z5144 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u44 Z2198 44),Z6164,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3258,(R (R Z6938 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z113,Z3545,Z7323,Z113⟩,⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5498,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3797,(R (R Z7477 u16 16) u80 80),(R u102 Z288 102)⟩,⟨Z1095,(R (R Z4834 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5710,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R Z6504 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z429,Z4050,Z429,Z429⟩,⟨Z1215,Z5005,Z1215,Z1215⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6030,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z3012,Z6736,Z3012,Z3012⟩⟩,⟨⟨Z558,Z4350,Z558,Z558⟩,⟨Z1402,(R (R Z5189 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u44 Z2244 44),Z6202,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3324,(R Z7035 u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,Z7086,(R u65 Z20 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4447,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z5253,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6258,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3614,(R (R (R Z7412 u16 16) u80 80) u92 92),(R Z166 u20 20)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z5550,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6402,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3852,(R (R Z7521 u64 64) u92 92),(R u103 Z333 103)⟩,⟨Z1133,Z4904,Z1133,Z1133⟩,⟨(R u44 Z1835 44),(R (R Z5779 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2720 113),(R Z6568 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,⟨(R u93 Z1287 93),Z5072,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6094,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R Z6817 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R (R Z7198 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z694 u16 16),(R (R Z4500 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z5306,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R (R Z6301 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z194,Z3649,(R (R Z7432 u16 16) u80 80),Z194⟩,⟨Z981,Z4763,Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6442,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3881,(R Z7659 u64 64),Z359⟩,⟨Z1155,Z4931,Z1155,Z1155⟩,⟨(R Z1868 u108 108),Z5962,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2830 103),Z6616,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z509,Z4203,Z509,Z509⟩,⟨Z1330,Z5120,Z1330,Z1330⟩,⟨Z2182,Z6132,Z2182,Z2182⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6900 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R (R Z7301 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z750,Z4564,Z750,Z750⟩,⟨(R u93 Z1528 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z272 u38 38),Z3758,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z272 u38 38)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4812,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u102 Z1757 102),Z5656,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2587 49),Z6478,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z389,Z4010,(R Z7816 u64 64),Z389⟩,⟨Z1190,Z4980,Z1190,Z1190⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6000,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u62 Z2964 62),Z6692,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z543,Z4250,Z543,Z543⟩,⟨Z1368,Z5152,Z1368,Z1368⟩,⟨Z2229,(R (R Z6174 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3263,(R (R Z6944 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R Z7361 u64 64),(R u65 Z118 65)⟩,⟨Z883,(R (R Z4658 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1569 29),Z5516,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),(R Z6358 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3813,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u102 Z292 102)⟩,⟨Z1101,Z4844,Z1101,Z1101⟩,⟨Z1819,Z5716,Z1819,Z1819⟩,⟨Z2628,(R Z6524 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1230,Z5011,Z1230,Z1230⟩,⟨Z2048,(R (R Z6042 u16 16) u80 80),Z2048,Z2048⟩,⟨(R Z3020 u60 60),Z6766,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z562,Z4374,Z562,Z562⟩,⟨(R Z1408 u92 92),Z5211,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2251 44),Z6218,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3335,(R (R Z7068 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R (R Z7073 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z568,(R (R Z4405 u56 56) u120 120),Z568,Z568⟩,⟨Z1414,Z5224,Z1414,Z1414⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6230 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3575,(R (R Z7399 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z907 u20 20),Z4672,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z305,Z3822,(R (R (R Z7488 u16 16) u64 64) u80 80),Z305⟩,⟨Z1111,Z4858,Z1111,Z1111⟩,⟨Z1824,Z5738,Z1824,Z1824⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6540,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z465,Z4083,Z465,Z465⟩,⟨(R u84 Z1239 84),Z5037,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6054,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,(R Z7171 u64 64),(R u65 Z25 65)⟩,⟨Z618,Z4470,Z618,Z618⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6276,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z176,Z3619,(R (R Z7419 u16 16) u80 80),Z176⟩,⟨(R Z957 u20 20),Z4737,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1647,Z5572,Z1647,Z1647⟩,⟨(R u49 Z2523 49),Z6414,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3861,Z7576,(R u103 Z341 103)⟩,⟨Z1140,Z4911,Z1140,Z1140⟩,⟨Z1847,Z5846,Z1847,Z1847⟩,⟨(R (R Z2757 u38 38) u56 56),Z6584,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z498,Z4161,Z498,Z498⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨(R u44 Z2139 44),Z6108,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3089 124),Z6840,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R Z7237 u64 64),(R u1 Z44 1)⟩,⟨(R Z718 u80 80),Z4527,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z244 u101 101),Z3691,(R (R (R Z7438 u16 16) u80 80) u92 92),(R Z244 u101 101)⟩,⟨(R u84 Z1021 84),Z4771,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1734 u38 38),Z5612,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6452 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,Z3886,(R (R Z7704 u64 64) u92 92),Z369⟩,⟨Z1167,Z4956,Z1167,Z1167⟩,⟨(R u102 Z1962 102),Z5974,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2895 49),(R Z6628 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,Z4214,Z519,Z519⟩,⟨Z1353,Z5131,Z1353,Z1353⟩,⟨Z2187,Z6148,Z2187,Z2187⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6931 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7310,(R u1 Z92 1)⟩,⟨(R Z774 u80 80),(R (R Z4575 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5469 u56 56) u120 120),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2482 u108 108),(R (R Z6338 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z281,Z3765,(R (R Z7458 u16 16) u80 80),Z281⟩,⟨Z1065,Z4821,Z1065,Z1065⟩,⟨(R Z1787 u39 39),Z5688,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6490 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,⟨Z1198,(R (R Z4987 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u103 Z2012 103),Z6016,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z2986 124),(R Z6708 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z548,Z4322,Z548,Z548⟩,⟨Z1376,(R (R Z5174 u56 56) u120 120),Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z6184,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z6970 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R (R Z7078 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u44 Z575 44),Z4426,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5234,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6242,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z146,Z3589,(R (R Z7403 u16 16) u80 80),Z146⟩,⟨(R u84 Z922 84),Z4690,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),Z5535,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6388,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3830,Z7509,(R Z322 u39 39)⟩,⟨Z1117,Z4867,Z1117,Z1117⟩,⟨Z1828,Z5746,Z1828,Z1828⟩,⟨(R u124 Z2668 124),Z6554,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z475,Z4102,Z475,Z475⟩,⟨Z1254,Z5046,Z1254,Z1254⟩,⟨(R u102 Z2069 102),Z6066,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3032 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,(R (R Z7189 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4486,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),Z5271,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6290 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z182,Z3635,(R (R (R Z7423 u16 16) u80 80) u92 92),Z182⟩,⟨(R u84 Z967 84),Z4741,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1656 u80 80),Z5580,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2527 49),Z6426,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3874,(R Z7604 u64 64),(R u103 Z345 103)⟩,⟨Z1145,(R (R Z4917 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1854,(R (R Z5859 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2787,Z6592,Z2787,Z2787⟩⟩,⟨⟨Z502,(R (R Z4173 u56 56) u120 120),Z502,Z502⟩,⟨Z1317,Z5105,Z1317,Z1317⟩,⟨Z2156,Z6116,Z2156,Z2156⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6857,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R (R Z7293 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z722,(R (R Z4537 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1505 29),Z5437,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z258,Z3729,(R (R (R Z7442 u16 16) u80 80) u92 92),Z258⟩,⟨(R u84 Z1028 84),(R (R Z4780 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u102 Z1749 102),Z5637,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2574,Z6460,Z2574,Z2574⟩⟩,⟨⟨(R Z378 u16 16),Z3990,Z7742,(R Z378 u16 16)⟩,⟨Z1172,Z4968,Z1172,Z1172⟩,⟨(R u102 Z1966 102),(R Z5986 u92 92),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2933 113),Z6662,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z529,Z4229,Z529,Z529⟩,⟨(R Z1357 u92 92),Z5138,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2192 44),Z6158,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3246,(R (R (R Z6935 u16 16) u80 80) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3538,Z7318,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5493,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6344 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z285,Z3773,(R (R Z7464 u16 16) u80 80),Z285⟩,⟨(R u93 Z1082 93),Z4828,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),(R (R Z5698 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R Z6498 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4035 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1203,Z4997,Z1203,Z1203⟩,⟨(R u103 Z2022 103),(R Z6025 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2997 u126 126),Z6729,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z555,Z4331,Z555,Z555⟩,⟨Z1383,Z5182,Z1383,Z1383⟩,⟨(R Z2240 u108 108),Z6194,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3320,(R Z7008 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,Z7082,(R u1 Z16 1)⟩,⟨(R u44 Z585 44),Z4432,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1469 29),Z5246,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R Z6252 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z163,Z3595,(R (R Z7409 u16 16) u80 80),Z163⟩,⟨Z926,(R (R Z4695 u56 56) u120 120),Z926,Z926⟩,⟨Z1617,Z5545,Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3847,(R Z7516 u92 92),(R u103 Z330 103)⟩,⟨Z1125,(R (R Z4890 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u44 Z1832 44),Z5773,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,⟨Z1278,Z5063,Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z6080,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3037,(R Z6805 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,(R (R Z7193 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4496,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3644,(R (R Z7429 u16 16) u80 80),(R u84 Z186 84)⟩,⟨(R u84 Z972 84),Z4750,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3878,(R Z7641 u92 92),Z354⟩,⟨Z1149,Z4926,Z1149,Z1149⟩,⟨Z1863,Z5956,Z1863,Z1863⟩,⟨(R u103 Z2827 103),Z6608,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z506,Z4194,Z506,Z506⟩,⟨Z1327,(R (R Z5111 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2172,(R Z6126 u92 92),Z2172,Z2172⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6882 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R (R Z7297 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),Z4551,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5447,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z268,Z3739,(R (R Z7447 u16 16) u80 80),Z268⟩,⟨(R (R u84 Z1037 84) u92 92),Z4806,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1754,(R (R Z5643 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z6472,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z383,Z4002,(R Z7795 u64 64),Z383⟩,⟨Z1181,Z4974,Z1181,Z1181⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5994,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2946,Z6680,Z2946,Z2946⟩⟩,⟨⟨Z539,(R (R Z4237 u56 56) u120 120),Z539,Z539⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨(R u44 Z2199 44),(R Z6166 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3259,(R (R Z6940 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R Z7332 u92 92),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4654,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3799,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u102 Z289 102)⟩,⟨Z1096,Z4837,Z1096,Z1096⟩,⟨(R u103 Z1809 103),Z5711,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z6512 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5006,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6034,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z3016,(R Z6747 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z559,(R (R Z4354 u56 56) u120 120),Z559,Z559⟩,⟨Z1403,Z5208,Z1403,Z1403⟩,⟨(R u44 Z2246 44),Z6204,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3325,(R (R Z7038 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R Z7094 u64 64),(R u65 Z21 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4450,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1475 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z6260,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3615,(R (R Z7413 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z936,(R (R Z4718 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1630 u16 16) u64 64),Z5566,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6404,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z334,Z3854,(R Z7530 u64 64),Z334⟩,⟨Z1134,Z4906,Z1134,Z1134⟩,⟨(R u44 Z1836 44),(R (R Z5785 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2731 u101 101),Z6570,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z492,Z4142,Z492,Z492⟩,⟨(R u93 Z1292 93),Z5088,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6096,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3051,Z6821,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7199 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z695 u16 16),Z4511,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z988,(R (R Z4764 u56 56) u120 120),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5604 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6444,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3882,(R Z7666 u64 64),Z360⟩,⟨Z1158,Z4932,Z1158,Z1158⟩,⟨(R Z1869 u108 108),Z5968,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2831,Z6618,Z2831,Z2831⟩⟩,⟨⟨Z510,Z4206,Z510,Z510⟩,⟨Z1341,Z5121,Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z6134,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3211,(R (R Z6902 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R (R Z7305 u16 16) u80 80),Z88⟩,⟨Z768,Z4566,Z768,Z768⟩,⟨(R u93 Z1529 93),Z5457,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R (R Z6330 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z273 u38 38),Z3759,(R (R Z7453 u16 16) u80 80),(R Z273 u38 38)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4814,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1762,Z5658,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6482,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z391,Z4011,Z391,Z391⟩,⟨Z1193,Z4981,Z1193,Z1193⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6006,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u62 Z2965 62),Z6696,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z544,Z4251,Z544,Z544⟩,⟨Z1369,(R (R Z5153 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2230,(R (R Z6176 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 Z3296 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R Z7369 u64 64),(R u65 Z125 65)⟩,⟨Z900,(R (R Z4659 u56 56) u120 120),Z900,Z900⟩,⟨(R u93 Z1580 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),(R Z6360 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3814,(R (R Z7484 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1102,(R (R Z4845 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u44 Z1820 44),Z5732,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6528 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1232 84),Z5014,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z6044 u16 16) u80 80),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R Z3022 u60 60),Z6770,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z563,Z4378,Z563,Z563⟩,⟨(R Z1409 u92 92),Z5216,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2253 44),Z6220,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3337,(R (R Z7069 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R (R Z7074 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u44 Z569 44),(R (R Z4406 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1416,Z5228,Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3581,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z130 65)⟩,⟨Z908,(R (R Z4677 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1591 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6378,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3823,Z7492,Z308⟩,⟨Z1113,Z4861,Z1113,Z1113⟩,⟨Z1825,(R (R Z5739 u56 56) u120 120),Z1825,Z1825⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6546,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z466,Z4094,Z466,Z466⟩,⟨Z1241,(R (R Z5038 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u103 Z2061 103),(R Z6058 u92 92),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3029 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3422,(R (R Z7173 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4474,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6280,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3620,(R (R Z7420 u16 16) u80 80),(R u84 Z177 84)⟩,⟨(R Z958 u20 20),Z4738,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5573 u56 56) u120 120),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3866,(R Z7577 u64 64),(R u103 Z342 103)⟩,⟨Z1142,Z4914,Z1142,Z1142⟩,⟨Z1848,(R (R Z5849 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u102 Z2770 102),Z6586,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z499,Z4162,Z499,Z499⟩,⟨Z1309,(R (R Z5098 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u44 Z2150 44),(R (R Z6110 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6842,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z7264 u64 64),(R u1 Z45 1)⟩,⟨(R Z719 u80 80),Z4531,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5431,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3710,(R (R (R Z7439 u16 16) u80 80) u92 92),Z247⟩,⟨(R u84 Z1022 84),Z4773,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1735 u38 38),(R (R Z5613 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2556 113),Z6454,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,(R (R Z3959 u56 56) u120 120),(R (R Z7711 u64 64) u92 92),Z372⟩,⟨Z1169,Z4961,Z1169,Z1169⟩,⟨(R u102 Z1963 102),Z5976,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2908 49),Z6656,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z522,Z4215,Z522,Z522⟩,⟨(R Z1354 u92 92),Z5133,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2188 u108 108),Z6150,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3242,(R (R Z6932 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,Z7311,(R u1 Z99 1)⟩,⟨Z776,(R (R Z4576 u56 56) u120 120),Z776,Z776⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6340 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u102 Z282 102),Z3767,(R (R Z7459 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R u93 Z1070 93),(R (R Z4822 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),(R (R Z5689 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6492 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4030,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1199,Z4991,Z1199,Z1199⟩,⟨(R u103 Z2013 103),Z6018,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2987 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z550,Z4326,Z550,Z550⟩,⟨Z1380,Z5177,Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z6188,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,Z6974,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R (R Z7079 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z579,Z4427,Z579,Z579⟩,⟨(R (R Z1438 u20 20) u60 60),Z5237,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6244,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z148,Z3591,(R (R Z7405 u16 16) u80 80),Z148⟩,⟨(R u84 Z923 84),Z4691,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),Z5537,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z6390,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3842,(R Z7511 u64 64),(R Z323 u39 39)⟩,⟨Z1119,Z4884,Z1119,Z1119⟩,⟨(R u44 Z1829 44),(R (R Z5749 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6556,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z476,(R (R Z4105 u56 56) u120 120),Z476,Z476⟩,⟨(R u29 Z1255 29),(R (R Z5047 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u124 Z3033 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R (R Z7190 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4487,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z6292 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3639,(R (R Z7424 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R u84 Z968 84),Z4744,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5583 u56 56) u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3875,(R Z7611 u64 64),(R u103 Z346 103)⟩,⟨Z1146,Z4920,Z1146,Z1146⟩,⟨Z1856,(R (R Z5865 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2802,Z6596,Z2802,Z2802⟩⟩,⟨⟨Z503,(R (R Z4174 u56 56) u120 120),Z503,Z503⟩,⟨Z1321,Z5108,Z1321,Z1321⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6862 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R (R Z7294 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z724,(R (R Z4538 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1506 29),Z5438,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z259,Z3730,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z259⟩,⟨(R u84 Z1031 84),Z4800,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u102 Z1750 102),Z5638,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2575,Z6462,Z2575,Z2575⟩⟩,⟨⟨(R Z379 u16 16),Z3994,(R Z7747 u64 64),(R Z379 u16 16)⟩,⟨Z1173,Z4969,Z1173,Z1173⟩,⟨(R u102 Z1967 102),(R Z5988 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2934 113),Z6664,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4230,Z531,Z531⟩,⟨Z1358,Z5141,Z1358,Z1358⟩,⟨(R u44 Z2193 44),Z6160,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3247,(R (R Z6936 u16 16) u80 80),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R Z7319 u64 64),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4650,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5494,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u102 Z286 102),Z3793,(R (R Z7466 u16 16) u80 80),(R u102 Z286 102)⟩,⟨(R u93 Z1083 93),Z4831,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1798 103),Z5701,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R Z6500 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4036 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1204,(R (R Z4998 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z6026 u64 64),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2999,(R Z6730 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z556,Z4332,Z556,Z556⟩,⟨Z1386,(R (R Z5183 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2241,Z6198,Z2241,Z2241⟩,⟨Z3321,(R Z7015 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R Z7084 u92 92),(R u1 Z18 1)⟩,⟨(R Z586 u16 16),Z4442,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1470 29),Z5248,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6254,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3596,(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z164 u20 20)⟩,⟨Z927,(R (R Z4696 u56 56) u120 120),Z927,Z927⟩,⟨(R Z1627 u16 16),Z5546,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R Z6398 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z331,Z3848,(R Z7518 u92 92),Z331⟩,⟨Z1127,(R (R Z4894 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u44 Z1833 44),(R (R Z5775 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2693 49),Z6564,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z488,Z4119,Z488,Z488⟩,⟨(R u93 Z1281 93),Z5068,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6082,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3038,(R Z6807 u92 92),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R (R Z7194 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z671,(R (R Z4498 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1494 93),Z5302,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3645,(R (R Z7430 u16 16) u80 80),(R u84 Z187 84)⟩,⟨Z979,Z4758,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5601,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6438,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3879,(R (R Z7642 u64 64) u92 92),Z356⟩,⟨Z1151,Z4927,Z1151,Z1151⟩,⟨(R Z1865 u108 108),Z5958,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2828,Z6612,Z2828,Z2828⟩⟩,⟨⟨Z507,Z4198,Z507,Z507⟩,⟨Z1328,Z5114,Z1328,Z1328⟩,⟨Z2179,(R Z6128 u92 92),Z2179,Z2179⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6886 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z7298 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),Z4562,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5448,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6325 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z269 u38 38),Z3741,(R (R Z7450 u16 16) u80 80),(R Z269 u38 38)⟩,⟨(R u84 Z1038 84),Z4808,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u102 Z1755 102),Z5646,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2579 49),Z6474,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z385,Z4006,(R Z7807 u64 64),Z385⟩,⟨Z1183,(R (R Z4975 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5996,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u62 Z2952 62),(R Z6688 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z541,(R (R Z4238 u56 56) u120 120),Z541,Z541⟩,⟨Z1363,Z5150,Z1363,Z1363⟩,⟨Z2205,(R Z6168 u64 64),Z2205,Z2205⟩,⟨Z3260,(R (R Z6941 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,Z7341,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4656,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6352,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z290,Z3800,(R (R Z7480 u16 16) u80 80),Z290⟩,⟨Z1098,Z4839,Z1098,Z1098⟩,⟨Z1815,Z5712,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z6516 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1228 84),Z5007,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6036,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z3017,(R (R Z6749 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z560,(R (R Z4356 u56 56) u120 120),Z560,Z560⟩,⟨Z1406,Z5209,Z1406,Z1406⟩,⟨(R u44 Z2247 44),Z6210,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3326,(R (R Z7053 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,Z7110,(R u65 Z22 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z4454 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1477 29),Z5257,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6262,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩⟩,⟨⟨Z172,Z3616,(R (R Z7414 u16 16) u80 80),Z172⟩,⟨Z953,(R (R Z4719 u56 56) u120 120),Z953,Z953⟩,⟨(R (R Z1631 u16 16) u64 64),Z5567,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6408 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3855,Z7533,(R u103 Z335 103)⟩,⟨Z1135,Z4907,Z1135,Z1135⟩,⟨Z1837,(R (R Z5839 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2734,Z6572,Z2734,Z2734⟩⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,⟨(R u93 Z1293 93),Z5091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R Z6098 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3079 124),(R Z6828 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R (R Z7200 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z696,Z4514,Z696,Z696⟩,⟨(R u93 Z1498 93),Z5418,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3661,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u1 Z207 1)⟩,⟨(R u84 Z1016 84),Z4767,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5607,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6446 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z3883,(R Z7686 u64 64),Z363⟩,⟨Z1160,(R (R Z4933 u56 56) u120 120),Z1160,Z1160⟩,⟨(R Z1870 u108 108),(R (R Z5969 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2832 103),Z6620,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z511,Z4207,Z511,Z511⟩,⟨Z1343,Z5122,Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z6136,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6916 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R Z771 u80 80),Z4567,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 Z2440 44),(R (R Z6332 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z275,Z3762,(R (R Z7455 u16 16) u80 80),Z275⟩,⟨Z1042,Z4816,Z1042,Z1042⟩,⟨Z1765,(R (R Z5659 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6484,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z398,Z4012,Z398,Z398⟩,⟨Z1195,Z4984,Z1195,Z1195⟩,⟨(R u103 Z2008 103),Z6008,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2970 u60 60),(R Z6700 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z545,Z4314,Z545,Z545⟩,⟨Z1370,Z5156,Z1370,Z1370⟩,⟨Z2231,Z6178,Z2231,Z2231⟩,⟨(R u124 Z3297 124),(R Z6948 u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R Z7376 u64 64),(R u65 Z126 65)⟩,⟨(R Z904 u20 20),(R (R Z4660 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),Z5522,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2499 49),Z6362,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z294,Z3818,(R (R (R Z7485 u16 16) u64 64) u80 80),Z294⟩,⟨Z1105,Z4852,Z1105,Z1105⟩,⟨Z1821,Z5733,Z1821,Z1821⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6534,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,⟨(R u84 Z1233 84),Z5016,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6046,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R Z3023 u60 60),(R Z6778 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z564,Z4382,Z564,Z564⟩,⟨(R Z1410 u92 92),(R (R Z5218 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2255 44),Z6222,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,(R (R Z7070 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42233 ok42233)
