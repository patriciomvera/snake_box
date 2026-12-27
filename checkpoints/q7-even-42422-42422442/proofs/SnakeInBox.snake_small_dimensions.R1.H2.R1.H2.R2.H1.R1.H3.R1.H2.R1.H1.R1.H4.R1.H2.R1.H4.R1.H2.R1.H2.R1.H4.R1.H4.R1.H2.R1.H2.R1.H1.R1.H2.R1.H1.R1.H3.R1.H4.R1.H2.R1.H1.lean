import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s33167 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 1098987168514752544) (lf 57349)) (node (lf 128104447402149) (lf 1080973872671359048) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 864786791604420654) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 16845832248) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111941) (lf 3506545) (lf 8560262118987189125158) (lf 110512261111941)) (node (lf 29140480991253) (lf 6715389545532692463640) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 963869284625989684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 1130538762373087342) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237015) (lf 900812289282998307) (lf 9076734934150581715000) (lf 1237015)) (node (lf 3825639449) (lf 83571205849112) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 918844283468480584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 14765490316) (lf 98966985883700) (lf 14765490316) (lf 14765490316)) (node (lf 1581247) (lf 783720898799976492) (lf 1581247) (lf 1581247)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 141303352131776) (lf 8707800029585975410702) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 140753326932000) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 112161125793868) (lf 7181033515) (lf 7181033515)) (node (lf 119311039013063) (lf 963865983540903982) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167751181) (lf 3539325) (lf 129755526299716) (lf 5167751181)) (node (lf 6936804533563976614036) (lf 783709903683698712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412365) (lf 900819989354315830) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218401956012) (lf 6124994647185017716744) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 1153035866970128452) (lf 12282159239)) (node (lf 864792845495992488) (lf 7084333443002902364200) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571270) (lf 1080976068271784012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443539636) (lf 9002947931467330224136) (lf 16443539636) (lf 16443539636))) (node (node (lf 1400995) (lf 864791188510081078) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 7896026213243641315372) (lf 140750441922748) (lf 140750441922748)) (node (lf 1826911) (lf 936830091722448916) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 7674737328758622568468) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 129753378816036) (lf 13221601413)) (node (lf 130303739076749) (lf 123151745450051) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 8264961099116549947444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1130517868967493702) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940877) (lf 819738699561877528) (lf 130855843250256) (lf 5435940877)) (node (lf 93696104730989123407757334) (lf 7379517368183718068248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7584096337) (lf 963870384137617462) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 140746615422984) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48930482233365) (lf 1008913530458210348) (lf 8560262136579375169606) (lf 48930482233365)) (node (lf 1548467) (lf 864783492666884136) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 1080981565829988430) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805122822326) (lf 9395503116) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 918828887621337132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600452128) (lf 137999849668640) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260711) (lf 9076897045045469675542) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 114360350015526) (lf 13355786375)) (node (lf 1071961176664260774) (lf 123158389555296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947140) (lf 918833285667848244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404841) (lf 1130531064315183192) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 1008895936929988632) (lf 17181802604) (lf 12013707411)) (node (lf 1515577) (lf 900803493592891416) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 963875879145553984) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 107761266884616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007063) (lf 1008913530592428078) (lf 9003074071839315427408) (lf 119309428007063)) (node (lf 8389107757) (lf 918826691282436136) (lf 8389107757) (lf 8389107757)) (node (lf 123159866687640) (lf 138005084799003) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056427) (lf 9529720846) (lf 2056427) (lf 2056427))) (node (node (lf 8486285992611741450374) (lf 1080971125838446656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 7084360467899201519662) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990885) (lf 16845668388) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 16509747232) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1044949469739221024) (lf 1204357)) (node (lf 101716168319113) (lf 109959484866627) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 864786794288775214) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 14496235547) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812293645844612) (lf 3375481) (lf 107764488110136) (lf 900812293645844612)) (node (lf 64324987297813) (lf 774702704026288152) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806791) (lf 7379562420672666271798) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 140753863868443) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893331) (lf 918841537642201128) (lf 1153055657374416952) (lf 10268893331)) (node (lf 3825541145) (lf 8265105198911463276568) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1080973869248528456) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415221) (lf 9002893888271801679880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14899396750) (lf 98961684193332) (lf 14899396750) (lf 14899396750)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1130517865075179532) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 9076770939857856561166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 140753998102560) (lf 4630585349)) (node (lf 11745452171) (lf 5637783619) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 1008901980485746734) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 140754334187576) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472325) (lf 3441023) (lf 17181474884) (lf 13758472325)) (node (lf 9002857884217955877012) (lf 783709906368053272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843434569) (lf 8265060179407863906358) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 9002686722688942260232) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 864785697394393132) (lf 9003056050843736145988) (lf 1253401)) (node (lf 864792845361676440) (lf 7084360464600666636328) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076798002144061472918) (lf 1080976068271833164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974935) (lf 9002983960264349253640) (lf 974935) (lf 974935))) (node (node (lf 88255274378863047984037892) (lf 918841538581725238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 1130537656821645332) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 10066591766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3490139) (lf 17181212708) (lf 1105927)) (node (lf 1062952877763674252) (lf 10939760724) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 864790089736650804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214699017) (lf 878307490654584856) (lf 127557845188696) (lf 2214699017)) (node (lf 105015777091751) (lf 7896026202248525037592) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 900825483825446976) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 7305649318299359805448) (lf 1974385) (lf 1974385))) (node (node (lf 48930482233353) (lf 94568939749420) (lf 1153049061244076102) (lf 48930482233353)) (node (lf 1564843) (lf 7527172394363048755240) (lf 1564843) (lf 1564843)) (node (lf 5973385241) (lf 131949717749838) (lf 5973385241) (lf 5973385241)) (node (lf 7986913337) (lf 1062926485121400844) (lf 7986913337) (lf 7986913337))) (node (node (lf 88859811084653856798556166) (lf 105558351306816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 94563637772332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490649) (lf 107756703186971) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 140748494503968) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 17181229094) (lf 11208417415)) (node (lf 1466419) (lf 6641584554839210524696) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 918833288352202804) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 1108004263508508699) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 945853788350218387) (lf 1080971123154092056) (lf 17181868148) (lf 945853788350218387)) (node (lf 3825655861) (lf 8855337958876459368472) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 963875879145603136) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347153) (lf 127552476479496) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 119309428007049) (lf 107214061666350) (lf 9076897076931306881104) (lf 119309428007049)) (node (lf 12685058221) (lf 963862685006069800) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 16845438984) (lf 778333) (lf 778333)) (node (lf 1711436585126035516) (lf 91268994875406) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 31338833174565) (lf 918844280247222339) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 7896017207143898185774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 140754334023716) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 936849882931986464) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1107999865461932064) (lf 1204359)) (node (lf 828755251310133384) (lf 112155823800387) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852041) (lf 900815591307804718) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 16846274670) (lf 15906709733) (lf 15906709733))) (node (node (lf 80396297311661228071944203) (lf 3187075) (lf 127555697705016) (lf 80396297311661228071944203)) (node (lf 101716973740181) (lf 8855211858086892765208) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028197523471) (lf 7896071254737473241142) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 6789032397843495747592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282175639) (lf 963877533915988008) (lf 9002902928456405270596) (lf 12282175639)) (node (lf 106115288719529) (lf 1008889887736987672) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610110881991) (lf 109959484964936) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 7969885227341442498568) (lf 7852564533) (lf 7852564533))) (node (node (lf 4362346521) (lf 1008905283517022260) (lf 4362346521) (lf 4362346521)) (node (lf 1441187619047702560) (lf 810742496564248620) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321741) (lf 140754333827084) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1153056754067488782) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 59926403964965) (lf 123151745400899) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 963865986091106350) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 972885277557686299) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 756694357796782104) (lf 129755660517446) (lf 1171471)) (node (lf 31339772698647) (lf 7527082313574408159256) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965263) (lf 963870381587415094) (lf 7583965263) (lf 7583965263)) (node (lf 7449960495) (lf 828737101985218568) (lf 7449960495) (lf 7449960495))) (node (node (lf 48929945346069) (lf 918828892922937388) (lf 1153052359644790852) (lf 48929945346069)) (node (lf 499739) (lf 8264952085320225423400) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 963882478765523020) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896951) (lf 1153049057083326472) (lf 7986896951) (lf 7986896951))) (node (node (lf 95119098552453) (lf 963877534855512118) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 16845553686) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 108861718052886) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 1153030367264423972) (lf 2617368583)) (node (lf 61026049810471) (lf 1008923977362178134) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 8855301945472603127860) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 140754334302278) (lf 1908841) (lf 1908841))) (node (node (lf 1224996691770441736) (lf 918841536568459288) (lf 135254426697816) (lf 1224996691770441736)) (node (lf 135802102669463) (lf 7379562404179991855128) (lf 135802102669463) (lf 135802102669463)) (node (lf 131956429430988) (lf 900825486912454720) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722695761) (lf 91268592222216) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84628054252196339615170568) (lf 864786796906020910) (lf 1153055658313941062) (lf 84628054252196339615170568)) (node (lf 2056363) (lf 8265042157312772997160) (lf 2056363) (lf 2056363)) (node (lf 5973286937) (lf 1080987063388209236) (lf 5973286937) (lf 5973286937)) (node (lf 7852597337) (lf 114358605185036) (lf 7852597337) (lf 7852597337))) (node (node (lf 127005338443943) (lf 105558753960000) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 1008900880974118956) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474257) (lf 138003205521440) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375413) (lf 13153894432) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1677795333) (lf 3244397) (lf 1153022670817132582) (lf 1677795333)) (node (lf 12282405043) (lf 7527028270378879615000) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301381) (lf 1080962874132250676) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110232232) (lf 1130534363923857512) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10268876947) (lf 774711505823563816) (lf 9002893914660080746552) (lf 10268876947)) (node (lf 31339772715033) (lf 7896125281440327368728) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974708232082422267924) (lf 8855401031261475225664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011597586640) (lf 135249057988616) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 972878684850667656) (lf 864790088998453300) (lf 9076897081329353392216) (lf 972878684850667656)) (node (lf 4362592311) (lf 8265105207707556298792) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 891787497707888648) (lf 778323) (lf 778323)) (node (lf 210014640521278) (lf 118756785979406) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 57728185999399) (lf 109964249645128) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 7527091332868290822190) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 1130512369261789222) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 936856480001851424) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1108004263508508704) (lf 1335435)) (node (lf 1044936279962468488) (lf 1008918473160097859) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455614661) (lf 8265060175009817395246) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 1130511270958104632) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3416479) (lf 108864805060676) (lf 11476787339)) (node (lf 101716973625493) (lf 7084333434206809341976) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929432590) (lf 900819986669961270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057627309) (lf 81372987424776) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782161559) (lf 1080971124227833896) (lf 8707800059272789360708) (lf 118209782161559)) (node (lf 106115288703129) (lf 7084324435803647606824) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 1080973870054113352) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615604) (lf 7969930263337716285448) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 303139) (lf 98966986260532) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 810742499248603180) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389369933) (lf 1130493676355878932) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 114359142055956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 108862657576996) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 8322138179) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668971721) (lf 7379517383576880857140) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 1130534361507938372) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 17181491270) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 8264952076524132401176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965261) (lf 963870381587464246) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 972852292208558088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 107213927120940) (lf 7969930297422576746566) (lf 31337759301641)) (node (lf 417835) (lf 7527091329569755938856) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 117653516222542) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259798) (lf 1153055654153191432) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 125906229502117) (lf 100066497888310) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 900814489111822380) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1130537656955863062) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 7305793441184017317910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 1153055656032239652) (lf 4765048839)) (node (lf 96218744414351) (lf 1080987066810892384) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 8265042163909842763828) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161833) (lf 1130537660848177232) (lf 7584161833) (lf 7584161833))) (node (node (lf 1225023081257467912) (lf 83568521404440) (lf 135255500439656) (lf 1225023081257467912)) (node (lf 9076653869361651925142) (lf 7896071238244798824472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 7969741112153366380552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462613) (lf 900827139535339566) (lf 9076770976141740277840) (lf 101715094462613)) (node (lf 4362575917) (lf 918826688598081576) (lf 4362575917) (lf 4362575917)) (node (lf 119311441666201) (lf 1008923972597448790) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693418338862694456) (lf 7674674273965792755724) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 127005875364007) (lf 1008911880586788928) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 963864886579478572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942032) (lf 138005219033120) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408183) (lf 15570108448) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 7969930279830390702118) (lf 79791760605869319544422404)) (node (lf 16308953267) (lf 8264898033328603856920) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 1080962874132299828) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 1130534364192292972) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147957909) (lf 878300894658461736) (lf 7969930289725995352120) (lf 12147957909)) (node (lf 35737953542169) (lf 83568521494552) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 1080969472007602240) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 7674674271766769500168) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832607373) (lf 900827139937992756) (lf 1153055660595642472) (lf 14832607373)) (node (lf 516151) (lf 6641611587432091074604) (lf 516151) (lf 516151)) (node (lf 1827037) (lf 1130522262853320712) (lf 1827037) (lf 1827037)) (node (lf 17248944352) (lf 1153022669206519822) (lf 17248944352) (lf 17248944352))) (node (node (lf 57727112224777) (lf 963880277192015939) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 819750798014988334) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1130534359494672422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 140750642249760) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1107994367903711264) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 1080973869248479299) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 7896071250339426730030) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 16845930564) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 3539313) (lf 9076770953051996094502) (lf 110512261243017)) (node (lf 31339638464533) (lf 7084324427007554584600) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 8855446060660679245876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722712109) (lf 140754334629998) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 47832447000599) (lf 900827139132686376) (lf 1153035866164822072) (lf 47832447000599)) (node (lf 35737953443865) (lf 963853888913047576) (lf 35737953443865) (lf 35737953443865)) (node (lf 103366625961301253300994070) (lf 109956800561224) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566579) (lf 7674728314962298044424) (lf 8389566579) (lf 8389566579))) (node (node (lf 120958896734348) (lf 98961281540148) (lf 120958896734348) (lf 120958896734348)) (node (lf 12819292335) (lf 7895990184446622285868) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 1130538755527983112) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 8781587005880947834894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3178833) (lf 1108016358136594464) (lf 872488965)) (node (lf 11745468587) (lf 112158508154947) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 1008901980485697582) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 1130534360702631992) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988683) (lf 3359103) (lf 130855037943876) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 7895990173451506008088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843434573) (lf 918834384776822838) (lf 62127843434573) (lf 62127843434573)) (node (lf 1067481769849749676) (lf 7231799291609604079624) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14429642887) (lf 810742495423397932) (lf 8560262135479863541828) (lf 14429642887)) (node (lf 864792845495992472) (lf 7379481348182792060968) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8191327264458147414166) (lf 112158508171340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 9076734907762302648328) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 878307492667850806) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 8264961094718503436332) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338135) (lf 1130522263658627092) (lf 6510338135) (lf 6510338135)) (node (lf 3457297) (lf 9076770943156391444500) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 130852890460196) (lf 11074183301)) (node (lf 846771849111306380) (lf 123158389325908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 819754096549871668) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 972886377069330459) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214715401) (lf 878301993096364056) (lf 134154378182736) (lf 2214715401)) (node (lf 93696104730988573316399126) (lf 7527091320773662916632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 101553901350691461298487368) (lf 8855446061760190873654) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957436268718) (lf 6125057697579801018376) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 31337759285257) (lf 1080958479508570156) (lf 9002983994349209714758) (lf 31337759285257)) (node (lf 1548459) (lf 864783493069537320) (lf 1548459) (lf 1548459)) (node (lf 6510288981) (lf 117656066375758) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 828739301008474124) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 918839882200670272) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7896125292435443646508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738332016672) (lf 262171) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309863) (lf 747687700647411744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 118758396592166) (lf 10134610055)) (node (lf 1071952929991475342) (lf 131952335093872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344237589254090412032012) (lf 7896125296833490157620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108608430249) (lf 1130533263338471512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161191059) (lf 1008889885857701912) (lf 135255903092846) (lf 14161191059)) (node (lf 35737953558581) (lf 900803493995544600) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 1008911876090347584) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363537) (lf 108860778528776) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094446217) (lf 1080959575597277230) (lf 1153051260938453072) (lf 101715094446217)) (node (lf 12953559221) (lf 963862685006020648) (lf 12953559221) (lf 12953559221)) (node (lf 119311374549144) (lf 137997836353544) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436585663037532) (lf 891790796242812942) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8486322021408760414342) (lf 105564056027200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789314) (lf 7527082325669036064814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876163) (lf 1130504672546062372) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 2097184) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1062963868517138464) (lf 1335429)) (node (lf 128105521160357) (lf 109964250021960) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 900815588220796974) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 16846094424) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 108863999754296) (lf 7379454317793297612932)) (node (lf 93091568025198314593337380) (lf 774702704428941336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523106831) (lf 7527136373262611120182) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792429613) (lf 140754334679156) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615582834835) (lf 107213658636328) (lf 7674737355146901635140) (lf 100615582834835)) (node (lf 106115288719541) (lf 8855401009271242670104) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 109959484915784) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 9076680864566774104072) (lf 8389566565) (lf 8389566565))) (node (node (lf 14899724438) (lf 107214463991860) (lf 14899724438) (lf 14899724438)) (node (lf 11806208975238779568160) (lf 7379508371979579588652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1126021967398977738) (lf 1130533258238197772) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3416479) (lf 1153040261392826382) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 91270471270436) (lf 2483134469)) (node (lf 15772016811) (lf 13086916686) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 95665833803822) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 891820483057057819) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3473791) (lf 114362497499206) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 6715425574329711493144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465225) (lf 8855355989767643299894) (lf 5436465225) (lf 5436465225)) (node (lf 7584211023) (lf 738665108095631368) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143619768341) (lf 864785690951942188) (lf 9076843027138708570180) (lf 18143619768341)) (node (lf 516157) (lf 7379508369780556333096) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 112158508220492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974903) (lf 9076770936559321677832) (lf 974903) (lf 974903))) (node (node (lf 88255274414891845003001860) (lf 107214598160438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 864785691690139692) (lf 614467) (lf 614467)) (node (lf 778327) (lf 140754333892628) (lf 778327) (lf 778327)) (node (lf 3162391) (lf 1107967979624333334) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 8560118002699601379364) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 8322187331) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 864790090139303988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1130534361642156102) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435924489) (lf 900803493190197272) (lf 129756868477016) (lf 5435924489)) (node (lf 135802505339063) (lf 8264961083723387158552) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 900825484228100160) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 7969732104954111623176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48932092911641) (lf 94566322036780) (lf 1153051260267364422) (lf 48932092911641)) (node (lf 2056383) (lf 900812289685913640) (lf 2056383) (lf 2056383)) (node (lf 6510288969) (lf 1008923970718318676) (lf 6510288969) (lf 6510288969)) (node (lf 7986815065) (lf 90169349013516) (lf 7986815065) (lf 7986815065))) (node (node (lf 88859811120682653817520134) (lf 107215269249088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 963864884029276204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490641) (lf 108856349032475) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359023) (lf 11140382752) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 7305739406784581795878) (lf 13355901063)) (node (lf 3691421747) (lf 6715371531134182948888) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 98961684283444) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461640) (lf 1130538760896692312) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 89620399226904) (lf 17181884534) (lf 1220629)) (node (lf 35737953558569) (lf 900803496679899160) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 1008911876090396736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 129751499767816) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 1153056758496673872) (lf 828746454143238280)) (node (lf 1548469) (lf 1008898681950863400) (lf 1548469) (lf 1548469)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 14020088509751603462204) (lf 1153012773601722382) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 22542605918217) (lf 918844288233209928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 8264952088618760306734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 16845684774) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 1098979471933243424) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 140751447654432) (lf 1335431)) (node (lf 1044936279962468516) (lf 112163272949836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 918829986730311726) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 16846323828) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3219847) (lf 134152767569976) (lf 9597722763)) (node (lf 134702591025331) (lf 774702707113295896) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364644900102929465414) (lf 8265006136212335362102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 78074452492296) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429659287) (lf 1008898686447255592) (lf 1153030369411907652) (lf 14429659287)) (node (lf 106115288719513) (lf 1080947481775046680) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610110881943) (lf 8265105225299742343240) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 8560181037701221892104) (lf 7852433461) (lf 7852433461))) (node (node (lf 6509830169) (lf 1008905279020490804) (lf 6509830169) (lf 6509830169)) (node (lf 1441187619047669792) (lf 7896017206044386557996) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8389402717) (lf 16845488142) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 9932374036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 1153012775078117412) (lf 4630814725)) (node (lf 59926403915789) (lf 123158389325902) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 8855446057362144362542) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1130522266879852612) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154239499) (lf 878294296514854936) (lf 130855172161606) (lf 3154239499)) (node (lf 65424767508519) (lf 810731501045317656) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 1008906378532208694) (lf 5436448841) (lf 5436448841)) (node (lf 7449927727) (lf 882780298318970888) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143619768329) (lf 918841537910636588) (lf 9076897070334237114436) (lf 18143619768329)) (node (lf 516147) (lf 810740300225347624) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 8855446073854818779212) (lf 5973401685) (lf 5973401685)) (node (lf 7986798647) (lf 1153051256106614792) (lf 7986798647) (lf 7986798647))) (node (node (lf 99517145063557) (lf 1008906378532118582) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1130504671606538262) (lf 1827031) (lf 1827031)) (node (lf 3178789) (lf 114359276273686) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 8560262117887677497380) (lf 4764852231)) (node (lf 61026049777679) (lf 1080981571400237142) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 864790092823658548) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161895) (lf 1130522267685158992) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080049508360) (lf 83568118751256) (lf 17181638744) (lf 1225023080049508360)) (node (lf 135801968320663) (lf 7527136356769936703512) (lf 135801968320663) (lf 135801968320663)) (node (lf 131956429430984) (lf 918839882334961728) (lf 131956429430984) (lf 131956429430984)) (node (lf 1657386792662171728) (lf 6789149491433807593480) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84628054252200188107210760) (lf 864786790463569966) (lf 8560262142076933308496) (lf 84628054252200188107210760)) (node (lf 1126004373065187498) (lf 8855337967672552390696) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 103971162662587912732344344) (lf 123153624596564) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852597305) (lf 129751768203276) (lf 7852597305) (lf 7852597305))) (node (node (lf 100616656707719) (lf 107215269298240) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821735768226848834) (lf 94566322176044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 141302345441489) (lf 138004279394336) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 13288128544) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899020805) (lf 3244399) (lf 7674728331454972461094) (lf 4899020805)) (node (lf 12148170899) (lf 756688305516773400) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 98964368638004) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992018976014504) (lf 1130537662458789992) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 99516071190675) (lf 878296496611885096) (lf 1153029269094957112) (lf 99516071190675)) (node (lf 3825655849) (lf 8265060162915189489688) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 963875881695756352) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 17180983304) (lf 1990771) (lf 1990771))) (node (node (lf 972878684850651272) (lf 878307492533633076) (lf 1153055659521900632) (lf 972878684850651272)) (node (lf 4362592303) (lf 963862687556223016) (lf 4362592303) (lf 4362592303)) (node (lf 778267) (lf 1130512367248523272) (lf 778267) (lf 778267)) (node (lf 210014103650366) (lf 134149948997646) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 57727112241161) (lf 109956800512067) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 819750794927980590) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 1130522264866586662) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 972885277557686304) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3440975) (lf 140751984590880) (lf 1597579)) (node (lf 1044936279962452104) (lf 1080976071694614604) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502125765) (lf 8855355985369596788782) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 1130512370469748792) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3441021) (lf 114362363281476) (lf 13624270987)) (node (lf 134702591025317) (lf 7379481339386699038744) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644899552838074382) (lf 7896107283534492270646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218402152652) (lf 7231790284410349322248) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282159251) (lf 92369916493864) (lf 8781587035567761784900) (lf 12282159251)) (node (lf 101716973658265) (lf 7379472340983537303592) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164807) (lf 112155823816780) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443654324) (lf 8560226073697495678984) (lf 16443654324) (lf 16443654324))) (node (node (lf 319523) (lf 98964368547892) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 7084369473998944649260) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 134150351650836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 114360215797796) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 13087244366) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013001) (lf 7527091336166825705524) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 810737553325326360) (lf 118761215164496) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 8855247886883911794712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192777) (lf 100063880314934) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 1044909887320227848) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945346057) (lf 963864889196724268) (lf 8560226107782356140102) (lf 48929945346057)) (node (lf 417819) (lf 8264961092519480180776) (lf 417819) (lf 417819)) (node (lf 53332287348761) (lf 123151745450062) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805928259766) (lf 78074720927756) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6641602578041397330052) (lf 100063880175670) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 8855337969871575646252) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517712) (lf 1130538756467507222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 7674728322658879438870) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 101166210285606) (lf 9597689991)) (node (lf 131403384971407) (lf 1080987068958376032) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 8855337974269622157364) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 1130538760359821392) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675923) (lf 107212584943640) (lf 17181769832) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8265006119719660945432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1089988771729391762) (lf 8855355995265201438784) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363565) (lf 8560036922513145774088) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119307280507029) (lf 918841538044854318) (lf 9003056057440805912656) (lf 119307280507029)) (node (lf 8389140541) (lf 7896125290236420390952) (lf 8389140541) (lf 8389140541)) (node (lf 123709622395033) (lf 1080981566635507798) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338057388088) (lf 8707800028486463782924) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 127005338427527) (lf 1008911876090257472) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 8855446056262632734764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 17180131355) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 15838576672) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92919001325703) (lf 3408241) (lf 8707800042780114944038) (lf 92919001325703)) (node (lf 8929043885775664726162) (lf 756688308603781144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 98964368687156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 819747502097350696) (lf 8707800052675719594040) (lf 99516071190661)) (node (lf 4362543157) (lf 963853888912998424) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 918844280381472840) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 8560117987306438590472) (lf 16443662547) (lf 16443662547))) (node (node (lf 12617678988) (lf 918833290969448500) (lf 1153052362329145452) (lf 12617678988)) (node (lf 516143) (lf 6715398563727063498796) (lf 516143) (lf 516143)) (node (lf 1810643) (lf 1130531058946473992) (lf 1810643) (lf 1810643)) (node (lf 17248944320) (lf 7674728318260832927758) (lf 17248944320) (lf 17248944320))) (node (node (lf 57728185999369) (lf 963880284506996808) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 7379562416274619760686) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1130537658029604902) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 936857579513495584) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 140750776483872) (lf 1106053)) (node (lf 128105521160359) (lf 1080973874818842696) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 16845946950) (lf 7852630117) (lf 7852630117))) (node (node (lf 756688309476966532) (lf 3391859) (lf 9076897053841562697766) (lf 756688309476966532)) (node (lf 64325255864357) (lf 7379472332187444281368) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523139655) (lf 1008905280899776564) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930637) (lf 1108019656671526939) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777027746147745798) (lf 918826688060915747) (lf 9076770962947600744504) (lf 10256777027746147745798)) (node (lf 4362543145) (lf 1008889885857841176) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 963880277192065096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679221) (lf 7969876220142187741192) (lf 7852679221) (lf 7852679221))) (node (node (lf 12819030159) (lf 107214463942708) (lf 12819030159) (lf 12819030159)) (node (lf 1564855) (lf 8264925065921484406828) (lf 1564855) (lf 1564855)) (node (lf 2056415) (lf 140754333794312) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 9002947934765865107470) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 140753461166112) (lf 1409359877)) (node (lf 11611234443) (lf 112163273277516) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 95665833754670) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 1130537659237564472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758472331) (lf 3383707) (lf 134153572876356) (lf 13758472331)) (node (lf 9002857885867424759956) (lf 8264925054926368129048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465229) (lf 918834385179476022) (lf 5436465229) (lf 5436465229)) (node (lf 1080994217999302828) (lf 7305586267904576503816) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14429905047) (lf 878300894926897196) (lf 9002983993249698086980) (lf 14429905047)) (node (lf 833265998702641304) (lf 8264925063722461151272) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798002144061571222) (lf 963882476215369804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974963) (lf 1153035862943596552) (lf 974963) (lf 974963))) (node (node (lf 1351717) (lf 900819985864613942) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 819749698503360556) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338127) (lf 1130531059751780372) (lf 6510338127) (lf 6510338127)) (node (lf 3490065) (lf 9076897043945958047764) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 134151425392676) (lf 13221666949)) (node (lf 1062952877763674276) (lf 131948912214083) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 7379562419573154644020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1130522267014070342) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435940873) (lf 864780748853870616) (lf 135253889826896) (lf 5435940873)) (node (lf 101717107957927) (lf 819738700300075032) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 1008906380411404342) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436235950) (lf 90169080578056) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 48929945329673) (lf 1080958476085649452) (lf 9076770970644182138950) (lf 48929945329673)) (node (lf 2056381) (lf 8265006128515753967656) (lf 2056381) (lf 2056381)) (node (lf 53332287332377) (lf 1080987063388209230) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986913385) (lf 882782497342226444) (lf 7986913385) (lf 7986913385))) (node (node (lf 30239724216359) (lf 918841539252813888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878649893058) (lf 8265060173910305767468) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944727638820388896) (lf 2056224) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326247) (lf 11006148640) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 127554489745446) (lf 11208351879)) (node (lf 1071961176664260750) (lf 131949717749827) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 8265060178308352278580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 1130534362850115672) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 17181818990) (lf 12013723795)) (node (lf 31339772813353) (lf 7896107267041817853976) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327403610133) (lf 1080969471202017344) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 114358336749576) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280490633) (lf 1080971124630487086) (lf 9076870055333542608976) (lf 119307280490633)) (node (lf 12953559213) (lf 1008898681950814248) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627905540248) (lf 1130494775062216712) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436585663037500) (lf 1107963581577822222) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8486322024707295297670) (lf 105561438314560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 810743595673223214) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876131) (lf 1130533259848810532) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 882806686598234144) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1071971067906097184) (lf 1597573)) (node (lf 128104447385737) (lf 112155421147203) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 8265042160611307880494) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 16846225512) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294652502150) (lf 3424633) (lf 114361557975096) (lf 900812294652502150)) (node (lf 93091568025198314593337364) (lf 7895981166252251250712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028331806735) (lf 864791189248278582) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 140754334695542) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879251) (lf 92369916166184) (lf 7969885260326791331908) (lf 118207768879251)) (node (lf 101717107974313) (lf 963853891463200792) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415315) (lf 1008916274136907848) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389566549) (lf 1153029265873731592) (lf 8389566549) (lf 8389566549))) (node (node (lf 14899724430) (lf 963869282075697204) (lf 14899724430) (lf 14899724430)) (node (lf 1441187619047702584) (lf 7527082324569524437036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1153052356020912142) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 6789149506826970382372) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 117653516173379) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 8265105211006091182126) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 1130512371275055172) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758734477) (lf 3506559) (lf 118760544075846) (lf 13758734477)) (node (lf 1499191) (lf 7084360455804573614104) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 918834387863830582) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 747672307484590088) (lf 7584210991) (lf 7584210991))) (node (node (lf 13745439023113) (lf 878307491996762156) (lf 1153049061109858372) (lf 13745439023113)) (node (lf 499763) (lf 7527082322370501181480) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 8265105227498765598796) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 9003056017858387312648) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414894044026257412) (lf 100061195821110) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 864785692092792876) (lf 680003) (lf 680003)) (node (lf 778319) (lf 82465519788054) (lf 778319) (lf 778319)) (node (lf 3277079) (lf 90170020102166) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1153022670682914852) (lf 2617319431)) (node (lf 1062952877763625100) (lf 13087244372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302231115) (lf 7896071253637961613364) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1130537660177088582) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436088333) (lf 900827138058944536) (lf 130856380121176) (lf 5436088333)) (node (lf 101717107859607) (lf 8855256894083166552088) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329734856) (lf 8265042170506912530496) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946257) (lf 8560027915313891016712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48932092846089) (lf 107213927448620) (lf 1153052359779008582) (lf 48932092846089)) (node (lf 1466539) (lf 900812290088566824) (lf 1466539) (lf 1466539)) (node (lf 53332287234073) (lf 1080981565829988436) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986815033) (lf 107761535320076) (lf 7986815033) (lf 7986815033))) (node (node (lf 88859811120685952352403462) (lf 105558753935395) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 1008900880974069804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 114354578259995) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457327) (lf 140748628738080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 7674674288259443916838) (lf 13356032135)) (node (lf 3691405331) (lf 7084306412609045069848) (lf 3691405331) (lf 3691405331)) (node (lf 112713566560397) (lf 963869282075787316) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461608) (lf 140754334449752) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46732801155093) (lf 83571205759000) (lf 7305793459875714990136) (lf 46732801155093)) (node (lf 35737953558553) (lf 918817892102406168) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 105561438453824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 130851011411976) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972861642219094152) (lf 878301994975412276) (lf 9003056061838852423768) (lf 972861642219094152)) (node (lf 1548461) (lf 1080956277062533160) (lf 1548461) (lf 1548461)) (node (lf 761931) (lf 882780298318929928) (lf 761931) (lf 761931)) (node (lf 210014640652382) (lf 107761669537806) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 57727112241189) (lf 109962102161480) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 810743598760230958) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1130504672680280102) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 140749836845088) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1044953867785797664) (lf 1597575)) (node (lf 1044928033423917192) (lf 963882476215304227) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 918829987132964910) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 16846340214) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3375485) (lf 135252279214136) (lf 11476770955)) (node (lf 103916265447589) (lf 6641611576436974796824) (lf 103916265447589) (lf 103916265447589)) (node (lf 100948774286038799349235726) (lf 864791192335286326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 9076437670186895654920) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834823) (lf 1008913530189774888) (lf 7969930296323065118788) (lf 100615582834823)) (node (lf 101717107875993) (lf 6641602578033813061672) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804250415303) (lf 963880279742267464) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 9002902895471056437256) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 53330676293657) (lf 1008913530995081268) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187618913452064) (lf 8264952087519248678956) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6241820749) (lf 1130531059349127182) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 90169885884436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 101166076067876) (lf 9463472261)) (node (lf 11068532865973856059428) (lf 131948912164931) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 1008901982364893230) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1130531062973005892) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301985295) (lf 774708756306296856) (lf 134153707094086) (lf 5301985295)) (node (lf 65424767508503) (lf 810731501447970840) (lf 65424767508503) (lf 65424767508503)) (node (lf 62128917192781) (lf 1080963973643878454) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 891787497707929608) (lf 7449731119) (lf 7449731119))) (node (node (lf 31338296188951) (lf 107213927071788) (lf 1153055658179723332) (lf 31338296188951)) (node (lf 516139) (lf 7084369471799921393704) (lf 516139) (lf 516139)) (node (lf 48934106603545) (lf 1008918475039309900) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 1153052355618258952) (lf 7986667575) (lf 7986667575))) (node (node (lf 125906229469349) (lf 1008913531129298998) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 864785694777147436) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1130531059885998102) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 17181098006) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 9076770951952484466724) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 117656066375747) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 900818886755680308) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 1130531063778312272) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023081257484300) (lf 107212584894488) (lf 129757942218856) (lf 1225023081257484300)) (node (lf 7010591510958326464662) (lf 864774696573861912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 918839882737614912) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138960) (lf 7305658325498614562824) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84628054252200188107194376) (lf 900815593925050414) (lf 8781623070961850581072) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 900812292772921384) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 131949717749844) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852466233) (lf 134149814779916) (lf 7852466233) (lf 7852466233))) (node (node (lf 127004935774343) (lf 963875879145463872) (lf 127004935774343) (lf 127004935774343)) (node (lf 98530627489893313900199942) (lf 8265105209906579554348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764496) (lf 138004682096672) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 13959299104) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751668233) (lf 3285391) (lf 1153029267886997542) (lf 2751668233)) (node (lf 16308936883) (lf 756688305919426584) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 963869282075836468) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 1130538761970434152) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147925139) (lf 783718705078321192) (lf 7674737348549831868472) (lf 12147925139)) (node (lf 3825655833) (lf 8855355973274968883224) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395))) (node (node (lf 221195) (lf 900818892459933748) (lf 1153056759033544792) (lf 221195)) (node (lf 532543) (lf 8855446054063609479208) (lf 532543) (lf 532543)) (node (lf 680011) (lf 1130517864806744072) (lf 680011) (lf 680011)) (node (lf 1720439936224313406) (lf 17181032462) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 31338833158153) (lf 109964249694280) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 7896026214343152943150) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 1130531060959739942) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1044942872669356064) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3457359) (lf 1099005860212703264) (lf 1335443)) (node (lf 1400875) (lf 1080976068271767619) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 918829989817319470) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1130517868027969592) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820592747806859) (lf 3473789) (lf 118760409858116) (lf 909820592747806859)) (node (lf 134702591025301) (lf 7527055291976643887128) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 7305577260705321746440) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14429642899) (lf 107213659013160) (lf 9002947964452679057476) (lf 14429642899)) (node (lf 106115288604825) (lf 8264916056523206393896) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804653068487) (lf 963882476215320652) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706416615604) (lf 8707800026287440527368) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1351843) (lf 107214464319540) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 7379517379178834346028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843421) (lf 16845537300) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 17181081620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 118758262374436) (lf 10000375941)) (node (lf 95119232770189) (lf 117653516222531) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 819754093865517108) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739465) (lf 810731500307120152) (lf 127557308317776) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 810731504132325400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223433) (lf 8265105215404137693238) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268774) (lf 1098953083653980168) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 18143619751945) (lf 963877534184423468) (lf 9002947965552190685254) (lf 18143619751945)) (node (lf 11584834534455200006170) (lf 7379562412976084877352) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973401673) (lf 8322187342) (lf 5973401673) (lf 5973401673)) (node (lf 135805928128694) (lf 738667307118886924) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8412490009117514285188) (lf 107214598537270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 900814491796176940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106389051217826615441096736) (lf 140754333909014) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3162407) (lf 7674737329858134196246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 107763280150566) (lf 10134560903)) (node (lf 131403384938639) (lf 123156242071648) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 900818889842688052) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 140751447654427) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5570224147) (lf 963853888912908312) (lf 134156257230956) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 8855301930079440338968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972369429) (lf 918839885421969472) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192107217) (lf 1153012773199069192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094462601) (lf 95663149309998) (lf 9076843033735778336848) (lf 101715094462601)) (node (lf 4094074925) (lf 8265060171711282511912) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687688) (lf 1080987064193646688) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693417238545760312) (lf 7674521152677973508110) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6715398561535624495238) (lf 1008913531800387648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 1008900882853265452) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 17181925408) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 15972810784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 9002947947960004640806) (lf 110512261111943)) (node (lf 1482805) (lf 6420241640352802766872) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 8265105214304626065460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 140754334613612) (lf 16040943787) (lf 16040943787))) (node (node (lf 12147925125) (lf 878301994170105896) (lf 8781587028970692018232) (lf 12147925125)) (node (lf 31339638497305) (lf 1008889885857792024) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426781003847) (lf 918844280784126024) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880275) (lf 9002839845076273135624) (lf 16577880275) (lf 16577880275))) (node (node (lf 14765162636) (lf 918833285130903604) (lf 1153055660864077932) (lf 14765162636)) (node (lf 12953575607) (lf 7084333445201925619756) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 1130533257969762312) (lf 1810635) (lf 1810635)) (node (lf 17248813248) (lf 1153029266276384782) (lf 17248813248) (lf 17248813248))) (node (node (lf 101716168335525) (lf 1008916274136809539) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 7527136368864564609070) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1130538757541249062) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 972886377069330464) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1138821) (lf 3342663) (lf 972891874627551264) (lf 1138821)) (node (lf 128104447402121) (lf 109962102538312) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 8855301942174068244526) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 16846028880) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 3252619) (lf 1153055656166457382) (lf 900803497552822404)) (node (lf 64325255864341) (lf 7527046284777389129752) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232238784583) (lf 1080962874937835572) (lf 52232238784583) (lf 52232238784583)) (node (lf 68727060930605) (lf 1130538762775740532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517546404981246148614) (lf 918826693899681832) (lf 9076897063737167347768) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 83571205898264) (lf 4362543129) (lf 4362543129)) (node (lf 103367511405016791359471638) (lf 1008916274136858696) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329415253) (lf 8560172030501967134728) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12751913102) (lf 98966985932852) (lf 12751913102) (lf 12751913102)) (node (lf 1564847) (lf 6715425585324827770924) (lf 1564847) (lf 1564847)) (node (lf 2056403) (lf 16845471756) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 9076734911060837531662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 140753863868448) (lf 2483101701)) (node (lf 15772000427) (lf 5637783587) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 963865983540953134) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 1130538758749208632) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3408255) (lf 135253084520516) (lf 11610988677)) (node (lf 9002839869819446395028) (lf 8855220865286147522584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 7896125297933001785398) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7674521149379438624776) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 878301994438541356) (lf 9076770969544670511172) (lf 7896026202252887867526)) (node (lf 864792845495894168) (lf 783718702461075496) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076770979996205891734) (lf 1008918473160163404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896951) (lf 8560262102494514708488) (lf 7986896951) (lf 7986896951))) (node (node (lf 29140078370853) (lf 900827140072210486) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1130534358286712852) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 1153055654958497812) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 135250937036836) (lf 13221798021)) (node (lf 1062944631225090188) (lf 131954482479188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 7527136372163099492404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 1130531063107223622) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436088335) (lf 864774695835664408) (lf 17181573200) (lf 5436088335)) (node (lf 135802102669491) (lf 819738700702728216) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 7527172407557188288576) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407344877742) (lf 6789140484234552836104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31338296188937) (lf 1080971124496269356) (lf 9003056051943247773766) (lf 31338296188937)) (node (lf 1564851) (lf 864783495753891880) (lf 1564851) (lf 1564851)) (node (lf 5973385289) (lf 123153624596558) (lf 5973385289) (lf 5973385289)) (node (lf 7986913369) (lf 936825693675978764) (lf 7986913369) (lf 7986913369))) (node (node (lf 88859811120685952419553314) (lf 105564055650368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 918844288368394372) (lf 918828890305691692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 138001057775648) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 828752495148040224) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 134151559610406) (lf 13355835527)) (node (lf 1071961176664227982) (lf 131954482577520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939107644646129676) (lf 8855355988668131672116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108474212521) (lf 1130537661385048152) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161207443) (lf 1080947480969109528) (lf 135256305746036) (lf 14161207443)) (node (lf 31339772813337) (lf 8265042148516679974936) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327672045637) (lf 105561438404672) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057856721) (lf 118756383326216) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007061) (lf 95665833664558) (lf 1153052360450097232) (lf 119309428007061)) (node (lf 1581245) (lf 92367298871336) (lf 1581245) (lf 1581245)) (node (lf 123159866572952) (lf 9127026696) (lf 123159866572952) (lf 123159866572952)) (node (lf 1711436585662906428) (lf 90169483231246) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1384489) (lf 107215269625920) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 810743596075876398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925351) (lf 1130537657895387172) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 891813885987192864) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1098992666072973344) (lf 1138823)) (node (lf 128105521160329) (lf 112163272900684) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 8855337970971087274030) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 16846258284) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812294652502148) (lf 3449251) (lf 118759604551736) (lf 900812294652502148)) (node (lf 101716973740197) (lf 8264916047727113371672) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028197556295) (lf 864791189650931766) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630988) (lf 76974940848136) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268893319) (lf 107213658685480) (lf 8560181070686570725444) (lf 10268893319)) (node (lf 101717107974297) (lf 8855446045267516456984) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748119) (lf 1080973869248577608) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 7674737322161552801800) (lf 8389566517) (lf 8389566517))) (node (node (lf 122058542596238) (lf 963877534721294388) (lf 122058542596238) (lf 122058542596238)) (node (lf 11806208975238779568160) (lf 810742496161595436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510321749) (lf 1130538755796418572) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1153055654555844622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 7969741127546529169444) (lf 2483200005)) (node (lf 1417261) (lf 117660831105102) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8855401021365870575662) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1130517868833275972) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3539327) (lf 127556637229126) (lf 918828891447050372)) (node (lf 31339772796967) (lf 7379508360984463310872) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223439) (lf 100061195911222) (lf 6510223439) (lf 6510223439)) (node (lf 62129856700463) (lf 9127067656) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759301653) (lf 900827139401121836) (lf 1153051260133146692) (lf 31337759301653)) (node (lf 499755) (lf 810740297540993064) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 8855401037858544992332) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896983) (lf 9076842994153359736840) (lf 7986896983) (lf 7986896983))) (node (node (lf 99517413531813) (lf 963870381587324982) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 7896071249239915102252) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 1130494776001740822) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 7305658333195195957270) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 1153029267752779812) (lf 4764803079)) (node (lf 1433647) (lf 1008923970718318659) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 8265006135112823734324) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1130538759688732742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436088329) (lf 918817891968114712) (lf 134154915053656) (lf 5436088329)) (node (lf 135802102669479) (lf 819738703387082776) (lf 135802102669479) (lf 135802102669479)) (node (lf 131955422757064) (lf 8855337980866691924032) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 1153011673687425032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84628054252200188107210772) (lf 878301994572759086) (lf 9076897071433748742214) (lf 84628054252200188107210772)) (node (lf 2056371) (lf 7896107275837910876200) (lf 2056371) (lf 2056371)) (node (lf 6510288921) (lf 117656066375764) (lf 6510288921) (lf 6510288921)) (node (lf 7986683961) (lf 108861046964236) (lf 7986683961) (lf 7986683961))) (node (node (lf 100617059377319) (lf 105564055699520) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 963864884029325356) (lf 1630279) (lf 1630279)) (node (lf 141302345474265) (lf 118753161642011) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522863) (lf 12348489760) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3195245) (lf 8560118003799113007142) (lf 1122313)) (node (lf 7717969971) (lf 7379454317788934766616) (lf 7717969971) (lf 7717969971)) (node (lf 130305886871693) (lf 1008905279020580916) (lf 130305886871693) (lf 130305886871693)) (node (lf 1049465172316979368) (lf 1130533264412213352) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840614172431630340) (lf 107212585271320) (lf 7674728341350577111096) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 918817892505059352) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 8265105220901695832128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731804368) (lf 134149546344456) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 972878684850667668) (lf 864790095440904244) (lf 9076870059731589120088) (lf 972878684850667668)) (node (lf 1564735) (lf 92367298920488) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1130511267736879112) (lf 761883) (lf 761883)) (node (lf 210014640652350) (lf 114358739402766) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 31338833174537) (lf 109956397858883) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 7084369475098456277038) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 1130511269750145062) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 891820483057057824) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1098997064119549984) (lf 1204363)) (node (lf 8560118005452542083208) (lf 963882476215304259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 7896125293534955274286) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 2097403) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3391869) (lf 17181376568) (lf 13624254603)) (node (lf 103916265447573) (lf 6715398552731947221016) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644900102929465358) (lf 900819986267308086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1152999579059339272) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118207768879239) (lf 1080956280485314600) (lf 8560226106682844512324) (lf 118207768879239)) (node (lf 106115288703145) (lf 6715389554328785485864) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441649815) (lf 1008916276016054344) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443654372) (lf 1153030365385375752) (lf 16443654372) (lf 16443654372))) (node (node (lf 6510092321) (lf 1080971125033140276) (lf 6510092321) (lf 6510092321)) (node (lf 141300197744825) (lf 8855247897879028072492) (lf 141300197744825) (lf 141300197744825)) (node (lf 8389369941) (lf 140754333843470) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 101165002326036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 107763145932836) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 131954482479182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 7084369478396991160372) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1130533261996294212) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 878296495538143256) (lf 135253218738246) (lf 11745222795)) (node (lf 65424633159703) (lf 7896017195049270280216) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223437) (lf 100063880265782) (lf 6510223437) (lf 6510223437)) (node (lf 110620845065368920025317422) (lf 936823494652723208) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48930482233367) (lf 94563637682220) (lf 1153056757691367492) (lf 48930482233367)) (node (lf 516123) (lf 7379517376979811090472) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 1080976069077368908) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805189939383) (lf 9076897037348888281096) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413499013) (lf 1080971125167358006) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 900814488709169196) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 1130534358420930582) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260709) (lf 7674674279463350894614) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 9076897052742051069988) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 117660831416406) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 900818887158333492) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 1130533262801600592) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225023081257484296) (lf 89620398899224) (lf 134155988795496) (lf 1225023081257484296)) (node (lf 9076653869361651925158) (lf 864774696976515096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 7896125303430559924288) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792527921232) (lf 7674593206973476683784) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 84122774184073) (lf 900815587818102830) (lf 9002983999846767853648) (lf 84122774184073)) (node (lf 4362575925) (lf 918826688195428392) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509721) (lf 8855446079352376918102) (lf 123709622509721) (lf 123709622509721)) (node (lf 7047159865) (lf 17181016076) (lf 7047159865) (lf 7047159865))) (node (node (lf 100617059360903) (lf 963877535526600768) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 8855401020266358947884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564942040) (lf 138005084799008) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 14496235552) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899151881) (lf 3342703) (lf 9002902911963730853926) (lf 4899151881)) (node (lf 12282388627) (lf 7895963151853741735960) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 1008905279020630068) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 140754334580840) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 810740302842593320) (lf 1153030368606601272) (lf 10268876933)) (node (lf 35737953542185) (lf 918817895189413912) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 1008911877969543232) (lf 65426915254343) (lf 65426915254343)) (node (lf 13651122103080490516530) (lf 7305739390291907379208) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12684796045) (lf 900818886352986164) (lf 9003074085033454960744) (lf 12684796045)) (node (lf 4228309039) (lf 1008898683830009896) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955020955674) (lf 972852292208517128) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141303419248833) (lf 7674674275065304383502) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57728185999397) (lf 963880282359513160) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 8264961095818015064110) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 1062957271447273504) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597587) (lf 3490127) (lf 140753058463776) (lf 1597587)) (node (lf 3154485291) (lf 1080976073842098252) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 95663149400110) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1130522266074546232) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3506557) (lf 127556503011396) (lf 1155085)) (node (lf 134702322458773) (lf 783709903281045528) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523156041) (lf 8855337975369133785142) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 7674512142180183867400) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 9076734940747651481668) (lf 118209782145171)) (node (lf 7084382990303170461848) (lf 6641611585233067819048) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804116066455) (lf 1008918473160114252) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615604) (lf 8781587002582412951560) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 819749695416352812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810637) (lf 1130504671472320532) (lf 1810637) (lf 1810637)) (node (lf 3457291) (lf 7674728321559367811092) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 127554355527716) (lf 11074117765)) (node (lf 130303739125901) (lf 117660831105108) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 7896026217641687826484) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 140754334285892) (lf 15638257863) (lf 15638257863))) (node (node (lf 2214715405) (lf 878300893584719896) (lf 129756331606096) (lf 2214715405)) (node (lf 93696104703966975552176150) (lf 7084369463003828371480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7583965257) (lf 8855401025763917086774) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 1107960283042938888) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 31338296188949) (lf 1008900880973979692) (lf 1153035867104346182) (lf 31338296188949)) (node (lf 1564861) (lf 7527136365566029725736) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 1008923970718318670) (lf 5973401625) (lf 5973401625)) (node (lf 1112522164304265398) (lf 747674506507845644) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526037914533249156) (lf 900825483422752832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 918828887218683948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517664) (lf 137999715434528) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 9002983967960930648086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 108862791794726) (lf 11208302727)) (node (lf 855780147877691534) (lf 123153624596547) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551661581) (lf 918833285265195060) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 140754334384208) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 135255768875116) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 864774699660869656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133264076821) (lf 105558754050112) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419363561) (lf 101164197019656) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 119307280507017) (lf 1008901980485607470) (lf 1153049061915164752) (lf 119307280507017)) (node (lf 8389107765) (lf 8855355982071061905448) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 2056219) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056435) (lf 738668406630514702) (lf 2056435) (lf 2056435))) (node (node (lf 8486322024707362447522) (lf 1080969471201927232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 6715425586424339398702) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 11006148635) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 16375513120) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 9076734924254977064998) (lf 92919001325701)) (node (lf 31339638579221) (lf 6641602569237720039448) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 8855401024664405458996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1130537662861443182) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 864783498371137576) (lf 9002947957855609290808) (lf 810731505810817156)) (node (lf 3825639465) (lf 1080947480969461784) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 1153022668803866632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14765490324) (lf 918841538447507508) (lf 1153056760912593012) (lf 14765490324)) (node (lf 12953575599) (lf 7379481350381815316524) (lf 12953575599) (lf 12953575599)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 1153030365788028942) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 864786791201767470) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 140754334040102) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 1044943972181000224) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10841f440e181c20d4a8c4c043053e03fa3ddc5150e7d1e263c487ba907f21d441f51838b160d140c1517787620f9286ac3b107cd4336322864d04c1316e1d88c5a903b46b440e50cb8cee1af262dc64d07cd2eee32581e2973b067c0f24b538b3a171240bc817114a213a574c3b107d522163e685c090f30ec432683ea90e3067c32681e490db0d9c1d0485d914a205a3d4c8750f5120f6443887090731be438b483591261fd2418c64d03c51f4645288308f1f1e3c40e47c791321f1a3e6d19510a11ef641888a511291e5642c88388f071e3441a46f78b3e1a4e1b381808cab1fe442687b88ca70d948f844998fea224c41e43998b3e460a12bc7f5112621a2110c4c9098a174c2e5849d23660e643e8859b0d861a4c356837b08aa088468591d704ae460c5db4257843e1a1c8cf42218d5a0dec2d680b50ee6228c45388ab0f2a1e2c3c78879112a22143e6881d0daa1b4c12a8499092e19643298655065e08842b6857504ae1d9c3a890cc8d27304460591d70d56472c8c18b7e84af0ea412b82550336016419c821f0d2621b43c187bd0ffa21740e583d90bb60ab439584f50de61bdc39e875122dd1f466848c0f016a16b41bd86b50ee6228c45587950f1e1f9444a87cd103a125c2b687d1199e0954197838d07220bbc8e48c9e8fa3346433987d118b528062ed918910d91f461b1918f07362d4c1858c9f038a095a339c70f06be1d9a1ccd1b3099213142e9859b23f60e648c1836723ee0e6c170921b06ce05fc3388b530fa219cc07c8299219240f404781f91dcd1f465a982e117760d9c5008c5b037648640d3831315d2023c03a8ec48733166c26284c9236647ec1cc87d106c60e6c8fe918f061619c48c1849d02fe47dc0c0829d011e11dc90a8b9d1a162d2c68186870cb21c348bb4b9d8d562e749018b5495cb0d9c1cd47d18fa2166c2e584c5099246cc8fd83990ba60d9c1cd8311062619c48c1849d23ee06040478477242a48743438eeb219643540a4865915c948765038c5d16aa06ec32c81a7207d485658d8a850cb201d47744b9d8d0e472c0618eea8fa347ec1b391b323f61f44170839a8fa31f44094859b0b96131426491b323f612748c1818108ee0e6c18e867115ca19645ce90d50d0e342c901d20319412e765db8b9d24071cac90a4ae595ca2d2a3e8c59b098a47ec2e591b30732093c2e9839b0fa2079c19247d1893a460c0c084750fa2315462e920317151f468c187d10e56325c5ce8ca124071aac8eb91ca8fa3460c3e88c97173a328435592030d0e482690486d28fa305fc075918304d61f446858bb70e1e0d7c343828d0eca468e3ea888f11351f46135837908aa480c90588a31152194c32a87950f1a1f4444487db057a0aec02a819b03921ef43c187f323461c3c389875114120eec84e51a382fe03ac146875906ba04dc8d1521ba31e0c4490c46fb8ebe1bec2c552199a12346462d8c9f0b5a05fc387835f06f21cac13580eb0ee20a3445188a50fa1485e1118260a42718f43354399a3f646cc26484c50ba63f5c1cc918f24263f6490b8fdf0e8e3f8431e866b0bc21d5439d83111f9d485e30987190bd219aa909c7510e961d5c7ef8fe11f9e1be418891f38e32343e2ee873a8733174c7eb91fb099213142cd849d0ce23f643a8874b0eae3f7c7f08fcf0df20e6468786730e35343e7eb86711fb21d447ef91f30eae3f3c0bf829d242519ce0bf80f915d2152468746718ce2177433952158cb2482a909c6ab1fae3f7490792110e323f7c3a38751241548462f485ef0d79483e2ee85df0d7946962d691a4a41b190c39d520b8d56480c36a92099146229443c520780ea3aba43ec78f10f948168c9889495cb062c3558ae511461e5443c86d50da6196458d868716a92b9657292038b5a1aac3b6520186ca0e6a8ffc31d073547f618c918c95cb1ca43958ae51582044c64d4ae5a37e049457251fb89921dea8fcc359230d47de0548180a3eb06840d18352a3df47bc1c751f39a122d2c32c8fd90c2619ca8f8c223049147be8c28772a30f1aac8c351ed8686098280ac7470e8a40528f5c7950fae0af28f4d1cd071d479e8e6838c8f4b1fb406a87918f221e928f2c3231f9d478e0d78369048547861ad83591779477e05c818ca3bb039c0c547d391321f4a8edc3b3076a162a8ecc53309aa13ba8ebc0b10319465e8cb86d6a3ab1a1c11c51d384e24746111836906a5473e17d870f071a1d948e6d1950fcd472e1b086870da621e443d87950f16205c44b87690ad246428e4c191237e2ba28e3c30705f62aba8e2c36b238703e40bf51c1830205f41b580fea37f04440c551bd8c2619aa8ddc61f079546e63d991b791221ef2362c771230a0e4a361c6c30bce1b128dac8af0fdf0e343c9c7930fdd1f3e3c987cea36713241c0877aa3631ab4395876ea35f1e0c42e85daa35b21fc45551a3a306468c1af8bbca3571dcc8d4c2551156469e43f87cca34b1aac3b951a3a30605fc54280f9171546861bf877aa33f1b4c8cec25510f21f2e45287caa337037c01051998da61da48cbc87b232b226444b5193914a228a8c8c56d092d463e18b918d86c60e6a8c5c36904894626448885ca30f0dd42d687730722461645188a50fc9460e05685c586da06021cac5a50b810e4e1ca832b0725170e2e285690b85460617683710725) (ReplayFast.packedGroup 6 0x4cfe30f930ca60f192c983533d8c961ce23fac7f500f14ce60b19338a5b301ac96c52d5876201ac28f83e890eb015443a43e7876201841f3489382d24b52437c89310dd21ce4438872a677059499cc037011521de35b87c50fc621da219c61508651f7645287dd06794c2631f9308a66f18f433785e10e754cd606d813109c600c4077533386d20aa2998c63109220f5a997c381030d4cb615892fea657059401b8086a6530ab437c873aa64f0ec431f842b07cd4c960cf8830a64700dc04252578c261b7c92b53218b664c7e1c0818c87970ebc1e5531d8c264c6e31e866ca6330d9c0bd530f886e4c3a448c03109c6036c1e081070fe61eae44887aa88f30b440934297875e010423c4291852e0a441a9527f833649fa348c6750d214c5e06d8106a5b318fc1d8842725b14c5612780baa5cb0ea415b92e525fe4bce979880488f311e41e453098c2a4c22989c04f25f1217e449885f0bb5078e0cf81e2a62318fc20e930f8c2a19ba986c29d0e394c2e0cd804d24ff18dc93f5309883a19aa983c2cf03c510ce1d78432a4db4bb434d47f5a4da1fd2982c029247d4c0e0cd8637056e072a980c6f90e7110ce0228432a5ff066c31c81caa44f1904913443388660f2a97ec3a9033618e40e583d9055a13d439f52fb900a4bcc0e452f9875218d427b83d8a5ef13d439e47fd8ffa04e4448879700f14bd641a87fea5e721343e152f18b0611ea289c5130a1f143c2c552efa4a2219a976c5ef0e2d48fe1d3860b09c20f02294c3b1083e48fa293c5270b0214a262dc06d18b54bae27183c0a5d3187c92c51bb875e46ea973c2b725ad04161d483d9020a1eb440152e58c6a13fc1ec52e390d601e43cdc84d0f354b860af805d01150b76324806107d10b6e16d834705b94b7e01a8740a5bb184c33752db8e2e09d438d52d783364b5a96cc51707d14b5e317805503950f8e1d883e290eb066c06d812f0562072c08387c10f5b21d43d652d5841e10fc04642ab80ce0f9a153c2ab06820a9a969c5af0ba920c60368830a5a314541f152cf885e185433552cda596314c1b08b88a5970d6c1ab835917314b260ce803f03751c86184830515591c6e39085e10e351a9600b80a523811a8635285df0d414b1e2eb843b0bb14b162cc80a124721a3411c92c3913a1f2643f87c8a5831c3c3898ceca57f05f406f91c0a57b4af457f84a515e94af625c84b115d94aee10f8254a573188c0e052b78d5612c48e552b58df21c62959c33f059716c40c642c785960b1c1a952b18b3a4a1a0f2c385070e07928ccc68723314abe1c182d4a55b17742ef86bea557203c44c8818835312c426084b91a3d00ae0cc802b046606a2954c6f924194a9e1c0918f254b062c942c0df01fd436686c92851edd4a8e04980ba8e83024c057473d8e7a17a43a052a1a17e430436590bca3bb47742c5529f833e4a7632581e4a53716742ea529989721e1a94bc0bb044a024c125529586da0912949c3af0b360f32470c8e1032e064c46248e193b2064447047e1915e0cf43f887e0a5230af4947c8a90fb7223c3ed51698e5645a2946c72921a14a2e1d7861f07994a2639d873905a6148a943c5b10ba94a1605f8f50a1b3031c0668f3aa12b425486c52838342089401052818c761af293fc2b3039549f61bf839a8d83093c360527b802617e293cc63907af0ea41eb52778c8a1af293ac3a900b20f62939c27106a549c60cf86470bf149be8db8796a4db224c3cc526ba36e219a411d251104549a63fe88910f2d228e45188a51051499e38687291d0d499670992638e8a3852930c7451cb5497e20983f91ae50a0e71282831b514976275925b913620b6447882ca4b30ebc21a923f80760f2a37ec5f90ebe1bf42c5423f8c321b6c34d823f08f248fc34e52578c7619b292ac2f5060e322244bc37307191e2e44b878b10a216fa446c89b0eb21e363c6888ca4a7164c3b143bf874e0efa1e9c3a907a5494644887fca49f3f147ec81ed1f9549361598b36a49706640d4524980ba021a922c0c9019e3d42908c25f0d8146861af87648df718ec335423f847e1b6c30c869d0d361b6c3bc85cf0b921dec1b286190df611f42c486c324224684900822324891bee30c846f0df61c5a923cdc51c0e033c6b4423f8db6186434e869b0ef61de41b2859b247e175411f85850d8648448d09201248b1c641498352a4870e9c3008405077d49060a084e3160948fe3bd83650d8648448d0920104461c6414d8242a47b062c1c386c2a37f0e148df5235a46a16fa90ac373242948ee394876ca4730d843468768a46f170491ac3912467215c42c87ec8f0f16643429198874b12b435591668747067401c8621053608240df408f874a0cfc1d1408d811e00140464785808a0f1a001c0030f0e1e12918c09708d602ba1f5c06b07d548be2e08773245b464c42747af911e1eba1f5c3b10a3e19241f5522b8a3e489286cd0c921221d3c86c5095a12a423c3a690d0a12b1d5c3a59094a45318541e25227833e0b3410281e2a33f0ec48cf522585a646ca911c6130cd94886324921f8df24876168873ea43709e41a95219808a03fa90ac35b0721480e06f812687cb0ec41f251fb875e06740238020a3af088c12151c98c46011c1e447f9909a1fe23dac8930f6946ce37c873e87cb145c21083e4a35b18fc86a519f8a2e)) (q (ReplayFast.packedGroup 6 0x50b6395877090430c7404747cf8f9e2082a15c78d11351e563ca88aca85319241f347e38fc6227aa13c89b0f1a1d72a12c4530b15508e44e881308c9508612182270d35507e02292faa83b0df4185918c8377010c0dd541b8b3a06027d7c06b22ed3b561be8313073d3a867d78ed500b2015c7504ed59f5e3b5402a8ea49f5f012c026804f1f5d49a602683ff0c7201e493483d8a833185c01c81bca6ef10ac9bb519b80c6466a9d9c63903914d9603293b2a47f019c9b247f58fea48fa9c9c4e92725505e311842d10c547de03291f6a82b00fc0de5413a5ea49e2288c6230a21504637092cea7fb010c9fe540f80d20b340f1429f8086188414f81bea81b01041e3540b88360f2a33ec623008e0f32116c67d045950260148078a80f037c14c80fea80b07f49a24511808e0f2a285c5110a16162a077c0ef03554ede12993b6a80708f41a954018832218a977c6290d9e122497753ff8c2a10bc43151bb808a46ea431c04110c54ff6105861727f70a640df53f7850a4fda8d6c06b23594fe630783bea7db18fc9f653f78c1a06aa9fac27105b11ede31f82aa81df1edc07753f380f24ed43cb53f185622cda9f7c4390ce14fb621182aaa7d7017c04253e988760232924c15f24914f9e1be918ea7cb10fc26952efa5de0f5a9f1c3bf04ae19720ffc1ff01114f8602a82b103954f7e4168844a7bb15e429253db821a03a29ecc10b25054f5e02e815d01154f561bf918ea7a70a640bd53d189c60f029e7c4f907ee0f629c3c63b270d4f3601c8246a797188c0df53c98c4606f29e3c05d02ba02129e2c03903754f0e3da82e903554f063da81aaa77f01842158088a64f018499347b78f521eda9dec03b086e02229ddc0f906d64ee62cf817ea76f18bc0f981c8a6931e643cb87b5236e06ac92581c903960d74140821f06ee0cf43ec82bc890701340f9934888ff11fc2be8482a72f46dc9da92ff002e4e5a9dac63900b246dc98ad31503914ece12e93b18c8e2e728fbc25d23ed4dc69b892fca68f015c9a352258c9648929d7c31307354eb62df879f10a14eae3679042a75309c4150422b845617e29d3d0350e9a411a9cdd25127354e962f3869a812b19f404a822ca7470e041d053a18ea2411236cc63b0c221b64336539f8b3e4e3a9cec45924854e6e4339368a7334124820823f20894e5e1568126a5fb00b497e53958df24d729c9c60b078113ee81e84fb208d4e4631e866e9ebf3d7c81d80c71f894e3e1b3817e9ebf3d7c81d538d84e603a29c5c4e326dd4e262bc817ea70f1b7c3354f5fa3aa3d7a9c2c27701d148ee91d9034a707167c0be538189d233f29bfc02d0c5a4bf49bed2f507b14dee2d88188a6f301848bb537780c222929bac45101394dce1a682dea6e3095c9b4536fa6d218040188869106a0f029b6c62d07ad4da6300865ca65b4bcc97f52fd88b6490a97dc61b07914bae37f85f8a5cb0dfc57246fba41e1bea962c777011d4a262ce817ca47740fc0f8902aa3ef191c0f048778cea21da8efc64d07d147560638f66914b18fc1f4489980b24bf2448c1311121223e3259288820b015c08248878c624bea43fc361258908fe33b823e90cb0d848ea4863875e4da2430c05925c9216602c932c90af16ac91d484d8b3e47da0d6c199035906ae0cc81aa87770e9c1dd43bd874e0ef21e1c3a7078507360cd81cc87b30ea41ec41c9833607220e3c19b038d212e1c391de87ab0ea41ea43db87520f6a3f8c40925d51e9e3f887a68fbf21643ef481f90b2215a40ac859103d1f8e42c88148f6321643d8479d8fc61e72402c84d1009024643f8090902721fc409480b90fe202a3d1c87f0f45202644788088fab223c3ea479f91321e7a19ec8990679203e44c880e9083229442047d7914a1f5a413c887104d176e43285da9093218c2ed484790c2176a2bbc84b0aed211642285769087211c2bb4841908215da3efc8490aed1e7e4218576867b1f7c19e40918f3e024297fc05925fd4c4e1ff931285570ec415541e5833e079295cc19d257100ae304802aa4f3016493c4785875e1e129b5c37f24010f9603583e4a4530ebc914519f80d6467a37fc75f0dfd08b60d0822c83c3067c0f041df833e077a229c3b308a507060ce81c0837f06740df41bd833a06f20eec19f03b90f1e1d783c6879b0ebc1e643e987620fa213dc1a304f5136e1da84da837706740dd43c9875e0f221e2c3af07892eee0348bbaa5ab192496a522780d2489a438c06d10e147261d791c8a6d311d41e4536784ba1b0a910c1090041147e1019344849b147c9104247848e0d0c12652eb80624baa9b2c64521a90b7621483b10a2a0b729b1c6770d350a5e30d8296a3a70e0c8e9536180be080c98347c58fc61f12162c2c506a54d7e2fb85ed0e714d763218738a4d749ac32e535b807610d49705359813602ea917c5a7245d4d5e0429355800e02ea5ddc19f05a62eea977d2ef0cb94d4e15a84ff19351a962cf86a4a60f067c98352d18c924b429a8c8511057226441552eb874e1804975534787524d1a9a7c64b059e46ca43cc06d10f14d360cd825303910f061d383c08397066c0e5533185a21cf297dc19b2662094c97d529d80d2067c169929ca697186441c5345833e4d129a4c025028a01e29a3c4f907b120c60cf82cf10614d161668830a687019c57453418df2) (ReplayFast.packedGroup 6 0x3fb61838fecab2f0284a59c4a52965561e3469586ab2b0dc48f455938f260e3aac8c36d015a0922ac7c35b296e21fc45083352b1b1e4c1c8558b870a0d4a8cbc6850972465ca66c68529995626181839284970d341255587814208e2ac2c36b02fd560e1b481b904460912ab8c6b90d7617e2aa0c37f2ae10b061f982c0aa5b18bcaa0552186b65482a8bc04d2a5951762d3945ca5df0fe49775371880a4dc29bfc3f926fd1a9600386a4a377187c8dd548d86f65232a84c4a12a2d51ce2d69508846b0bfc11a547186d651ca9e8c36928e1120e20a8482a79f015c9e753b7809a4eda0bac03127a102460ba8090a8670de4a1953f980664fe29d9c05927654c162059304a72700c49c9476b86c21daa912c5192449502e022940aa5a30ec4968558187020b2a8e7c35b239d0f3630f83cca793011c9e45419841a50628efc06d23bd4ae602392b8aaff0e04a85557d839e4abaa19c5ab286555ee1ac838aa3770f142cf91baaaf3169c2df548386da520aabbd5770bf21d7c13a91d0aaef074435d9216aaeb0c1c1c9557386920cfc1225571a3da0e72ab7c5b10eee1762ab6c5bf2ad748b43b855698222559e1c282d4a8cf0984132809328cd55961ad9442aac71a64124537d89fa1e7a160c0290c0218b416080790f321e5c41a9251078214cca9b42c18c5a00a430085490a7e4df41e042bf85820ccc15f484383ca062a19dc33b108555861988842aa1b16a426a950d0a050f3602283ccaabf00cc30783c0aabb017406f8157024d3da67b38f6903d63a4aaadc5150e7949b630c926caab3174c3bc55578e5a4bfaaaac8352aa149ae93581c8a71710249c55553810e02240b48212910f016444346c18c7201648db86c0a4f7005493d40ab8d3602ac34e55518c020efa442c8850ed1553e3e68768aa9b11cc8e4460d807e1832aa5c6112a7d552608c816eaa8f055c042460d8c3a09040de40ef8c1a0a24077553d8c3e54f2925d1b92495551601a8088aa8718cc367840503da4dc2aa0c5fd03e61972a9fc6e50cd954f621683c4aa771904102866ca8971844a25869ea1971b6c32190caaa731b6c34e46c18d820722a9bc04f07b154d61d783b1088d54ce167873aaa6306dc121552f8c3610b423983c8aa5b07bc0a68078aa57179c35155298c221b9c21c866aaa4f117c20683bea82318eca085317809604b498b55258a2a0b62a91c3b50762148aa90c59323d21da2a8fc37105720e3c3ed87e8aa3b04740918020aa37159c2935519875e0ecc23d55178b2252caa8ac5a7292a48b42df40d980ea0362a84c21f016a5422a89c3850b6604940c55511870a04440c3550f8b66044c0c4550d892a1e3c41b550b8b66044c0c5550986f61ad48d55507870a04840c355058b860354a81c7a710b546ee30f91bb079608ee0548182846f08ec1978236aa03445c78d83f5227553fe1f784071ded53f620384051e6153ee8908f0d082644b2a7cc1cf04c553de0e982daa9eb19e4229526fa4de072aa79c4d50a6a13baa11c59928461daaa78c0f9054d099e033852a84c7099c1a48262a9a30daca6852398b22518c91c4c3985f60bbc61c546d8ee250eca3654ef894652aaa36c2fb28d915de3c98576a9db1ca4a5754eb8b3a47123eac6b504a908d638783610d0e1d9444d889d0faa1f2411a54e9a30a1dc2a73c77b0bad53962d785570ba9344638787131a2146a635a91a90ee9538e04f817aa9c3164c33954df843e21faa6ec4d901d1536e1348352a9b30dfc8ff54d786c60c641cf52e5863a4b92a6ac367275d534e03281dca94f529c44d54d181f205ea904c685096a48223e7c2550f9e125aa67c37f23f953362cc8768a9971d64a1d8770a9934814a2154c786fa2b9211ac1a7046a0ce414554c586ce03ac0bd54c3839e0982a60c70f234152fe2c785430b7552f62a48758a97703ac277476b8d1a16643b554b989621a1ca5554b78b3248e2a5ac333051952ce2268464a96314cc3868758a95f13542998504a95b16bc2ec54ab86ea1aaca54c5ad2411529e41684eea94b075c95754a38d2e1a542fc54a186ea51ee2d5947aa93f0dd43b8549d8d6a3e329d7c37d275d526e3ca8504a9330c441cd5497a32652562d3942ea9271cac3ac48a389aa14cc39484ef11461dc2a48c2f70719523e0d782a0a91b1ab43b947df8fbe227aa45d1e70ecd52260e982d4a857165c3ac942b0ecd50b61c687e5232650b2a43d1cd0ed152163f18460a51f4a3c3b854838b3a2d4c0bf803d014603c4010547986be51e2a40c64703bd51fe2ce817ea8fb07ac832547b8e521dc2a3cc28d0faa51de44d8766a8eb465c3b1547381f20a92a38c1af054551be1b29436a8db1c4c3ac546b84d61cac0e282bb0fb622a4a1754698b5e155c2eb546780ca0082a32c70d0e1e315aa31c89f28c3207c2dd545f8e5650f4a17545da85e1c34453919524a5516e17a872b285e1c342a4943ca8b3165c3395209a4121dcaa2bc5b1237d1f8639a826b0fc1515640e8492a8a716b42269444a8a319fc232544f8cfe0922a26c6b50ee55106a208492a897179c33551a3a3460a32a24c8a7288f465433954458ee6207424b54438b2e1c343b35441903a1dd2a1fd2050ecd50f63ac943b8f1a22a2a1cc82d09d51f863f08774a86f0dfc1d054358b3a4e3aa19c7350ee150c62d6942f86f2))) (q (q (ReplayFast.packedGroup 6 0x4a7c232469584460da40d7869504893d963948cbc9d7f474c3af87610bf102ae2f385dd06d202aa4b0c3f31e1d1196a988084851f08f40a2921706d20e843bc82230db63714acd423da6d605120efc27105a905160ef81452bfa0c5c1859620828b3f8c0a2877c844f12e4232414586d20e840ef830b062e0c640a293770b661de439e8fab047a0a3c113423d80ba018c11e8b2517ee2a9461680750e5a3afa11ec23d2b7257147b4423d96762dc45b2872d016a3d92113d3770b0a0da41a98227061616cc39e8581062e25841d0831925d608f4a018fabac1a4f647d59207ab72481c5654fab94f22cec5b8872d02063eaaa01c06300d656d437586e30c9d4dde0c58063031905160ef8317061625841b4831926ee500cad08dc523ea0d4c94180f502f64ec4ad08961028956861b480fd014e05ea0a2c22506d254a4941951d01ea15847e58eaf1f8a3e4c7eb81eb028a29e2a94c085253e00dc0bd540386d2077c14c817b1b8a500a9eccb25240e2a929bbc1df06160da418c834d04e60a3c121937727634a8c0c35377824e16ccaf4496192c226d4adc8914a53f00d40424f3b9d263cec0658f6ea52f0da4b1851e39ad238040fd8e0ca3a33a4c74780c11dc9408e38b82a29ec719842fc41dfac3a077c8118f6303a606bc1b48271054258741cd89dd2a2633bc8e88adb0ac214fc3be901aa3a309c407991bf0b0a57ca811c1df035e3d8c811821b0c822e74032961ea0470da41cd81df1ec627644ee805f204647440c392a32b52478a8e8d297035e0da4b0588830b6647440c65297835e0da401b80352c254746a8e92832b61408e7b1836907364ec494f8c93180a542c6778ce30e6a1ad481141df9ec60da41cd89dd168a37147e781df04e20d4c8e882d90c9607840329506a3a33f3c0ef827100d207843208fd903ee07ec7e28eaf036e4f648e841df8386077cad0864103f63f627b1c369073630144ec89dd2c6a06bc1098f63192609c416b93d10c7a1be430982270bf13d8e1b4839b1ec62b6c17a8fcea00700d40434f6386d20e6c6029635035e084c1088083199a3014a858cef26ee338c396853d016a12ac1e88f631ff6400c7fe92970c7a54a2b1ac369073627745a295b91b8a3f3c7e58c9303de09c416a8eaf00ba474408595f2ac4f58349e3805d000e0024b138126ac67510c67556318372184c151562f9c5239dc0fb8de89f8718f439d4ead80b64a8a755ceab03ea07bc7e14eab9d5a07a4755562d86f651eab15c0751b0958a635a8d44a9af1de4a6b56278b66569ab06c18726af016c9ab51d186d201748e88084a06741c476e81f5206547460db960c9107017409347a785ea2b6a35dd61d19ee1aec18c831706162c445bb80750f4e0dfcb1342bf8fb60afa3d3d6290446587467b86bb06320c5c5bb8b1100ea0da43d38dc51d5e474402f8085051e00d412147a7ac52088cb0e8cf70d760c6418b8b77162201d45308a5d242e097c3538275016235746a386590962035e06b86d50f4e220ab14d61d19ee1aec18c831706162ddc58880752c4f0714ad055f386d20d4caf980fb250502ae0db82450156090ab12c009024d1aeeb0e86baac47076413046bb99ee0da435cc381073509d6ac186b90d7609d4ab8562183ba534cb0fc069030d09d63af8274aaef0e048c74695ab061a54abb529f80be4a7a9d8c05f276152260909488ac3b0e24afe561ba34a351aac6d58d114158661b495cf015a0a6412155838d2e560ab0bc0a704855856080818aac27478c1a682a0ac2312ac06b560f86e20bb41c7560d806e0a82b05c27301be0a820e2c1c5198958261ad8766ac0f15cc3b8425184a21dbab02c6891a69567e0d4959f2c0712946a2560183660a82affc1b3054d07165bb81c5186951362d6944cabfb1df47f155fb80b6018c0b655f982c2062a8e1c369070e53448e180a3014e15e42bf884b2bda0082af8c58d2389089e3b0822706a553c61b593bb29a2470c2bc858d0ece1c04a3894f1068e57c23c8c79101ad48860879220ab870d6cae18390abef016c04455cf815a573aafac15b031557ce1b48353054206dc94142518672094415d55f1831a57be01f8740abdb09cc8e855db8172576aa15c70d0a9250aaaf5d4b70fc6565a11dc0fd047557a60c680932b4d579e38b82a4abcb03d407e8020abc70c1c1778acaabc30c141778b3aabbf0c141838a78ab2f16643469596abbb54740c5445188a2569aa9ac0852a69576e05b8020abb303cc01051dd8316477409355d78e1a409a3d8c7b10fd957563438bc4aba709cc010427586d247448fa82750bf157462cc868d014252dc44e88132966338aa5ec70d2979573e2cf8182ab9b167c1b5884d02fe212c35295cb81ea00823c8c7910fd9572613095c104c9571e020844aab7f05fcadf8180845747d41158352ab8b32cc05a8bf6ab871f9c8ca9564a60f019498355c180ca078aadfc03d015d56f61b595bb830205fc01e8740ab7307147e555b7835e0852adacf411faa03047b055b381963d02ad8c09323c556be13a8352ab5b0ebc1d88440a5d7067414d81b925d556ae2f085dd0e7d092e12582a8ab370da4acd55a9844a02eaad3c18b031a018c05d55a5810a111294bc05b252d568e00b8126ab433abc7e5805f03b9567e0568d32ab3b13440d490c6ab370914accc28f06a5) (ReplayFast.packedGroup 6 0x5164675516789a21a148b39163a2c6483c9b153a386ce4e8aaead62b0d0a5752b15d62b17b559f60e783152ad13d8e3328f62acf7187434d56798e5a14cc3ac5677802e004405d567580de05b2b39c7131aa53106b398c41189d59ce17d82e919250a2e135828aace3073c1c19216a3df0dd48f7551f84d6547ab37d50b0e7959b61c385ed0be61af4b0646c585de1b12a8fc2e32a3d59ae38a859701da51e2b34c5ab0b5a34faa37c77928dd599e1ab9652a9330df4a4c565784d6595ab32c35f2999598e03f821a8e131c2442f5661833a067c1095629889a129424b4c23ac5230cc3558c22ac531ab4b1451ff870247fab2fc1032521597613b82d8acb70e04b2cc3650741595e3958250acab30d466282f11ab9594e1ba963caca31f94b27d19328f55936395949eac9712c42495649a866355a3d2c7a50725591e1718cc2ac8b0dfca4c471186fa0c441ce47058e0a1c442ed56438c7e17e2b20c34105b131061778c40a31b0e148c651f38df247cab1fd47b1aad58f617d838eac772e8c1718bb0ac7309dcabe422d84b608b2948c3790e6a4a44a195635a40a51eab19c371071d0a3613588a711521f4c3ed878d051a0af40988758a797011c9e5562f8c261c62b13c05b01755896004801101093d963958f64ac3f324cb138cf4ac07031475755cf86ea4692a5ed1d12c4a02ba975d193293d08e61ac8238a4171f1c11c46c586e21cac2d686c4835306a4b018d32a3a3003c00280ae85771cac90540ababfa02acb1782bb06c60c6418b92eb29923aba055d5fd2c5e0b8415d836306160c6418b80ab06c252f4a648eaf23a201d4ae754c9870e58d2a5ed61f29922c12055d62f06320c2c17080ab151e2e8c5e694310e5622a43c694bd17a158beb1795fc8f4f1e9cb19563786d65052b1ad529017201740c3541581f25054a6855e3abc615442a48d0cabc72c142a38ae68f4f578c3d35633abc6324ab18c36324f958be1b5927d057558ae3468d328a0b15ac282562786f252a467143dd87ba11229bac229014a4dd23b2c2310ec9588630b8613054d587e565943115f958761ba85ad071e4614a1756198efe425ab09cce32bd63362b06c1a1033e0982b05c2a128fa06f2b00c61d0d3952a635584b1295157fe090811b004156be3af95aeabe700f401f82a6abbf191c0f150658e8a3f6215dd06505760c2cafe55b9800a02ea15dc2bb06c657f215dc2bb2bf908b604c822c857756e4055906505c20c6418b8381030215e49bb81dd2bbe01bc15d55dfa0ca0c6418b83812c4e3abaadcd5b92bfa15e4ae5c3812bd10aee75782bb2b964bac53c8b3b06c2573e395942b16d556e6adc95fca5d74bac58855b9ab724194ac2829d07023f7caf485b30e7a15847f087471fad572e547807516394746565807516753cee8e88f3b017a03147a855c58a92352a11dc59f06d608eaae0c6f91a1e1c5aadcd065063257f2ad8cadb0a7e33baad4c7950a01567e1b580fd2c01561e1ac8390aa630dac2cf93bb109a1a94ae59584a0cb3f8c832877ca94b16ac39a94330a6a1354081949aa82b51f4a0a82a0a9132ec4a398ce2a9031caca15547d854218841525467894a12cc68354458e4614aa3e7c37b016a1ad42d684a5089a1f3aa01c80f1056118c2ba84eaa7f30e14a4453d984e2562a8d4c5ad23514f4e1b09442846f02843468236a5d701d45bb52c38426086c02f8b9ca52f03ecaff47d786ea0e42128c37723261f5c12887dc8fab0dec05a87d4a40f11649fc425586f61ab412a476b86c21dac9619586a31b16cc092818ea0cb0e048c64edb870247f2769c1f720c93b0e7698ec303ee3b6a8e9c101029d46c6a268d449ed315c441584ee81ab129405a80d49dd31cac7f0427584ea40fca3e8ee884eb09d40f981f920553afe2d694448d774394a4090688d2b0454a524465abbe2d141848ada85e30ddc8d842bb9d5e481c03a8aa4851f3bcc83481eb209109d676281ed1da106de1b481b72c2d08f62f585f10d79076e1c0839e8373160c051809c815757f41c080aa828b084c372808e815706e4055961d047a051411181db061e0c340eb8adb08ca2d143be962b23a5076e0dc80ab2c3a08f44ec89dd028a088c0ed8647051e09d435e41db847a58740a2822304ca324c1bc81b913b227747b48cf50d2a470c19341b9847a587405589d913ba05140ed827103b2073c8e98ebf168a1df40dc92972c5d076e11e961d015627644ee81450446324c15d869504ea57240ed82f113ba27648e142f1968a088c56d846500ea0bc476f42bb847a587464983790156070c4ec89dd028a088c35d8cf51ed20994353872b0ede229c45491950fb6470cb198adb065a0bd415d4f69847a0514b0e8ce30d5612c47b440ab828a088c90b92eb2c3a08f44ec89dd04ea0a3c6718cf5096227744ec921704ea088c12f86a70d7a3da432180ab06f2576c649827302360b7a975d61d047a27744ec8145242e09d467a822304be338c25886a7241e3da41bc8c9304e20b5c3218ebe9ed3338c2d680b113b227741b49445089a3364ae780fd01ea576a147c7611ed108f611e828f033e051411183692b424f642f5864725d6519c9e98242a7b308f40a282232c320c2c18b828f033e57040f195c9002a09d426895b52b3e3f52975c0f52bda3eae2bf95849ed319dcacd446586d2)) (q (ReplayFast.packedGroup 6 0x170c9198392ac7f005c00480ae9e8f117c7a35607833a581a72ec1971cb958ee0f98deaac730dd4917561f881a4452b0dc3b50bea17ac39d8520ac3357940bf5617876a17d42f5873b0a55580eb01912307ea4502b03c1a1048958161f98f10ac071004206910cabef16442c78c148faf0d6c3eb55f38c3a1a8aaf3d5f30e81412e26c904aa5db186497686a2abb349141e3528f8c2a0f2a161c379251e0b0aad9d185293d5666acc8ad70a7633a2accc5450a5e2b62ab6c3752845092e023824a942716442c78a12aa57169cab653dbaa2a2ce2922c36b01fa01040bd4b3bab662cec92280cd1d1d420681e906303d63b9a837c59f08f5414e1b89234a05f0674817504b84e64f6a5a1c5dd2a552c6658c8b42a06300f4aec502f833e0842816d13922a6100478c43c58c360f127b0c03705513b362a78ecc9df7018401c80889db33d84b018fd49d9b14e42a18b029d8f00e4afb4295852a5662535ca6b05de29b2761cecd1db23b1c0f681f91d853b6676681fb03e23b0a763cec703e640b2766cecd1db207a40fa8ec29db341bc0f58efa9d9b412c81881ef1d993b2e8298ecb03da07e476c4ecb9d9607cc8175053a0a63c9c0f5908084970da4020804504955756314865c869b0d341a182a8ab673f54ad98eaeaba714e42a18ce8ab73044c2ac8522a723185c9c855a380c601940ef559d83d23f125bdc2ef16f556362c9859119b953c61b591f52ba60d4aa5cc81f0b8151f62f485dd0e2d4d8e0ce81a326c5508e1ad958d2c114d8e2fb85e5204547a6ab2835b23d146c62a791b09acf359c3ee51cb8b2616442c78d2aa363150c56b5167854a1be4881d47d2bcd15362a68077097a105a3c8c79107253e2e37582149eb3168c2804e91801e568a5a3c68d06c2508a58ccb4706c22c625a1cb4328862d1a72ec193119135761ba91b528f5355e2fa85e30e39141628286729aa309ac19e4cf5a59206ec0bd4cc38c421c6263bcc772ce6321263bc70f18ed30ce7c58f790eaa3e3a5edc311062e09ea0d8c1b12c2d2f3605380f702f52dd61688322967749147724a5b94b603340678e9094b73d640648ef89283001cadc487b82ba062a432d62511051f7e01c80848f8f084c10880830cd51aee1749108846b16b405a967e838b069c5a241a98e562cea05fcfe3274606a417080bf1aba33dc0c88375162208d41cc8d351aa612e42ca81c5070e351ca8584d12cd246942268d591cba097645384d50f3d071667b83751aba30d4356825d0f8e071435d47c785c20c6c642965506ae46d212ecd53061e1c6c642871321d108d61ba8bdd06b20e343f291932c3502fe0d482e127463f8c12e9693070e02fc0c8837506b60e343f287e7232646548d294cd15fa347ca85839927762f345ba8c6f062a08d205fcfe32d264e8c0d4825d19c616b425880bf0fbe250452d80b12a2102fe7f193a30352097467184b10d5602fc3e3839922cd1f1e9d18fe3017e0e643e3425d85c233d40c8837506b62c3c12e83872a1646d4b1f425d86b60dd41708c33071a46c43f241a9a74606a443d825d19ee0dd4b498d47234a52a4457879310ca29845ee960506b24eec1c68c8505c60bdc6628b7714675444519967c93b31c54075947884bb097443281a88fbf0e1ca858cef19c627644ee8399238633642688ceb189e16642268e5d09aa1f7c9b14a598b3e03dcb4647ef821658e212ed3a310f606a4b4983872a1609744a0835b0fde32cc69f8b7528664814a7847ef86b60dd48d294a9115e29643f74b7586ea32cc69f9691236a50ca4a0cbb10d0e587a12ed693274621ec0d49511237e02c405b857914b647144a0825d068228ccadf425daa2255a4b3e825d2c3243943558c6f05ee2d92519c1a32d3d25064a094b91465296e5d892b719c5296634395d52c764eec5ca487ba7463f8c43d8cf703222c4243dc1a9017e21961cc959c8f8f33640c88af2817f3f8c9d18a5b1762338c52c86870d5612c419a86d3239621ec05f87c710c9296e0c88a8f29722bf252ccbb119c61a1ca5441a9a7463f8c67a8a5914b606441ba8b0f1aae330c5ed839916ea470c0d484d12c0e440a5bacd5106da357467a8c332c92320c07c94d1238a028c2bc96a1054206bc5ba82eb2c315a861a395a6ac930d6c17194591a8b473444b4bdb9986357467a835b17b65a841c3950b1a8a5924af588af1a661e4c9dd960707195a865ed8d5d19ea30ccb0c821f2c0e21fc9dd8d329aaf3f8c9d18cf503222c3c6ae9513237e355c2bc85a1238a351464196a1073234cc0d484d11aa216642268e5d28b213543ef56a1a37e15e48e28c831a8a54446ae8a5b14b233d45ed94732bd630cc699969f2cfa586417b8b74ad3f0d0413b884d2bb550eea1d875aa417482c43d4235846a2d92b4ec11700b605c2a35c2e506f651aaaeec5b32bb95a6e1cc8c64ad33516469d5697855a07328d8d193236131de3868c76ad2b069c7e256938d86308c872569198de0b8c659568f8086090ab02d5d52c0a2f72b46c0a902f9591e088816eac0f591c6414251a326581c128568b86b61da2b2bc0410e8115ce8c996570ae650bab44d1d120051bf632486fca6e74dcc13056878e5245d22c1c71b204d11462c18450867b087c1ae833cad0b166433956838d325642b40c43b265559fe35a9628ac57001c00b80fea6c7) (q (ReplayFast.packedGroup 6 0x1d7c66152e7987205340f387610b121d7c2c2857f033a0ebc31192e70dfa38543a293b4a5cf4b9cb77862f009a1d7c7029397276b330c70953978bfe1d143a8865d1c2a382c36486431c2e38443bc92ef0ba6381a973d6ef009a219c92893b51c2219143218e051c2a4db497393131b62382c0b093971b26122c05e8e07282e361a9cbd25124ea13d49cb53b5a76e364c9da9401a406381a9dac8670c5e4ed46c380c91b894ed69288623282e50040498e0b1c0a4d1c9da80631b61480e0678dc49bdf1e5c92892f724e936ee031920299870a6c6614c9b8ec20d441a58645247e097c3634c39829a082c7064663a82e54bc12443db80f2051c6e9439d8ebe1ce439d84f5055a4bca0a6c14d041208620a6ce0107b608241a2858506960d3c2c3819d0c2e590c0a686610c7a198c16b8dbb19361484b88839d187231143af8345069e056c8814c9bae2237bc64d932d8e523a326f7c72b1d19311692a8ac105de2b4261ccc3919120ba46224dbb833a185cb2185111b7505360ce86172c865c6470083db04121d843af96ef0bf238146f783f5029a38541a7834b05ae079c996971b0cd21cac4d3571bae2237fa996c2b30e524bca0a6cdef07ea079c3af834506961ce439d84f50a32046415692f31be6053446686692e1e37fa979d32d24e937be0f3875f1bde18e4b8d8e3d0e721cec27a8519055a5c2c97f92f32a6d5c6e6f7863903ce4c2c3e18805009e1ca471f83d92e220fec3758e2eae3308246b457178dd63612b21c7610ebe0ec4b2157158ec216242c2857f1c7a38b41d886fc828705340a18da2ae27188cb86c75f0e2d5c263a98d80aa4f1d14a3e8e24a8135564b7b4c0f8d56303a011c0230bfa549a9a9c45f077d36be3a487171ce5369e3b092769acb1034a044cbf809a0ec43b0875f033a5bbc2fc8621197e5c243a185150ebe16142c3873b0a4932fe65f875f1b6a39d471a8e7302721d0c01480790a2a1e647308835260932fe3af8cbf1cea38d43a1840b0a2a398265fc75f082a103471e87bb1c65327e200840d1c590f6e1a7834b05aa08240f385850b0e08647e18d650c4e1984331863b0c7e14ac1ed97111d190f6e7508351069609841a782d51c0238141ed8dbb193e4d4c6d74c9f8566218464f88750d5a36da1edc351069609841ed8daf1bf20ad427f88750d5a32fa1edd27f0f8620141ed8db090eb1ca45fa43db856613fc1ed8cbf10ea1d3c3558da7086639926ddd7111ca236ce71f83f51b0935960ce834f06960b5410482190c2e3f0c3b0875f2dde17e410c85850b0e0ec4295834f06960b54b868dbb1aca36cc6c18e4f07ea38f26d9c9b105660adc6d94d659aca37c41fa8deeae1b0ec41a7834b05aa079c1f686692e1a5c446ff85850b0e0ec42958e8d056626c639489b0ae230d141a5970f87361deab86cded1b66386c4308e269b7716142c383b10a560d3c1a582d5134e27ec39a8e271bfa0ac46dd570bae1635e472283f51c655c2eb858d6f07fe38b2b85c3f1081635ca7e1c75f1f855b96b728e272e131d4c74356e58e9a5b92b83ce5b2e0b1d3470e57038e9a3862b80ce290e9a3a32b7fc5171f5d5b8eb7396e2adfb5bf41fc84051c595bf672083f31c5d5b8eb718e1eadf71d5c722486390c60922b7cc6210e2d5bde3a6874b1c3d0836700874d1c290826104820d1c1a38043a98e130c421d3441c8e14adeb38443678e06ade71b3c70296f18c8a3842b77c7610ebe06741d786230bf15bb630284e108b20eeab75c24f0d8d5ba63a68e80adcf1d5c3a58e26adcb1d1471256e38e9a39aab70ce471c6a0fd46bd56df8c0217fc71d56dd8a22131433e56db80be080c04441ff80be00e40ff56d9896a1a1444243db80ae13fc1ed56d787de116430383d700020efa935c62f24d55ace1ba85932d6555e62a1858f2af15b561b0868711095b4e1779632ada316c41c0818aad9f00a430383c0ad9b10ecaa252e3805207ec31692e326d140ce81981ef03d23b3ab65d0d321720fc485456c991f623fc17188f6ad8f07a483456c5855a46dc97f56c380b6021a93ac63924e95b0631891aead7f0a1488e41ad806606b2a74c3750b5653a43eb54b9a972527ab5ec4bd096e33fab5dc7f9078555ae2d3956a8cab00cc9fb865507855ae62a785c2abbb0e04aee56b78b3a060ab5ac26b2cbd5ace1ad95792a56214442d91950f2658243a4838e8ec72234b0444578a861c342cc84d50b4652fc42788511056465427587670ec60cc422b8840ad630d949d756af871e48cc2e156ad8c7e0f8ab55c2fb1ab958f61ab963cad53168c29c85bea94f516438a94a6ad4f1ca428455b586f654aaa33c4b728cd436686c95b48583013c16047ef862a1fbab34c5a72cd14a5e18d9296a89b0deca26553b8c2654eaa36c02720754d260179348a72f018c9cb48a38b56228a3f0c3790fc122461d38890910b164c4424fab86ea51b214ac2991f560a52b52c37917dd5a8e78284051e4d15061b087668a6f14dc4fd852f13e914de29b8541147d412e079904aad433b940f590609d2b033c0638e949f0f3c8c0618f86ad3f40bc33756938c9a17e2b48cced0a5e33cab46d1d1030159fe5dd85208497092c1e35605ac063c14b028f2687d317741f454b9a97222b2ab5d56b0b8159f62d3949eace70d1c19f82a2acab169c1ba9236ac93) (ReplayFast.packedGroup 6 0x192c0f78df4ae030ef470656f98ebe5be47095533829a16141a597008bff4ed47098e771c2a382c1de8e0d0bfe4fee6f593e98ebe192ca9945ff836a5c9c0da814d1c0617fc6ce93fb02ce17749f497251ad15c9e2c2834b0fe6494493a84f50e7a0b440c557239c6a36949c987f3236e4944b9386270c96190c6fa8e7100b249d493c84f52e461cf2b93c75f0e721cec27a82cf24ea37d2b92c1f307395c8e15686b503995c8601c829902c65c7eb1280fe9cef39dc9da83bd1c1a5bde3a28e129cef0ef473b96f71cc1549e95c8e669cef549c1de8daf1ced5c760a685850696478cb80d4090315549e3a68e00a7df1d14aac93eeaa470b5c0f7924ca81300e421d92e0a7f7010c9fd53efa76a399a8efc72328125c02719c43b02ca022a6bace770e8a3a2a1ded3ef0872477c30b81b52a465c341de8e331cce35d46d193fd0e92387a6bac635009e4e4c3f992510e520f621ded5230e8e477ca9193ef08721c8c30b970d0e9e4c4c3ff8835036a38ec71283bd27fa138c6d443bd80525b3c1de952708aa35d2b8bc7471c255c2e6ce829f1c25548e9f784390c2e5c340a687610ebe16140ce8e150c7a1cec39c85f90cda548c37582d11c16384c3aa9096aa4f39ec731874721bd4c2e0f7930aaa4b1ad43568d08a3bf477c21e93efa7de1bac70b53ef829a19c28efc617029a5c5c8ef8d810ce219b421c863d1af21d1c6c151df8c2e5c320dac3ed036a477ca9293ef23925c2ca938d6f2d2636ca6bac7610dce1a6a6b7cd6f07f60fd47174d6f9aea0fbc6b75527a3be0fb49f791c9036a5494b858d731c5a101c72096931ca14fbea9291df036a0fb40a693ef0ce2549c9ff8e052e3335a4b89c3fb1c0d4fbea9291df036a0d141a5970b2de64fbcb8983a12d27174cb4957139ca25c26375877aa7df0534a9296f323be06d4b85970909924fbab84d1df2a4a5bccb498db2ade705342c4857f08fa183423d56938dd61de2b00d5631ae639042088e44aac7558c6ba83f71af1558e1fd83ff1ca5549e0a685890afe549c9e4847d0dce1202a93c351068a558aa92ce0d23be06d41f68511193f327c6b983f31add505e37483a0a4bf497c6ba84011c81477e8ef834b00b6161402e818ea3bf00e41f6814d0111391e7238e3507de39520dac3ed036a505cb0041b5a3be54942098415029a06d49e496ef2d261d343a29527276a39643318e66ad2716141d8819d0afe1d842c486230dfa05349e48e6b0cc6396a0dac75f1c6638640da8e3c9c331d343a28e19276a38eab00d5251ade0fb42885525a3be10341f68d69282f053477d539783361bd415b85db0f8a07328efce0d0f77067430b964284131d7c32487ba84034c94a9291de829b05341048e04829b05340fe8201033a389c3109396a80f012c09c8d64a72f383470087531c254b8e3b086c90d961af4708526180524e72713c7610ebe0ec4b4947fd9c3238d43a98e3a84131ff4104814d040235ec0fe8d6b0ebe389c3a987171b01389e0a6820104121ff46bd81fd1ad61884b8447fd879e053410082091c4e1ff41f685112dc136be1a2834b0ba60e6c3be47fd829a080471387610ebe1ff431386350c6239d4738873b039e1b1a3fec14d040207f47138e21009e079c6d786210c4639cc71a87490eaa00a473a8e611bfa13d428c95370ffa36d26d7c14d040207f47138e21009e0f3c0f3875f0b0a161c6d78e3500525c3473987491cea37f427a9537100e1e7403c888f0a3204e46da4daf829a08040fe8e210ebe5bbc3258daf1ce9389e0a692612dde192c71387530e9a5c4c74346cf8d9e3842713c14d24c25bbc32581fd2a4e389a930c14d03fa3804930814d03fa079c70182c12572399c97181391b721d34743933d8a3237f2971c401009e4b8c36497111d154ae63af96f8a4c305340fe87531c0137f63af933c9b1f010ca034c39987237cc9da8dfb19861d146fe4cc38ebe06d261cc3b10ec216242c2857f033a1d2c6fe86fd0c421d446fd414d829a37aa2ffc3f327250536104814d1ad106d632485150e71053661c81b5236e219c2ff81e719860532120c76121be363c120960099871004026862f276a384c3a29397073a38522ffc1b5236e219c3df8835187218bc0a681e70ebe4ae4a0b96f319865bbc31183af0ec216242c2857f033a49842ff8e4d1cce1bf43a58e86a82f505cb79d3b51c06382c9828e12aa5f38ec3a88e32a82f144420c8e04a5cf1d4472252b9836a46dc4338c390c5e05340f383450afe06749da92e7075e188cb77952f24c24ae4a0b8299030554be2ff8e12a4c3498420996f30cb949863b085890b0a15fc7208e590dfa4982973c14d276a06d48db88670f7e20d461c81e72dbe4b9ca978413081a38baa97ce030c5e197401495510972381a973c14d276a06d43e1879b009a30e497384211c094b9e0f392e71aca04a42b385d31c2d4b9e7168e3b0e8a38fc71e85d32ab60c443be41b5987205349738413082a10342008e0b276a54bc0da8e03075e0674b8c571b8e8a3a02b8cc7610b1216142bf8e051c261bf4931552f9c06381c95cd2b90cc7011c1a883450cc54b9e0f3814d18724b9c9dbc62f009a072c156875f1c064ed470993b70e8a1d4470a8e0b0e76556c9cb8e04a76f21a443588350f364e4c6b28d9d0252010c14c80ff01be36c40998dc4a76b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c0ce83bd0c8a17e435e861d0dc639f232fcc5b1935191e73d87451986437a1dec19d077a191c6c68e268c8f05346f581f31ad218ee2128efa877b0ef4060819d1c6e1874243ce192e290ef61de83b1036a1d842c485850afe06747088e0f0c5218749b486fd0d9238548ef8e170e964fba1dec1b5029a21a441a8e0f0c1a361c016955108aa1cc43748e1682eb030472087bb1caa05d40608e410f7639541d887610b1216142bf819d0c421bf49da970687471d84af941759cb21d143a88e5b1986394a060c0c114e104e63b0928081831d8424380c10c761af436f8e168183121c70180c108b2116c09c814d02ea183436d8d9082eb380c06084591c1d04e609c96f30e6239bc0ba83a28183383409c96f301821cc424383cf036a05341a88345074605d404f8249077a00e490781bc877b383c22286d119fd0e8e3b0835106961af4361864704bd030670684870182380c09c96f3036a053430081751b26122c1598d230ffe20d4aa883bb00621c34b854175829a47dc6c38deb007e05d409c83cf029a07cc0f88d691c02016c1de87de8183121c70181750cbe03040da814d0ebe383c7068d930c0e223c8fb87f31bd649440f981f124ea35a470084f507464d74932465f890e1b6c70b44879c2204e4b798e030912121c32f8e0f0e631d84b3d448782725bcc70184870d921cc43778e03029a183444388b388b6361a443ce030912053409c96f30c3a383430083cf036a33ec22288b300720efc0df8835110d22ce0a6860d005a361a443c4890c6206d40a6834b0ffe20941eb84c3009216d43ef91fd0ef91cc609c96f31c06121c376468188b6283a243c61709121d84243869b1c1e197e22c86cd1a41121e30b81b50ec21d7c0ce86c90cbe116422d8e0f029a1834243465f9a4233ec507865f0bf10ef60448169088105d60ba8e028567014c245936c8483386471e417582725bcc1d481b5029a1d843af819d02ea00c412086070566185c1de845916922d844848905077e17e43f986270c7618f432f8b5f0d9a1a047408725235d0ef61598617048205d409c96f3036a05340ce970d0ec21d7c72c8b5b09d222cc5b7890f0d0a17e432f8b6c856709040ba803102725bcc0da814d056618841de862d04ae39642748b6f16b21a149b74257a73a095c6d243bd9caa39cc22c84e916b10ace120860702ea00c409c96f3075206d40a687610ebe067415983bd1caa11645b08909120a0efc5af86810bf21fcc3668627236e39c48d792710c8637d473a873125fd0ef6159824102725bcc0a68a7108b21b445af42b38482181c0ba8031027206d43af86c91c1a18b432e936f10d213a441a939d056509060ba81392de606d43b0875f0482395c30e869b0d92221c72a862d26de13a4159c7171cb109060ba81392de64ae412082b3029a116c5ac84e91cf60ef436c8e72848304e4b7992b902ea0534120845b16b213a4709424182ea04e4b7992b90c5a03ac0da814d068a0d3c6b0939309d21d143f98b6f16b24dbc928870f0d92128c597824124f24fec1524da58c5a1b449b44d8d8c3a383a6b0c14d1cf618346c64b5b969a2ce63868b5482eb05d4538c1391c0d22ce5b0870d16b1223e0169352910f1b9472f417582ea116422d82b2890f1b946c842b3829a361c3068e0e82eb367409c96f3079e06d40a68b4916b205d49fe9721088905d609c96f3029a2d843868d9d02ea053409c96f316c2165c0da8b49053e0f3c3b08d610566111473981650c5a29c42438e7b0c1a187434d8d8d0d924dc2243c6010c5a1b4432e886910ce20d4928939d2dae0004243848507b21ea626a93df29e50ef673f848916ad0ace712814d12121d843af834b069e067430b85f90c8218f416b8dfb1d0e0acc59c4175829a04e4b798b610b2e24240da8b49079e1d843af858506960d3c2c3819d0882185c9fe85f90c8218f416b852116721c345ad8379114504e695c9701027214b4a9781390a5a5c040ba83bd079e06d40a682c10f52223c5a684470072221c3a8862d1b521fc43f99251268e4f1c6dc488f89c2138c6c088871b511ea66fe97008bff1d444594175877a17fc71a81390a5a0f3c0ba8447036a4ae47398d110eaa13843a38c571c4239d414c97228bff05d409c852d079e1d7c2c285870ea21d2c95c8d811d0e07cc4478dfa82eb4ae409c83bd0bfe38d473981750eaa38820bac4e10c1614b41e781b50b0a161c4438da502ea1fdc3d48dbb0a4636d427c93350e1e353a6ddc039029a4f1a2ffc139007206d40a6862d2dbe17fc71d8dbb268e36e49e38dfd8bfe22cc09c4dbb836a1ffc41a81751b52221c459c7571c49221e0a697208bff1d4409cc5ff2df204e444387531c3d221e09c96f90bfe22cc4434d95891e2102459c5ff1b5d221e3a98e28873b217411a41399cee0ef473a8e610ebe16141a581390bba1ce428c818a827339dc1de8e750bfe38847308e352df206d40a687610ebe0674b928043073a192c99e8dfd0bf249ec6da8e331af604e4b8e83db92061564459439d9c4206d40a6834b069e37d41ce8d7b087650246da82d52e3a4fc21cec059005207bc1ce86431ce2221c6ca8dbb0f2e0f6a6ddd1b724a2216497f92751b6a0ab427a815b1b755c967108e350e0205343b0875f068a0d3c0ce82a51b4a06fc14384e9001a00e459785f91af6) (ReplayFast.packedGroup 6 0x12d451b467d894212b450f46638a9e236a323c4c72b59030624480c08c8b49ec05d463b89d20f0a164c0352b8d0b1616482c48c4717742f3869e8c43017c99c45ff8c061972243c15d1105120e1b39436853f167414dc5b10bad07ce7b88ee701863f5a0dac3610d0e164c3b4414da8ae59ba0a1c619256903061f79413240d01b601983c0808f121c02380c11ca601b4b77814d279606d470e829b1cb21d443a38142836b1d3c3ab81439cb618f472a40c1829a01b431193c906a20d142ff806d0c42050c0a693cb05360a7cb7781b5086210bc20c80c100da10bc0a187571c1903066cf8e211ad6386cb73864b1bda120c0f980c08c4f08842eb4143890e06d431d8143044239b20a1c63b029a188414f84871b4601b49e5829b1c3e5bbc31381b5239210c42178419099635e47308e450e62050c01281fb009e398c03c85fd0f3621acb71865d0c861b2c732463b829a01b49e4863b029a188414f84871b4601b49e5829b1c3e5bbc31381b5239210c421784191af239847228143004a07ec02780790f3621ac26886c90cba17f473186e91cd918ee1a8834508ea11cc1244621890e01b428896dd0cfa131c31087791cd9188603696dd0a2210bc33e84c71c1a1d443bc8e8a8bff55344314487808e01b40a693c90cc6381a16cce010eae382a0f8cdeb03e23802120ce4b1d0213dc73240cb9c0a385427b8e0a808f01b4311804724b2382c036862301961d7c38b87511c25032e023806d019610dc70640cb8a2201b2023c0471ad103063cb96c51bdd011e0a680471c1e18340658d86808f480c6b4814d00da4f2433f8351068a09240238d93018e3712023c14d00da4f2c02383af069e161c0ce805b012602148fd9221206203a2045c5932b6901b644787bb1c1a067444782d91c4e18840a6932501821eec045806f00da1274b7981b504821164709848723c60b3c931448796921d142258cc31c290e8e0ca96b28483067444782d91c4e18843dd87fd111e0b640a69325059e090216cce0300da03040da808b111e1eec70686d124c220d443489048183383c16c806d029a1834459819d111e18743dd80c1090e38d216cce03111e1eec706808b005201bc44787bb00da12742ff844b2de606d430092430fe620d48db8869074618ec39882d90d92575231dc3a3111e022c31d8df70c5e01340e582ad0e56082486f463b911e067471386210c8d17fe036849d2de606d40a68b490747223c3dd808b033a383470781f30c3a389c6f542018d9a1a42045c0c101161eec702408b911e022c70682011ad10b661d887610ebe067430e96f10bf1080610083b100da1274b79875f033a4ae416c87510e9639ec743873107461924a5142d987621d842c485850afe06747318e670c3a1d1437e8e6a840300e40a68585069610a4970818a81170ec4036849d2de61d843af819d040217fc0458e351ce2116432285f90c4239cc16c8e6109c2398424e85850afe374c2ea85b91a4d0b662c2834b0c75022e2c2834b011638e416c863b885248fc0c642d9833a1d7c3b083b10c8a17e4310952e811700e40a6834b069e18ec992872f00c210a416e808b25c205a416c472f833a18ec71386211c261d44705463b80da116401c83b1093a5bcc0da814d0ec21d7c0ce8e110c8a17e4310863b1bf61cbc3a88df28e5f37ec030842926764e046cd463b80c218ec0f88e131c021d44705842902d2022a31dc62f0c8a1b442fe87610cba21a441a939d00025bac93545ff84020ec43b0875f033a35ec6bf86450bf218846c087450ea2360c6618d78840335a40da806d093a5bcc2ff86210d9a1a9c33f849d1c061bb4709845919fe10a41008e0a8bff00e403686cd0d4e19fc24e96f3029a0d2c0ce8e27037a380c376921708b2306c35a8d2084031384694406d80da223a0bace1b06960d3c31e86411c9e548c6f8406d8f7638340ba80c10e5e01b47168e391b4e1b8c71f406d8e5e05d40368200877b0174aa34201818208041de8d731c3654ccb7d43bd8ec20ef2100c76104020ef631d8d7f0c8a1af43718d8484034ed40608d731c9a54cc973406d911e1cbc0ba83bd0bfa06d40a68201276a01b473f85ff0d923a0caac87511cc917fe2ff8df903e654b43a888691cca20d42108b392d9d17fe99282cf2e3501b63b086450d8e1af412786c900da58ec0da8c39009a49aa100c72f02ea17fc210865f084219440da814d06960d3c71181fb0fbe467c10082d51b6e37e459b82b5197d1f7e32496e88bff0ec439781750ec21d7c0ce87df0c4e17e431085ff1c3e1d4ca9347df8ca201bc8f183bd0bfa06d43ef883510d21974971864921291f7e1d887610ebe06747088e0b0c8a4c142fc86211c251cbe0ba83bd0bfa19440da814d0cea1b2c3148887111e29c47018d691c02478c1d3802916b2197441a886b0f36501c6d8872f1c161d443f895170fbe384a397c4210a2e240496a8b4f10be1cbc70a47df829a0674310829f0fbd2d6631486cb0bfa06d40ce88690cba54b40fd8ded1c4e1884712875118b6108470f4a71911e221c1de86cb14e2219c8db81b51ad201b46f581f3276d29c61de81b51ad201b4482d52d1bd5223e0608e04910f0304702863b829a18ea036c14d0b0a161c326932500da501416790d515d2108429247df9c4e366a1dec0c11c0a1eec70683b10ec2)) (q (ReplayFast.packedGroup 6 0x163461cc70d13f52d6e4ff89dd0e7e14b407585e3001a17d400d8b5b132a0dacac293bb29a2298438b910314861634057870d054e0d1c13881af2a1626d4af08a510e5a1d8a5adc9ff13ba0bec13e85e30bea298438c870f0efa4422538c3572ca2594a52bc781017d27fe07594d50bd617d44da8a7114ae1cec39589fe94e347f41b183190bea0d1c8814a5794c217ac2f185f506320c4c4ca8719136a1c3c523c73b147f1cac87349ff94c2178c2fa89950e321c3c174910693f70d6ca4549e186be479ca2c473f81d6178c2fa873f147e277418c871913c2290a39fc3b1076a22cc4ff89fb01d6178c2fa964714861c5c39f4a3f85c203ac5218a6107620ed445989ff13f629442f185f50e1a559438b889b0f1a1cfc29994b10222450c27f8fbe93f716ccadc49e1862655fc39fc9b50bd617d41d78a510e7e14cc39691711f4613a4893498b84e20c3ca3846638e1a198a480c35b2c1d2206138830b06fa0b523c4c3b1200a24041f9901e89cf139c8ed46638e1e262a273c34f068a011c33184e70f1222040238de9075e38fc5ad8daa91030d2cafa47898552059c15144e78bd617d43c484e70e723a34386872914ad139e3c48663110215541a28047069e007c00683af1c7e13a46d580ff0546139c29685eb0bea1c3453088ef13c21c8c39d830b13ce0dd40ca952a93c30d14023834f054637a41d883b50a563a343958d75137a489c21f830d1bfe36140f5891c910326dc3868a0a8f130ebc71f860b008e0d141a7888113160a8c4f0878907da26da3c4c4f5075e38fc0238de900660ec472885eb076a01b43f987fb24a21e240d581e724ea37fc9f4940f0a5527862f585f5147e1ce499649b7876239441d78015001a021c6d94881808e37a400f800d04fa0a2407f8daa8cc70ebc71f81ad1cda138452186631cda06b452183b1076a220433e499787660ed4745858a92f312bc51b49658b3e02b4240491990a24654a2c4905896e1702468c72914a1220629181192c351b5636484d08d7b1dc4354d22d0b7506b62ce92870b3a06b446886eb05350f5e77580c91ea506b60d68a67167228dc4598a050be217ac35e88d107620ebc354844307ae131435a8a1f12ca57ac4a386d511d206444f083872da24dac91392168dab16741d883b5238a265c5239459112a464c2d895b928ae294ca1989b68d5306b44598a0511a210f495843d7835a22cc50285f10bd61af41d883af088643947088904835b17c42f586bd11a2194445992b1093a24640d68a0b1476289421e85ad0d561aa436a83d714e230e236acd7f12091aa68128f3507af030c36a9629102a22020d6c5f10bc6246434d92b10bd61af44688651116625e44f88a0f087a1a140d6890521c106b634283b1075e011c6be8e791c9238dc6f2804f0d520f5c30791970ffe0d7c1b087b5035925e62ce897893b33cd40618f8c92f316c42f885e312321a6c95885eb0d7a0ecc1da85d70b1633fc02383510d5639e41228d6092334ac42f588d10bc613143354903810619b2468c8d1120625e2468c9fb120617c42f183b1075e111c22084c50d36246446889c513ce1a144e585f10bd61af4355917b1cf22412468c4c5093a0dd44688a25147611343558ebf016202d4165838712d123461ba835b167206444688a0f11aa5334a758083114226144858793292123461ad83750d56573c94c88af11a21e4c2d891bf29d6020c1c689a912fe0b94484491993c228dc50f8a670b3257ac59c8947032223a4a2b94eb010616741b689b7148e265c48c817f05d609ac4ec4c39920a40924fdc90312f20ec41d784cb088125e645985e307620ecc2fa83b51382282c59c81910b6223348df961b29d616744d3873d13f625e438c858b0e5a1c3c743490392064b14481808f116630e42cd8221250d35866b08a1f0d1a251a6b0c6850d0e24ca61cc903187233fc1cd834b120933fe1a28904987317c42f1869b11660ec42fa83af0882281450589eb0d0a27d438b870d21b9240e1d8801f002a00341d78903088e30e404283112da2121c2d7961a98730574b684903916617ac2f18015001a30e418e83190626240c0df81e30b6255fc1c0887b13f63b2c29989f4987333fc45988cd1872240c03a8ee7116623342a489f498730c5c2ce8367187205fa67fc015001a021a65fd0b1207208cc7a74c9bad622e72459cc9b1ac20fdc67f88b3075e426a459cc9b1ac20ff467f83af213e0fb44598cbe9ac30ebc67f83b1213133fe65f8c9b07e2102420183ed076242ac8578e050dd6358265fc3b1075e5b2a64dc3af19fe326c8698cbf07da22ce2f585e3116535e61c3950a997f33fc1d78cbe88bf08cc22f4d6b8c664f826b0c90509a533fe1d890ac997f43241f9909c993742ec1f7909c88bf117c4994c39803e003407f4c1ba6a213b25b6d60307fe1054205910e96c30fc41fe8f0696bf0f444e5499d949a1c4c4ce4b5b89d20a244c54b5988123c4a59cc59d1b8a258259bc59b2a3129c62f885eb0d7a1aac6ea496187660ed42d8858a920b0ecc1da85cb0ba2162a480cfe307da17ac2f1866b0dd63f52459c6eb0cd5223e2f585e30cd5221e206896090c7464ca2647fd870e062a3efc5eb0bea1ce23ddc5cf0b92476a398c4af141d1cbe055899488bb11747fb46fd8b4a168c517467d8a7228fa25ac67d141e) (ReplayFast.packedGroup 6 0x1cbc257857f075e0ecc340847b0cfe14b427e872f147624d42d3859306c21da444f881f0b7e0d142c2834b0afe05fc0c995f511c91a0611e83b109fa1cbc2f885e3001a0ebc00d86a3015e117c7248e791c6e395c6c584890d01117e006801b015e011c1d78a0f095e40ec717845f1b11283e51d8a0f0d1a24d24e2c5f10bc61a8c2bf8da31212395a27ec5f10bc606b427e87770b9e17242e989c50d3a2cdc4848e0f23b527161b281ad09fa17242e787770be2178c4e283990d3527168ed83511b6913f62ce84fc93470fe42098f0092c335bc7208d73080e38b227ec4fd12c1265eb50903a84b74814a5b423d84b61cbc2ce899723b608f446884e6847b096c397859d068a06040238351047a003400d86e30db6091459b80ae932f096c2d8872e8f13165c26a80ed294d1a661c2818a89cf139c4cb44fd86960d141d04497a0b607b4848425b8d32284c34c825b092e1a9c6b08e5d0b4e58e491785c1138a268c42784fd231a217405896291395125e6be86991426358412d85a709fa17040cb89d304b635842d3869909fa275c29785ba84b71a6412d8db9047a1b6c3c4837f092e003400d836715ca2f6c057931902c62cea6dcc4830f11096e2f885eb0d8e08f41c08699003e003400d836727462b9436d8bdb015e56fc98c85790afe063407f825b05212f6e1c085e3003e00342fa8da9044609141a9959b17b606fa4c7c31326d524f6488898f034e24f26b0c6990e6312dc3984b5f896e12f44f54a43868e47f245fd121227e0fd479244978b4e22fc34c8a13093a1a9c1d884971486544c2d989a30ee622b440f85bb0a5a586a4d1c37506f2268a521c5a7117e1a64509849d09fa16ec0cb8a4289fb1a9c4278851232621743b9876d066e0dd44e289d7139611349be8492892f169c45f8699142612743539639245e17044e2833706f2213c42889a3232621743b689cb089a125c249879f016213f48c689d6919315e429548bf917e0d8c6dd48bf8d4e1a6424e88bf047a1b8c4648a13245e0dbc43643b587620ed446188df0b66049429548bf91921a64509849d0d4e358445f8b5f0b4e1704427919310ae35f44eb4b5f8d4e1a6424e88c916bd3586464849d0d32153c2e18851232a35844e289730b2219cc4f348c99b72374c72e48bf917e23226e9c3671b7708f437185f10bd650dc3634db9847a1b843718db90bc617d438c800d011e0c740df83130252198c1edc5eb002a078c2fa873b07620ebc8bc913522a245fc843905907e626c43a581ed07b645ca6dcc23d0dc21b8c24e86990d4e178c2fa8a130e32065c4b989e70b4e19cc3878895113e45e48c9881f0eda1d2c2dd4d61832a127434c86a716bf284cb1c48bf8b4e0dd43b988ef117e229c8ca945911b5299e1bc922e8f1317c42f586c68d331a6411e83b3075e1e2483786db218d1e2611e86990be217ac37184c70d8e1e2424183870762065c72e950b16be42e23c4c23d0dc617ac2f886c7090608f437186a714ce164c91783750f122702533c789141524b61b291fe8d330ecc1d7849d20de08f433f86990db64e8c53389b50b2624b43b44a67847a1b6c9d1889523261a9c2d3877306ea2452496c35b06c224b24cec45b08b23d22331c663133924266b08a67129a1a2451248f391e6242491c891c9b5717ac2f183b1002a00341d78daa9b6f3fc47a3900a93631cac4d84db5808e09126d9d4fd29f536ae33695a4993f327cb704da9808e0d441a282449b4f0ec41d78443120717ac2f183b1075e240c2204da586b653326d1c3b3075e127423d84b49b3725b447e81a7124d25e6260897896bf2d7c4eb4789875e1e247fc4b5f96be27026c8c4c12d79360e1d883af1b0654041f98d8d88023c0a6c1c3b1075e442c443913a9b03204c42a4d7f8ac2406a6bdc3ed0ace22ca530d233071d29462a7854311b5291ea238850948714e44eb49dd816a58a24dac4af147526562cf91da873f0c2c1cf4915895e272a472c4af11a91cfe2a7853911bd1cbe39789dd0e7e290c530870d11a20d9c2f585f5275e291c4da473f94c2290c38688e50a92165c39f8915112a226c8c9882d23b213bc52885712a2650bc4da49158e5e2774472838114c2290c386859711a217ac00a800d0bea19cc4ca941d231e26d439d8915010a1cac03a8f3691a3178c2fa87168e5f23446bd899507121cbc39f85e30bea064447280f90efa1c5c7d348d191a229826bec3b10b66044ca8996169af7290c53087150b2e1cfc17d956528f2226c135882d136a4764a898a509aeb1c4c8ec472f9aea1cba4b2c3b3075e1a644b24d7584fa178c53085f516b71c644ffc70f1fbd23463868a428e7f1cfc47289ff002a1cfc468800d010a23944ca872f2aee06444ee48d18e7e2394468813d13fe1cba468c8d1122a1cfc47289ff16b529c61ba8a7096b71cfc47285e30bea2654397813f032227745308a430e2e0c5c3868efc91a31cfc47288d113ff03b452148d18e7e239403a80eb132a1cbc0c8958513ba15e446883810316290c53085e30bea158438b870d2a2614644da872b1e6d234639f88e50bc617d41d78a4301da1cbc0a08f0509d21c5c794473f81d61cfc4ff8b5b1aea0b844ee852d14c21c3c46887630b2e290a468cd7b0b6623426bdd1bf0e5626d26bac2e113ba265418789b52b0a0dc45308a4319ff))) (q (q (ReplayFast.packedGroup 6 0x52544d5896d289a253c1c08223231e572200fc01b09fa1cbc1cc87308037007c0de84fd1af61cbc25d801b0767178c2fa8717119a282c4fa8a510e1a064c80b401b87020d9c0de83b3002a003400d84c7015e56fc98c85792b4e50dc37592a72a69007e27e872f09760d9c0de83b3093a17ac00f800d003614b42b3843b0872131c05795bf263215e407f83810316569cb1892a705321a04a078274897713f424bc7792745097647c870f1239076e394916e838348ec24b81e91da506f60e085eb0bea55fc0de873903b506f6abf85eb0bea06f439c84a6837b55fc00685e3038206f41d984fd09761cbc37e849d04ba157421d84391d8623f44878645a92a123e91694be84bb17c44d885eb0bea1d0c37e823d076244148b790552106451473481e91216244447e890f292a123c2c7825c897755fc4d885eb0bea1d0c32390d1063200342f181c1037a17ac2fa957f0e8626c425d86451aae13f409483b102d205842ae8ea107da198c1d88015075e006c79b9133229e415c842802903d64fca323d57f09fa17c43974645aafe13f4397800d265e05849e385370be3150c33e45379e56030c7c444bbaafe07042f585f50e72076c3ef84a78626044416d41db870217ac00a81e3062604443c541c1a5ca0ecc27e85eb0bc6003400d81db015e53440e084a709a1076e97283b30bd6178c00693bb0382076c253c31d29aa023c37592c283b70d9c18e84fd0ef2076a248c59308bf19cc29c946287670ecc25384910be217ac2f183b10bea0ebc00d845f0b3e0d9c0bf8da702b60594222866d29b21914997445f894e0ecc32384fd0e5e124422f85e3001a167c1b38995238a05fc0e094d5097640ec29b8d9a8c8f0ec41d786690106111229bc5eb0bea1cec2f1871f0cc645a225dc4af130a12bc51580eb0a8612bc2c789b5294e16cc26a8a2e8767129c248845f09fa1cbc25d88b710860ecc4a38995098216846d596b9109e464c1b384fd0e5e5234a4a891f2c8a249a1d9c491097622dc42184a709fa1cbc1d983af129a164c2d3859f20de11f433f85370a5a16fc428919524a61c3449c44bb894e124427e872f0976191c0c984fd0e5e25e411e88e911aa1aac860464789fa1cbc1c083b3075e169c42188e511de164c1b0836720de191c33f852d1269210e27e81930e5d139e46a944d117112ee24883b3075e12ec2cf847c8977129c25d84e709220ecc1d7906f08be26542f583b1002a17d42d9873907024e8c57286e5088a4a7c18887df93623f8229bc3b1002a0ebc22084430cd24a7a273c49108be26542d984fd0e5e25e452987df0e52404225dc49108be265424886c90be2178c1d983af0af21a7423d44a7897608f427384a7140a13f4397849113e212b4355915508be26542d985368977124422f84fd132a16cc2ae44a789ce12ec44784a71b0512ee4598491002a4cac9cf44a789fa1cbc25384bb146d1e2eb2093ae89cf124442184e68ed31e2c3b4484387660ebc83783670b3e22cc27e872f002a05fc99584bd07620ebc6c186e5117d139e27e872f09220ecc1d7892f1416164c1b0906f0cfe1da444a889f2326207c27e872f0b26169ca1789a729aa23340c9854f0b7d124627e872f09ce2d7c24890bf0be2178c351449190861244484484389ce13f439785eb0bc6284c33789eb116614b4421894d0b4e16ec427885123264654a178673124e4f9c492484389fa1cbc27389eb116614b42f185eb0cde284c4218a250b4e16ec427885123264654a17867313524f9c4bf48438bc6139c2f5866f0d1a13f439789eb116614b450985a70b76213c8c99495137a1a7e18894c689cf17c42f184e710861a7c47990bf1266240c85e4933847a4302481c00d003602bc3658a1f128e02847a848f39086139c27e872f12660ebc1d88443283240ec2f885e30d3e003400d8903015e42ec7a888f3046642fa499c00d003602bc21f85f10bc6210c34f84e712123d6c78e80c9201523ce2a788b69087210c006801b015e2cea421c00d003602bc27e83670e5e139c1d88015092219a421f9419010a40ec9d795bf29a215e4b0d90bb0a7224f2340c5a711e5139e27e87310e5d124611e85f10bc61a8c376445f8be2178c27386a31c1e13f4397849108be139e27e872f09221a0427388b306960d142bf83af076611ec32389f1095e381a323c6470dca0e82340c57f0be2178c34e95191389124634080150036124405d8351068a16141a5857f047a17ac00a800d04c20e6c421817f281e0564953449186a20d2c11e82651476127427388b309221ba470789590c8e283c499895b28e625a2499c933123e113459bc37b0d6a02d475f495b8d1a51cc4ad4959925e27c4a39895889230ec411e84e711662cdc4f88d971ca212447414b37847a28ec27385f10bc6191c3518c9f1b2e3a0c73e8491141d28ee6b7868189fa1de470b44e78b0a15fc2f58681147610e4b498d6f237a139a51dc681068a0d2c2f885e3147635843408047068a0d2c2bf83b1002a00341d983af0902383c6c483ed166d362622a83af1c060ec47068e050c0e011c11e80150c5a378470880330d964f8c0f381f92d9a35a26b0cd610afe1a4a4f5c9eb125e1a345054d6f868a0d2c37583a09ac3003400d80ae993f0ec47024b37993e554cb6d839a9477505c34e4935aa9e16ea340ce0709fa) (ReplayFast.packedGroup 6 0x94c028926a8e130d2c2c2818b00b6057402380871bd6381c6f08e11007600d470195431b0d197e0658e0c8483032c70680cb0482381c2078e0a8483381c12084051986380c70a96f70c371d7c30f87168beb383470385f50482104c20784051ad2382c7018cc325d249922face0d008e37846f581ed0c5e381c3af865f1c0a17d497f92f3236e13d4433935d0bfe385436887451c1e08fc70945f58ebe0ab4906872b1c2911de23b8585069606342c2834b26ca0b340c54477819611dcb7a8e0c88ef032c23b80470b0a0d2c7068e071bc238442fa8e050912186c5a581f91ad24d8470a818b0e560b3464b461b808e378430181e704064bbc0278d688beb011c6f081991c22383431486031c0e11dc0cf8e270bea079c10185ff1ad221a43da871f004e06ac701861f0c36384c70786ed0cea346450187088e3f011c6f085ff10d21ed4301803327c6116470781ab0c32344470945f58b0a0d2c9a2818a8a4b5bf4723447798b609067068e0707f2381209dcc5b042904e603080868197003470b80cb0c820814aa586710dd615fc2c4875f0ec2067c2fc861508f61b7c62d8e071c2238142fa8e0f1c06122422c8cfa8197385c3b083510b0a0d2c065813b02724fb40c6413b8c7e48fc36f9210827318fc2c4857f027204ec988954b25ba11ec7058e071c1e380c70984590806138467e413b8272011c3b08351068a16142bf8477041e079c0238e0b1bd6381c6f08e111ad2383c319804d082219d430480c51b26019c452813b25aa3854120872b0336072c4d287bf0e4a217a120c75f061a58bcb8b413b808e3784013804d1c1616142c385251b623f0c09d82ad24de01e209cc139041e491a09cccc325b218fc988954b25ba19bc2fd857f0b1211ec1a7834b05be011c6f58e071c1e37847088e151c0636c4709819b0c6619d422c8033074e0adc37a8cad10921c34b5d40cb9c2e38140659693027219c436f88930481198e0238de084830904323c0471bd637840f58d6884830d441a582611ad25c4c5918241169504e600696931c0a1d841a8875f0696083c09c86df0cc2199413085f91ad25c4c4f6895504831ad47084139841e5a4c70281392e320d441a582610d023842065ce170ec2198c70b86471c0a19f4107858506a238441a582610b0e148412080cb0dfb1bf435a86ab185d1bf661086ad1a811a06a928c0f1815090600685870b0a14843b0875f0dd6198433295630bf227dc4f689550d6a090233ec6710dbe1bac2c385850a42382c0658e071c220fdc2448d0488ef184437287790d3a1a6c12184770ba9198e36f92808c8f3f0c16885f08beb380c1f78e068be316141a5818a8bd71d7c309871682af00dc02e8157010d178e1a5834f0e460b5c926450f867e05fa27ec59d2562143c0c54395895e0e52273c4e714da0bec53444e786020c1c59444b5896a139c5b5853b16d1139e2a2853516e112d653a8a790a5e29da0d6d5992b61006e07c948e802b0e14088830f27e9003600681ad1afa006c00a800d0bd6178c2fa87390efa1c5c81490271362262c33141ad9672005600685eb0bea00540d685570b3a53ac6ab873928ae16c44d891db0cc63a1a1d8c7291f5500563978197002908f64168810802b006c0068015035a1cbc1d889d31afa275c29784a713950056296801b002a275c11e872f0762272c4e984a78e520ed62d584d50b1e16ec42791930fa21dc43b68501066e365211ec01b13ae00342f585f529d61ce44b98d5713a61ca43898e870f7645fa00acd7d001b0ed43978b39076a1cbc2ce81ad003617ac2fa84a70b62476c4f3800d0aaa23444e9873924ce275a006c3b50e5e06b400d8015001a021c11e89c0894f0ed4397859d035a005400681910b620dd48ed88ef068a05fc07584a7010e233411ec23d0ba626da253c3b50e5e06b42aa88db11be0f6e386859711450ed652888d100360ed41ed89e70b6a1df4aeb89d2876b0f6cb5983b52af229321dac5a707b6213c8c9949f292a0ed442d87932ae90f6e00d8e5c8763006c48a43af86ae0be41c7423d87620ebc4b0401f8b6216742ec401b847a129c2bc91c509fa007c6ab812900360d942f585e3001a198c3bc8ed5104219b40df83da894f191c00f84fd0e5e0e04abf84a709ce062c2f8877922ea0584047423d803613f439784b503260e6427e872f003e23a411e88d509a21de41d244b5803e006c27e872f073212d4268877920250ed639187290769129e391957f094e26c2323c01b06ca08f42f5864706fe088ca6c898f2b91191e00d85eb002a326a273c5eb0bea55fc39c425d86fe485a00fc5eb0bea007c12e873b070255fc8fe89b11aae198c87343b38a86545212ec01f2d62006a0dec5a71209007e00f81bd2a2613f4397873f03c315847eb401f802a00340de801b06ca0df41cd8311010a5074b2c84fd0e5e544c4b286fd0e7e284c1d9801f0b76213c42991930f1a07843748bdb0326139a0f0c00d0bc606fc170801b06ca17ac1d88015075e111481d86510dca1d745ed825d03c25a821d9c72f0aca22cc1d941bd89fa1cbc00d8965142606f447789bd0a9e064ca8a41bd89fa1cbc00f85a70036259450981bd0326230ca4a88ad103e29442dd44bb8d5252520dec4fd0e5e006c4b28a130b4e007c2e08851232a213c8c98673003613f4397823d0bd6)) (q (ReplayFast.packedGroup 6 0x371447f835906e655ec3f287dd2b1606747e2817706d63e4c14088f682eb05d40098019070a02ecad382cb0af2027c34995fc82eb0e0c4488175013e17cc2f2819f0342067446182612cda1a8c36e8fcf16764e0c0b188b89123224447888b5062224a418689212a2629c449d48b59f9e05d6170819f034655a40ba88b505c217942fb81a3033a2334180892106c6408a466c8b5060e24a20bac175033a230e7ed82331f8922e6005801d0b3e47020bac8911172027c4618eaf119a2cec170819f033a1b9c1088fcb1f8a3f64458807702e923362f985e50d39230e2f985e50016004c04380850d3a0b843349660917f26643898a4891730b840cf81a32ad122ce3868986912322cc44848b786ce47d2448c2ad1f9e02260cf8fcb033a3f140cf924f03ce002c00981eb1d5e4f1c4498089010a4efc9de8fa91fae0fb40b18fd31fa2015427c8f930c1e2242459c1e7033e002c00981a3033a0b847559569010922660cf819d2b3a3f2a447c4c1095e2bfa424cb611e01210e132960d05450a96138830f0549208e1c382ca90430e1c38f47df86ae5aaa3e1c09f28a11eee38988a28f6351643e694be8f17184c41c473f86ce1674a0d873f02fd1da6053968f02f51d8625784a78a5e129a3a1c5a30c41121624284890f3e229c3b6473fada219f4ac0473186b6521c1c8472f82aa1ec41c747258b62212a38fc5b1059600340c5470986ea54aa367c02703d6013492581ca8d830fe4261882326d919f6049803d001919860c6833f0301197e02d932a8c870ca47e7406d8c1e138c036464180ce45da315ce951f0d18862c785be8c370d6ca2191cd1201186626a85a30a05180e37586708bdf190c3f991b724a21b042f788988bf319e404b8452801b00348cd45f5801a57722f8c00d2c31178e0068a328acb0034a784525801a579223dc00d2bfd0d460069220869f0034a9842d5801a5732151c00d2bb508ae006822a850700348e14241801a520a10bc00d29450836006957084170034a8e4209801a4a0a010c00d004107d61d496c083e3082c9c841758c5e01340fa802702ea072c0f882f500f107c630193c30f3105d6026860303ea009c3df87c30f6a1e6c0d5830100f105363bc80be80bf385c02f8175054608340a68daf03e25bfc0f8834b069e0b5410482170c36090472d84051c79090612084052e09090630d9702842f07c41a5834f05aa0824b7241f1808e0d3c92f86510a4a4ba43af834b04264d6c16a96e50e76177492c414d829a16141a5818c829b159402f8175041a07c4151852d0ca2011c120821716aa05345a885930b4e16fc42791931b82358c6df8dc7009a180c2f1952b2b6a1db4195926b0d960a0a0a6c05f02ea08340f88651008e090410b8565054616141a58dc11b8e178c6ec814d031614642b142838b26169c3b4424180be05d410681f10546194402383510b121d7c1a2857f069e016c109933b05422cac14192e90e3218641228b1b04825b3423d92de8acb08340ba865100be011c109805f02ea08340f8834b068a0e6c59e8565032229ba2b2c34b0b0a062c151815f0ac9083602f8175054616141a5820d031517ae02b92ee841b4cf4106456582ea194402f80470436478c5aa8e1705460d141a5839b0efa2cf42b28a6f060e06446e3456586ea155c5a68b4f2c6a559223bc4d505b3165ca5342a380be0b640ba4287850e0a8c5c68685172d0a8e346868718cd0a1e6348b990d12321a0bace0d00be385c3b0875f050e0a8cb1781752d265c442f580471c02378423b8d691c0e07d42b245eb801a40bc7b145659656101c1fd8e03262238120bace1700be0d141a581750aca1994b8745658ebe0a8cb1781750c2a19c43758e0b1c26381c23b8e031ad213842088c5682eb003402387610ebe05d2151c047068a0d3c15141758aca590c2fc864102ea084433841758c7a1bacb0086610cfa05d46b945658bda5a7a143ce0d00be011c1a2834f050e0a8e2f582a2850f003470b805f1c1a15941a5834507361d842c4875f0afe17c402e82872d261dec372862108f617d432f85f90cca18aa32fc57f068a0174330862ba67605fa310c6150bff00ec1e545f592ea25ec4c0849f1c0d15961a583450736011c1a885890ebe15fc13e962f05060a1c21996930ef61b94122847b2d1a4cac141428786960d141cd828688ef011c7008de1050a384a143c5850afe1dec3be86eb0ba90a0e02382831bc6379c1438d9885070a0c14282891b3d07e630881f88483011c6f08d870466383a0fcc6e50d39017e02f865e819711d43a0405f8482032c70b84771bd607e46b4857f0b0e1614101805f2a8a1624310918283f34fa470a862b0cc61b3caac85d30d9207e420085f483f307e42c2834b031617fc0b088670aca494427a85172a6e3812367ce150e96382a2facc5b1c0911de02381c30bea085433185f51ad2009c02681ed0c5e357c23b82e10b0a0d2c6e286cf1c1610540a4818b00f229bc3a5810102b24d246ce46cf9b8a198c2fa8d6903da0d142bf85d30d9e3814384816702fd1c262c2834b0aca145c0c546cf8b0a0d2c2008b510316064c0b08a6e8beb17d41a28585069615fc0c6805b200606022fac585069621ea23bc0470c063782120d4011ad2197c1208e17019611dc2fa8709008e37ac7038de11c22364c367860303da) (q (ReplayFast.packedGroup 6 0x16742d885d90bca17dc1b58719067e0abc364819f0016068400e819d003203ac94486dd08aa0e842fc846d2b4e22cc421904520ce430c86e90a50dbe00bc30490d70c5e22e21d0c59d0b620d1419f801d0bee162c27e84da853717942fb89390e3216740a2819f033a0a6c19f817f116643a4199816702c63e2c9584333833e004c0ce8213042219a4375932b25610a6e2d8819f033a062c14d95f902be0842157c0890b6216742f685e5033e067415787c7126a05fc36e833f2bf221ec14088ee855f02240a282e50b6216743bd85e50be61a742ec90e1117e13144794289828a17942fb828912721df438c88a121d10a260a285e50bee2384055871911423f7a118c70f12dd07a62ce94e4828b179446885f705ca051418b8719063a08c40f488b321d107a62f285f70e3223443bb83971352384c0f481931141051646883652c0e067c0ce8144846323441b296071b8a3f8c49e88b682eb1cb47f0408985121a8c47f8dc501120dbc1b889a90741022648d86a311fe022447883330732241a044c6a311fe0a2448d835b07221f940ce8fc51fc6370c00581a1003a08bc04487dd043e08c447a8fdb070e23a442140898512022447d819f0d463f2c13582af11ee3f3c0ba83268d470e0445b82891b890e8604488fa86670a24398867f12750a2648983a111fe0ccc0c888b102ea515c38e82890d460c848494333874223fc48981a1033a246c1cc836d0dba09140c880eb0cfe22c4a7588b3066623da1d0c9130be617b44688365070222dc1d087772cda245c35f88f50d5a3842489c913137a244c468838106ca22dc1cd89a70b0a062c0c988b102b24e3a4dec19711fd26e62a79234936f03e4b05486390c61f924cec99d1e8926d6a7d8db322be103479249b1801600742ad80fe88bb36dc4ce845c935740cc838904d03d63bfa483c599120d26a61b691f4934f15fc8fa49a586e61c3ca11499f8b260e524a8c4c12da91b1e4e385f30bda004c00c89510d8e02ec05a949c9333164ca319458924317942fb817501f21c5c49048918e523f82093c013003a049c4484995aaca22548c994a08dbb1674005801902fe1b74944433385f60d6c8e791a10666468a0bac36b01f205d4a68493986d624e24c8c2fb13f5263e2c98730916b067c0ce88b493174c94b3f49878aaa4b4a4c2c72928f614fca1d49818c7e01ac574497fa712062a4bdc27729b925e60b1808492eb13d498b40ef81b603ba4b9c5930e1e2234339496d86261cf23fac02908161fd24b5c009000a049a4b4c5ab2d4d186629786188c7700c431d496587fe2d82443c405110d0a2614496c892c3100cb76495b85ce5ad21dec037077925660ac8d8e85670fe415945f988de17e2146c2e9051925569bb91dc85ab4eec16a494f9d2252f23f0c5ab0fc1092e1e2824a8be30dac2f8494d86ae547a4a4c37b2351251e1119682928729842df493d8dca0e5cb30493b86da581a49cc31b26c5094639582509187067c461906903da436a175c2ef1ab90a26144896f05d625aa49ac159112124cead9838a92630a74191471d8bca17dca75871c8577195c15d48dbac0e552c46d492fa92e1f92493c5432d6524960cf800b0026067426580870dc20852490c1a3033a4cca14dc5b10016068400e801905364a1c3bd86e3123f210cad3491d8b2e1c342998762922b1f34b5442c7858e0cccb35491184d659aa487c5932c1124362a795149217150c3104909a32a5382482c5930b7d240e387960891fb151431048f98886083c22048f38bda17940cf800b0026067404388ef8cd60852475c593284523a62f985e52a7123960cf819d20925b1c84b48d58b261502468c38111a217942fb88b70e3222cc70948d1a31e22dc1a2839b0632234446a48df8e5626e2468c8b7033e234432348d586160c6417088d491b7067c0ce8e0d1bc207b46f548bf917e25244a186851261235648d890d11e222c447d836129012346005801301091b363b986cd0b8122fe45f8a630d12288245fc68d0d0e286a119cf5504664112459c8bf0e1e22ca466d04520ce07ac77748c3833a412245cc40527c522d681a8edf03d6416a450c9910e1e297211cc89d11421f243c98239066a0e3244cc34502fd22462d8801300324dec0c5838701751b761b680ae86fb040494842e58be617941cc836d0d36581a16bc375058f51648e683ae85130b9417b899e811302241c281a3033e0b5ca89935e850313149584175801600649dc80ae811302242f285f7061a1c647ef8089061a05d47a0828111662662140c30d062a07a418882810e1e067c0ce82151d5e01dc50386690ef63f8a140c1a1033a083c6e28fc51fb20a243a28f931fc205dc16341e991761c3c475408982ea0a040f4808911e107a647881e91f9e002c00c80af11e2067c009819d1d56531c94f892927760bdc490428185023f3c1be8281298e23fc6e286dd001606840098019070a04442b288b105f223da36ec19f0346559a1bec28111323f3a0f4c19f033a3cf479f81e91e850a062f285f705020dac044891b16b623da044c2ad01110a061568089050217b42f285f7034623d41c18dc504550a062f2819f0016068400985f703460674140837d06ce0c4c1858353010a36fc6e08d630e3207ac6eb86a391ee1c3c48d428182ea3d0410f82e10342068c15680891b86) (ReplayFast.packedGroup 6 0xe9c1d4807703223ae47f981391ff92316462854708c2230c230824b075614cc4fc950b070e4ac44ab849d166e27ba462c46113e60eac2598a29166e25742a8853d070e2364a858a3c9187151c2a488ca917f1c4c80b4417874e0ea403b841691771c3c17d859913f522c650486a313e5092e296824b1162155c45d819111b122ee0c888b78d4623b2458c52d10f622c43518a54916314b412587cf032222c2459c3a7075a0ea4404882d09da03ac076813d2b0a105c4bb424b9166092a0bac2ad02e922ce29685570b6246fc39e8fe110f61cac4d7424b88aa0e2423083a70752158c12588ed060e544c4dd872b1fc2556c7f78fe72bb20c8a125c4610ac60dd429684550b320d6c35188b3060e0e3c3f39195296e582433989370e02262412583a70752544c7f7955b1dd226b245ad3df09d922ce3e788d8916321ec46e47cf8a5a155c43d8a3c827300ec09c47c781da1cba230c7cf093a13142658461143a28d453285b107562cdcaf58963128a0e1c4118739914a062a230c7cf098a118439c8a0d0f8e28e2452c59d06da2d4c005817e8f8f0d6c2cc87c68e7311841ba87388f9f1f3c958487b86ea20823e7c7cf10f5228607580ed2b0a266a0bac73d02e921ee23083750aaa14b452a8821875a0ea44104845ab5251ea3e7c461075a0ea4958852d0aaa0dd43e78a3d10431ca4a3d85ab2b511f3e230852d0d451ce68d2881d0e711f1e1d383ab09721a14a4294cc8f3f0bbc44b473f86ea0d6c1839651071d128e2518ebe8d3b17c441985028a0320cc41584ec88c308c423083ad075227944e485ad256214b42aa89d513a21ca434e85970e1a140419887bd0ecd1ce62d683a907561aacb254461893a131426583a707520eac11889e5138627244ef85990d0a1aac2d684612556124a38fc6ab09623afa38ed5cf0d56515236ec3a90756129424a46cd8996261a35fc4c50d7d1b1e2cc86850e611afe2ce89868d470e9c1d6870d0b2e4974ab245ed8f3e17b234ec5970d3913ae386859709d51a761d383ad07561c34a1c88448bdb20cc2f644f189e215ac279467d856e1b3a337c2df1531191e2a78ad48bef153cb2440d98b86540c06c45f584e20c34acf93f9003109de111834104ee09148f8803f003117ce16f856d166d17c61d583ad0f3d17b639485008bcb1514a2c82d9113e15c440f88fc8acb0bbc17a82e9155914961ad95952c1111ee03388a488bb11744ce447980b20fc497c92f52abd11b62d881ed03150e86373921286a3164ca249494869f09f4387871b1fd50cce1ba835b2d66164c1c7874f0eaa50fcb3e42e58b4e170216fc37b095e1ad491741bd8b2206f216ac3592ca90abe10f87ce854725ac9eb428f81563162144c7ed103e1f948c983750b4e164c366898e8017002c33e428380162082120c00b0e3d08c6005873e801b002c0064217801617d2106c00b0be1082e005852483db002c23d41a380160d420d0c00b069d067e00582d4833b002c151414580160a0a044c00b042d01b6005820c8043002c105401d8016090200cc00b0041004e02a93028017006400981a10016067c04481e700da00740a2819d010a191c19483850ac9067600e814500da02240f38326803b067c044819d038200742f681e70bca19b4372806d034207b418282ff061222ec0d188c483db01b400580130112079c04288b48347462c468406d833e02240ce806d038217dc490962f034622cc84941a383460c1404441a3833e02240ce806d038217dc14489e303460db41b582311251068e036808903ce002c0d181ed136e067c044819d00da070414489e303da24a42fb823192de58bc0d38231208907b60cf8089033a01b40e081ed2c0d0a260cf8089033a01b40e0801d11a20d9417286e52c0d07b600e808903ce17b42f2953e80db24840368145803a02240f385ed11a20d9446d814480db00742f285f70e3201b404481e70bda06840ce89e312de07b4aa58231208a069c94a892883db01b44f185e50bee1c641188089033e0674822906703da435a0a2c01d072e22da036c0890bca067c2fb819d00da1c6445988cc81df15e40c5406d8712007404481e706421dec0ae81630712007404481e70bda067c00985f703461df42ce817d02fe0cfc16f873929ca132caa2401d8112079c0cf800b00260674472828f12f23e74044819f033a0a3c47288c320d241240f385ed0bca004c00e866f261e0fb421f842b2152434c85c806d00b218e43f99251268e0f6497c8fb509ea43ac0ae8478805f00bc077412786ae5952044c089024e05142da95fd0512065c09342898112049c0a285b505121df4363429b86f646aa144c5b5070e051400581a1002600643be8289127215944708ddc8513278c2f285f70e3208c487441278112067c0058013033a0a242ce85b1055e0a6c1d0818102fe11b495885d9066617cc10a9553130e26c418681268c57064439745f382fe17942fb930d011205142f68013003219a4107805f23ea0e141c3873b017617cc76c862b0d3a1c3446f469d939e064446b45f39fbe430c0638f7288db067c00581a10026067400c84cb0992021c05782150dce09121d0c089055e0a6c2d8800b0342007400c833f0742249448f43a181120dac157829b0016004c95883a108da05dc4d88087167511b62f285f706d61c644598f9a8743)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1e07c81390abe03e438e80f701d61b741d383ad07520eac2d1881113a2065c9d68dcf1b920f1c6e548118b460e9c1d684ed1056214425b85ba8e3b2844254897c8b7b1a4c2bc83810316056457240ef82720e9c1d683a91446297c25b85a30b221c740758a4b09da08f4414882b013e02843e888511296140c2de836d0202065c0c080ef13c91c7609c8a5f0b22168c25b83a707561c7498c89e5032e16f4428880f08c602844a5836d02f51c7609c8a5f0b22168c25b83a7075a0ea41d5809f08c6203440787d110a2140c2de8101032e20244f246dd8272164c2cc8a188d471a3423384eb902220b42754619834620221e3c41b078d0cde12586190b461a8c2cf86dd27760e6452c8989126e0d7c19b89d1271e1a4c07880a51452068c280947312b90cde2c983ad0756065c9d6833724691b7630c85a30d46164c2d1859f074e0eb41d483ab07324eec52c871d095225c49c7869301d6029436e89828e3b164c1d683ab032e241445b93ad10b6248c19b87932b0d1a8e2cf8a4b2776163c1cc899b12960d7435189bb0e3a27940cb90528e3b29642c7859f074e0eb41d483ab271e1a4c07580a514721b7627681a3095e20a4997885d01621252351c58f074e0eb41d483ab2a2228e405884af092a20643c7882b10aa13b42de80eb032e4e3c4f246198272297c09c93bb0abf264c2548a408a030e1c0ce81868953165c45b43e9874e0eb41d5858f1169092e1f4813911c6092c2c988ec86630eb41d585bf0c32213c198884087d3140425483e90abe21ec4e8462b8b2624543394619875a0eac4a18337275917b62f685ba81df0e04077455f8202168c2af932e8bdb3604231455f87520eac0588193145212bc35185c28a0312a40c984a907520eb42d185030f06214c2df85c30b261402294c7290e3914062578a3889530fa409c8a4087d304e41d683a90b560fa42948a5f0b2e18ac50c855f0c3215e4280819113b60e040c581010a0612a441b85ed10161b744fe462b8b3e157e09c8a5f0b2e16ac27a83a7075a0ea430c85010322276c9c780eb09da20a43e8862b0a0617b4080855f265e1904721461989ea04e41d383ad0f9e02ac3158993105203b4276452982720fa427a85290c32205c410859714bd20862d583a7075a18ac254882909da04ac7f9481789ea205a40dc1ed2ab9186609c83a7075238c47158d6d0852157a294c3e909ea04e41d483ab0a5204cc06780c32a1a28c2294c139074e15847f94501874e0eb41d48133027a140428143e989ea04e41d383a90a520fa47188e2b0abe10a430c8d6c87d314a427a81390752206c2af8e4307d235dc30cc6190f9d206e294858f0b560ea42f686190b7e0e9c1d683a9109e21443e8882b0a0604b427646198b1e0e9c1d683a9026604f428086188bdb17b472184351ae117b620d841f1aed14a62c785ec87d301841f48528902f04e42b047cf82720e9c1d48dcf1b961f3c6e44809870203bc9c747cf8836157a351c81709291a7623086208a6304e435189da88c3214441584ea847b0e9c1d683ab0479105e264956e827308c409c424b8bda0cdc41041398f9e092c09c8461075a0ea44df89d50a62105c46385ab28ae26841bc8735108918ae1d683ab0b56210220bc7cf049604e44ea8461137e14c4315883710161a7420b462b849604e44ea85ab0f9e11844df8531075a0ea42818101020616c431547cf846204e44e8471d86021d62315c699134117b61d683a9075616ac2f6423d8b2a118c11e84ec89d70e9c1d684ea849708c409c8461137e18ac125469d827211844df862b89562722125c1391392092c09c85af0d3a16b4a8989a10c561cac0c585191fc11a7609c824b0aae231c4e8852d2a2626842d6813907520eac31582cb0162125440d813908c216744f28597116518ae1d483ab06de0e1c4a9872b0d6a510215dc59b09921752125c231057604e44e18461137e16bc2ce85d5093a0eac31589c90b5a2cdc2a8824b12a518ae15d8139138616bc46394eb12e216742ea849d02720e9c1d589e513921664af58673125622745a98813013e118a15dc5af0b361754315849d027208c44e481392a26268423082bb137d18ae26481390462277a254c3ad07521a7209cc461027222c425488df0e3912a64588139095228a209cc8b10272202446f87cf0c560c1c17d88cf11b622f23e7c8b11012237c09c87cf256229142648a108c5722c440488df11b22024458859d06ea154446f835b032218ac07595851312230e38d89fe9013238453283990b3a22c423084c912960dd41ac880914aa539452588c311da0c1c47280eb0c5523961cc894b06b256144cd80ed0c5701dc31548e18272288a46fc5470d45236e9dd88d89163118409c89e90b62189c29688b08c4f166c31385d48e3b282451c84a989521c7246bc05f0b151c762d683a907561c72468c3e322ee177400283c8918b1e14a0696b6901314f441046dd8966105a125c5b1075a0ea41c38823031602c408086dd1032206c4048783082e140c125859911da542c52a424b9c1217c209cc461118a22c409c859d049616c452583ab0baa127451495eb166e24dc4ae88cb86da2d4c051817f014e0a0a09cc8c50b6204e48df86a3137628e4a75872b0b5a3eac4cd48b7874e0eb4a2c871524b904e6462824b08c204e446288b68273) (ReplayFast.packedGroup 6 0xb841468223062231f43878d4b0ac21c6c2a4966b1cce536a188c223058a0d9c5848d590702560c9ea95af1a96158438b8b712992152438680751e510a36b348d3f07022b941b38b0917aa0d84af58d2d0e3a31f4146831119790a36387837905191c761b38b0927aa06846a58561299202e42a481f286230c445b894c919ea1c7242ec3a9197921161628841985a21041cc8d2d1a7e1a8e351823490832f54a398d3e9023169457d42c590220b142d3859310f6211455b8673113e207c76685ba858b125c0c98841102221741cc82c5114312bc25b8d1c858b088c9d1838115ca0d9c4508ecd0ac2374480386e90dc6091412e82c503fa0c92450d3a307022b9414a8ecd0ac2462c374900690bb064c42e84af1796169c1b084931a7121760c985930a9e170c42891950ce6217441b8b930b4a0d842498c7490bb4e8c2e18851232a164ca0e85610e7a401c80c86eb202a1504a8a8ba0908320444208aa310ba21ee2578afa90bb164c4228ab70ce622548c9944d15f521162d38b03297e213c8c9942f283a2b2236ec4af0db921060c987e2906f19cc636482f86be5b62414cbcb10432d8c0d38c6c903b17cc6a14811961a064c40c854f0b86213c8c99495198250744084819895e350a40bc4af0be52046640871b1a9e158445f480d87523302405c37513711f8e76681e08f9f1c3c6314767974230fc6538cb90e2a1daa38ec075034e3b1236ec4c11a811a7690288d48c4319cc5f445f78b4e48222f8c70f13210776a6981dd00d24cba2f6c109033916f62ce941b02fe00f42af457786d6506c2ce958501fa157cadd894f26f5157e1c2846d01260b2a146d42f0e560a322a6c7e32a1114c6044827689db1ad425094528953510c9029494882f166c20b449b860e17da249d4430f9a242a233c4a10d6a58e2230c4ad0d5658e220dc4ad2da90fa63f2884f112a0e3c4828755121d0eb61ad942f230a5b4a1d5ccf51f890ea639e8ee885130a243eb43a78c7e10741f1423d845207b209cc7470ecd03be09c823d01de297c52085490e1a14cc2cb88e3149e542c1d3951306de276c4d982ef13f50e9e11e813901de2904299957f149d0e8e1c085b309364c820c7c5b30042063a198c3572da508f6077823d1496163c2a2852f11da29541988a39093a0eac59b83a2866328e42d384af066217c440c84930d6a0e8e6bc8966866355fc6e6819713c90ad605280a9003108f6077823d0a72150c51e423d81de150c11e424b812605b4afd8035003108f611e824b032e55fc4e8424b8b4e164c09c83ad075655fc4e8877d0666376c2bb423d81de153c077854311b103be077824b07d2119c1d183a70b26169c2d9951311820ad4463838126424ddc05888d9095222f40d088cf096e16ec427885d047a234a15ac3790b4e0eb41d483ab032e4eb4a9583311b9e372c15a85171b590e9e2c985a702720eb41d5957f074e065c36e43a78b260e9c1d589d1095225c4a6893bb013e106c2f689c2883712dc4e143a388ce164c2d383ad07560e8c0c993ad0b2616fc42a880b0abe03ac31083a7075237246e78dcb083615344f943a383260e8c2c985a708c10e8e1d189d089d7291c2df44678b4e13ac50b85bd147a164c1d383ab0d3a119c2dd8851101e20ac231853109d91a760cb89d48b7b169c34e8a3c88c311842df44eb8b260eb41d584eb11ba064c3e793ac89d74eec4c684a914790fa60778a550b7a092c47681930e3a092c2d383a7075216cc1c0855f2642062c0758a4b00160fa437b8dc91b9e13ac6e5471d8b7a092c2d389e511da06544068a230b221c72406c5a71496167c0ca88a10c411c7618383308b7b16f40778a552afe27922dec24b0712169c09c83ad075616f4525858f0dbb4eb43be8dda8c430e9c1d6858f183618822dec1970495119e2508a2c849703bc09c83a90756293c2de846711c6542ca8783870162257c51885ad04951a8e3c788ab2899119e09c83a70756297c0c889db06ce1b7449f85b326420e040c58a410b2e119c0bf93190b3e027c3518a1888cf165c09c83a7075603ac00584ed0dee20bc50c88130d1a028423346dd827206444ed8a5f027216cc99083810316290408e83990dba04e450c83ab116e264cad0819d1462257c2528b3689db0e9c1d6859709d916f609c8a4114be165c45b80ab1325157e2d983a707524c841c093190126062c10b80411fe6145c7f74531813e5312275c41b0f09126e005818a892b57a437b449387520eac2d28492878f3514a5b433789b2047407a938c84971ad4a26881d093508f61d483ab0b4a1252077c24b066e03bc11e83c709d6168c36e83a7075614c44e184b70b7648e4428892b101e0db4a7184628a63168c1d683a9032e2414198884f10a21f448ca8f590e92243a275c3c701de04e42988a40878f08f407786dd02720e9c1d59319013e0f1c50c84eb0abe118a275c13909d629021e3c23d263203bc36e83c70dba16f438e84af14191c769c7857907520eac4048381031a0404058950d141916f62d19319013e0e9c1d58810878f168c04f83a7075a0ea41d58a11096e118c40687d10a060404404423d81de1b741d383ab01d603e41e385bd013e08f42d1871d1422204625b85ec8e3b08f42d186dd074e0eb4276882b10a222dc2dd84b712f908f609c8a41143208f42afc4a51461)) (q (ReplayFast.packedGroup 6 0x65c3eb87ed103e08bc2c9839904020b92163c36d17990a6e41e8690851b0d9c31041eb83d657ac69782c7295107ae5eb8bc30d5617da082ccef0b2633842d284af020a2ebcaf58cd727763134339889f103e52fc674410599c216940a2828d189903760f5824510820c4406b812907021f3c2cf86f714b24eec9c780a50e3657a407580f10346168415a932f00b6019403380b1104212bc25e85b9019e30845e58d3918da087c38682d905363aa478a80dd0d660412410c821184e1ec45f448218b260dec410831305b605c4391852d0d79208636e94730c891f3e1b387cd0c4346fc31095108f9b1f345e184b70c891f361b086b10d1a537c613945d17e91ac669284a9194d19165e78ba10b4e191230cc2b50ded0c4606b839907020c4438d8ae529aa25b436e8619095e1694a2686a3115a349440f94be8c33309c357870d21cd0eae902945886230884a6880f905bf028c30c424598060914442428d99d2574c4cc4245851a300a0f5c0d703d657f412294d510b9091616f80d7048a0dfc1b3848315ca53548fe94d912da1ac41d58fe106221f3425788208f9b25b47f08fd50dd64192122c2df048a035a36ecc6d06a232c2122d4cf06ca0dfc4a3848304425354a6c86b1037e3f5425b87ce837f088c37186e92b9209142ee81be85bf0b7c05588c318f90b7ea3780d7082e1b7416f44178b3e1bdc52c938f014a03c40d1850085bf1a84268900b082e34bc3468bd6858b164c2e087cd296d07ae06b82df058a07ac616884706262172423c3811a7e51cc9008bd486231cac5d041eb862215dc18c831d06ce167c37b896d271e3f84078815902ce058c15a932f00ca019c1d58fa91fae3abc7e58fd303d60ffc430457787022b92188c365275e1cf47f086af102e22da162ccef0b260b1460142df81ae0c4416f8576906f31dc358c71b1fbd1abe395887485bf035c1b382df275e2172310c5792b750b7e16f8621178634941b085a7092518862c984b705ca213c4289193232a52dc43d42df8b260e04b2d91fd0c42305c16f8d1c8c43164c25b81bd1faa214437191951fba188435a88368aef335c6778c03096e164cae985c310a221548ca87a30ce63134a68809f01aa3382188c7790621105e35082c7201505be07c816e858f1a143438bc2844303dc053931881af0b1c586884719e6099411080d70d62356c1ba85770d5e0e4418384c9070e1fa43d78d430d8a330420b80a90abd1ac6163884719e6099458685770442350c8c386af86b20e645ec44178b624ac49c1818b0a5a03ac8e94221832208c467940d781ae0b1c6188b0d1a8602d435a85ad05360c1c19791ee81af0b1c67982650aee0b1c58695810162105c6ad85b11862166c11085d91a86127426286af01ae3452110d5810162105c6ad8c310d5a1ac41108d430d8612c48064873a55652ca2bbc2c704ca2c34698884719e61e1c61881911196208c5ec85771a8602c40508c81094a0be43d24847846209923c3c6a31a850b1e13282c708da1e1c57883990b622a341ba8afb28e62a8c0cf8ab705f6278458147878f0e57ac57d4787951a1e1c4658aa28f0f1a8c57d42c784ca1e1c46788c708da0b1c1c385b103220e240cf818b0fae04043f487af108e0aec183852d029e03ac9c180a90abe4792423c1910fae1f9c8ca884718fe0b5c6a6484786b61a1c45f85972d150b1e2d88191033e2e4c17c82c7179d1e1e467846d0f0e099235bc6b710e6211a3c3c57703221f5c3f3880f232a23642cc89030f0d23661ad94431a4923562d691ee8ebf1d7c90d48d3835e462a467c265118e232e2ce88ca918f11b4463819106ea0c1c8f48c26918f0dcc0c892150fca464c18391e9118d218e4319214907b20f442348c7a89a34e2460c0772c2122fe8c38d3881df03bc9cb470581de1c12423c0ef108d217e077885e8bb703bc2ed48bd81de46ba001c0ef000522de3958cb0916702c4080937a91630db42de4657816a1abc32b446d84ca11b41188ad890f72e0ca268bca8f0f31b4acb8b92844f1a14113445d88ba36da358c4bf01ad195e34284b90f0e1b4c197832b2339035e03b865701ad11b6132859d0b6208c435883870e4a208c0c580b719c222941068baf189a22c42d682310b6257ac66b84c9057614b443d870f28be324423680a9251200dc59d48b1846233c41188ce1104616c41c3818b114a2ebc05892b68d6309941188c0304621ac4442cbaf28e6338243dc23105ea0c046488c4d108b0dac2de46b184620a361cc8cd70d463382132c28d04ca2c246778d59032202ac63e82f9058e352a132c28d10f6099456c819715f6267c42891952aca2c0a132c87b0326099442284af0b4e1f5c3f6881f11fa34e2100c0ef096e164c60b8a1506e648542d3956d131e1f9430291930ee61dc435986b104021bd450048458b26064c421c35b2ca9099643d828d0326338425788b3116e2ebc4cf884f2326099467882230b4a469419588852db219fcac88cd684cb064c45b8baf133e21448ca8593116206de111836d070e560cad781b700da099442180b9016e2114af648b78b4a064c1b0849319d122d60ce9374916733840c98817180522c63398c4c90f70a346798b0d10321c72422c57f04191c760c8849a86231b0c37e9024858b0b7c670428d858a05341628845161235641c0836715ca) (ReplayFast.packedGroup 6 0x5c0049677031d18762ee93a4848f508412342498b26164457b422584921874121409d844a0272423c41508123c0a421c44100761122420d5791a3520f6a4a8cba8dff0dd44a145f38c8a17cc37f48218b4e52e2288c511048d08261b9963c808709241238043041120761b6817e8cfb18dc307867c8cf719ec04d84528acb20842b2881c905320648b948218aca0c1c17d8aaa903b2afc1808c3690334b04629870d18951f3e17a8b348f9b11842e247b18af64f723c3c375075d1da638684ee8ecf130425784b71a411bfea4a8bee8de354044438d8d2215193e1ba837b2d490f8605183e08bcb03b42f243e1814e00820d8c223036107561f081d50c9d1b762dc935501fd1aee26b86fe8d63005c26c942483630db40d84645a92a32322c1c0a30219119ea4a8cb6821b045c0864461814611821d9c1170a4601840b6424b8a9e150c57c41138496544c089839903e2160c23395a1082e0ecc2a7849b095e12dc68d8c131946163c39595b487670e64a89864507651a46257866f896e2bb21d9d1cb160e0ecc56746458bc612bc25b89271a35178e2c9884288cf544c0f885b50646119c3be8fed1579119e19185a70b6a0d6c3be8fed057f124c55a424b873207c42da824b2a26044c1cc81f12362178c8d89513073216d427a85930efa406c2b383ed057e568420b82a108ce404c210842d087210ec8028ff9203e3b04316953700ea4e6a15fc5b50efa0c8c15f45e3a396545464a45cb86924ddc10444678cde2b5220bc5b3070e06340c5811d03390a8625784b719a5092e36484c1082d044e0a2839903e2092c2c181130542472c6398bed08ce31a2089c3992396044a2c1d513073207c413e85832cce1f943f69193103e5254abc81bd1949160ea8983990bc60b842e5424b8b4e0514a8983990b6a164c3be858302261c6c1509027075a1c3461e4113aa160dbca8781130b660b1c125458384fa1c3c2c1424b866e471407c94d10af6028c12580190a5a019ca22952a8c4316d43bc410d821a0062306ca4322cd17c62d284a1297d07c62d9836d03e20e1c111818d031602dc3b480208afb062c08e85f1264107c60f885b30702062c08e93212afe17c42be85768be30e049bb80bb2bd2001c07f93188afb16cc1c0818b023a4ddcad082092bd21a4c98c857f05210b9e3518afe813b028c04e857d0b890aa6173891083e3065c0f8819307322b4c1548a988bdb2b4c154c6a315a90a866238be10d4631220f8d50f2a160d1c089836d2a26065c2f681f1054207c4a8985e283e3542c1a382c72a1e044c1cc836d2a2616cc2da8321066e471407c94d104961df42bd80a30ab205a400c95d9099a019c29595c1055218340f886f1136a48f46c892a1199d17b60cb85ed06360e6417081970b97169c2e585a70e56525445488ad0f1a207c2f892c106a21d642fbc54319d917c66238c4b096e52fa2f6c01b0bc70e642da877d057f1c6c2d382bf0b97322c6478c37192a12dc3d842bf8b4e172ca4a8c47057e312a2e5d2c10d750a8619b80f929a2092c0b582a10ab23b1a00dc36d003516e6008800501fd12f601b971e89773b34ae28b08891f1c4c3ae44839d9a35fa231c543179d11860538018882f13443c0901286231cac64842458706530a0dcc5a7097505161c3822306da0b1c06e8501033a068c0dc818c81bb0424078897e81af091411880dd19e603740a28bd906b2091406b945719820dc4a758c8105d21cac1c687e52326527c2d68d42848b091406e8d5901ae353c2d38d43095e52fc427919329aa525466042bf896e123a122c0dd1ab205145ec8cf3032e206416a858f1a9d06fe15f88a8828b051446580dd18620e643c38d30828b037406b8d59048a05141888365299e0dfc40c965b125a4ebc660873d0e5606fc8624311828a03746ac80d718620d941c0892d275e47f45b98cc11902169ca35414581ba356406b8cf30622065c40c8d430b4a0dd41cc8d310b2248dc1ab814519010c4606e8cf301ba0c441cc8d30862303746188d59096e065c40e424587320374698824528de03746988787186109166ac8d5b19e6065c2c884611a8507ae2cd85cb098a235a06ec0dd04620c4406b80dd048a07ac2d88387031a062c05b8a59034507ae1ba81ea84030bbc8da943083d7515ca7581eb04010c4606b80dd048a16c41c3818d031617b467088cb14b22ebcaf58cd6848b091406e80d729d60dd4a2b82010b2e07ac6138d39073251cc5e74201840227ec2f882ef187d0a9619f95e883d7165c2cc8d24820b0ee423140dd83d604141c480dd06fe035c1b3839b29aa47f44b68cbd18ee1c6c51f41eb820a0e2406e80d7082e22841b394d906fe07ac24194d523fa1b7438d8201218606fc32283612bd61ac20dfc2c7037d0806387870d18e907ae06b81050712037420b836729b20dfca3784d1051a535c4508cf5207620a40f5833506f21d9a082c2a5020a080406b8a5706ea34fc1888bd52bd634b49dd8c7d097a27846a544bda77631f417182f7197a178c5b84311928e051469688bb18f90a96082837505490b96280858101e24e12152c19706b623ac1c887ed103e267c15241058402041406b42a58e1a34e2100c841048a035c0cb82010fae1f9c3f69195103e267c1528c6d28b234e2152c19706ea23ac38093bb01f20dac15287cc8403))) (q (q (ReplayFast.packedGroup 6 0xbc445787931156469c45487db0e56225c197832d04aa22cc15e4237953e0dd438f41a583fa1b4c0d28af5152257ac57f41a5834a07de13c8a82834b1b4c0d28a870d0e0dd445f41a58da61a14121835b299a227443e87c90f461a14a6f8789104612e405886d70ca2028443f82370472034c19a81a503ee0b84037821b10f51e26342883c8da72c4c57b8adf0f1212e4a558b008caf1c3426a94ba8c8f0ee42a390a9093f174c84e41058b2a113424f810484872a4454194ef151107f657981fd0c8e0e0458885990cae0d941cd88d9154a088c57e844d094a01b45659431114e203c8ca86731572090c3e188748caf2c4457988df151d191e0fe8af3162216643238adb15960dc458887a711ca27ea323c8df151e01b447042278b66191a0fec6d314ae2bcc5878afd1622195c552844d06ca23a453c93d529322ae40fe9665013e2274409822691d3166434284b90cb251d4472c70d16091b4e5878af3151e1a2425c80a115fa1aaca5486d3066a0cac90548e38e522a32114c343045256fa470c8d91549237eaf58afc91b31a8c57e48cf8b7a2b0245fd4a915d91c7e226871e9143445c8a9840b1e3521eea548a72909358145b68848907b2a64a778a9e90172b141778ad48edb0c8c84b449b89362a623afc6ad10f5128e22684a284f309e456942e791960b9c55347438b265a2a2b5c53b0b4e0de439a86770ad654aa39bc7290ed91a5e2578d1a8cef50cc081867689d7153c275439f86c60e7a1c5c35906e60e2a241cc8d07a23222036c38506da088c03641df861a077a13bc5b50905097e1148382847b08f49ec41d7ace22cca036c1d70ebe1a5c044806d2c45075e111838506da47c46d480a303ae0d4c12f80b904ed07860c981e08cef1cd4a4d41e18226035c29d85b503c1194e42785e5a32658b22bed4cd065651ea1f4c73507690cce39e8890832b14fc39495b48227044c0ca8737022600240ca8ad303622a1c0cb88a105a904e61ad83750b4e5acc19983e90fce464c8ca81392cf908962578d22832b15f408981b1032a1d0c8e582248b9724bcb69456d832a15b22bec193036200240898ba90a9e0a842e18851232a33741b0944319a9002608980091142064c00481132396544c25788be8953242442840098012544c0d8811303262bdc5438ac315de054e1b084a8801316cc004837f0226169c8e595130b82062c572884f02020b848c98153285e2b0a0a9c5a70b82214c3d78851232a044c004854f02a601d49ed93d50b9615f465685e51875044e25b811284f319dc56a425d832e2a0a089d5130362044c2c8825d0ca609e233bd5eb15bd194e2c895eb11b109764678a80848f1a2467c4113896e1c740c984b72a26044c004414f81625412089c1b10b66044c0d885910b4e17044289195029e16cc98f80b10a9e0284a8241138b22169c2e08851232a044c0a7c5cb1041044e2c885a70b82214c3d7884f23260e1c572818b02260b84080814f02a601d412393d5285e2c5a123c5910b4e17044279193048e03b42e58b86848f169c41e88df172108962d3880a83fb4dac1b28223048608943298247064a1a6c0fe867704b9236656788d9160d0e0e1c1927283a307640e883248e43339c2f28cde89cf139c17e87208c430dfc310886c91bf164427548dda84e19ca46dc70f168d23662a181b8919f044c0dc48c7894206e213cca891602096c13c476d8b4e1aa43b648c386f6354245fcaed121a328a089c54f0a862a2a004c5b302264c7c4a0838100120d9c0d895e92b4e56ec98c80990afe03fc45dc29115c91e2634286891525148e29185208a97153c2a5854315c51d0e1ac835b178d13b61bd84ec844f166411342a382ba0a8a077c05501dd05be18c816e80370c6c00d45a58a5e1d0a20dc5a508350e8630883a082eb13d40ba45358a6a1e223c3c1950f0d22e60d880d68c77016c94f460b8c1618ea1bbc3170e35090e9b5822306fe0d94121425186ee09422f7c3f30bdd12162d6848484730d6411c48858c0222e21dac52f076913f62d784fc81df18dc07748759b52566a12bc3ef04ad21061b9837117e1044e43a81970226221445081b110ea22ec6098bbf060e0dccabd87ed103e210245dc4af022522862578aec910b12dc08948758542044a410cc95296e2e6a39bc58f15dd15b62a783072d5d0e5e05080d48227044c2b69513072d0f1e2d394b7078e48e444a874f25d5191e010818a8adb065c2b643c786b60f1a2f9c37b0d6a1aa43b945cb8a9e06e22b6c1b103262b4c54c8a83055e2b52298c6ad19c9126e1778a96872f0e5c2d385f3115a207c2e185c1037a191c2b68b3717f90e5e1cb856d0b22126c59b86c517e1126e24d8aec872f0dd41cb85a5072a48dc427885b06b2464c3c98393289a2dea1cbc2d5173e1cac41041f1a8e62b520ebc22303ad06c60d881f11fc509e6a4a8ac483af075c13c83528363044cabf951303610a560ec873683630a540898621036e105c9b581b1064909e613c81d90a610a561cb811306ca21d4b3b89410b660e04af4885d0b960e6c121c295048521ee3558a9e90eb4c8408948618af24bc242ec3812afe544c192839a8d731784687439782260d941cb86b88e6f1cdc16d4523a53a148a42ac4af096e317a08fc11f12f515f663086731a550e5e0898397062e0c742d9857c8013) (ReplayFast.packedGroup 6 0xcde13e808b01ae044c0c7c387066e08ec0ce9375031d195e105817a8a4713d436944f1895e2c02249cadd1506254456f445790e2148a146c1e115b1099629c80d682e703cc0b941dd8b261c7a06cc4af17fd022e278808b01b207745f0826517ca0e645f184b717ce55fc2538be884cb13c404580d903ba2f84abf8be917ce14bc2c78b7917da0d8411c94430202226c404882d0cad077676d93bb17fa12dc2c886a90362035c29c81b917de0c3c27741538a7206e206cc08b03ba054c54a81e101162a540c983670b3e002406b869317ca14ec2b5809f095e2f7c06c869f163d054e0a9811303c22a7455184b71542115c55441538b6a0a3413284930e522a840a98a9e89270a340d0879f03261aba146c3630ec9077604584f1012b2a6404a80d70e5230045ff8153895e0ed204ac19303622df460485a706c2124c600408b811606c404a80d70732215429c91cb0b4617cc63985390b4617cc62f845718d50276110809d03464cba045c6bd011616d424b408b8d7a022c04a8769051a077425b8c69171a30ec0a98c6083bb0a341b383810aee0c7467a878903ba1f6c0ae816310111e2658a8b3329be2cb23b4c08b0d7a55fc06b83670702037404a859f14b21bdc9c780a5056a1e2407581a3265e01943e484af18e61da463547c981d655fc06b8367070215dc18e8cf50f921f6e43682750dd6265a3e4cb33165e1da61bd83da8d7b025427885db971251cc62441958f8a176a045c095011606c406b85a3032a0e6429c962d1562092445684b728c106561cc81e081170254045819314fe51cc559408b89e2025435e83670012035c0ca8abd0a721ca4045419589e2025435e83670012035c3b4859303291f0e94285b927611af635e8aac8e3b130438e47bd92825b0a3c4c81b1d5a4cba3b4c76918e51af63b48c488a631ad429843118e520c4204ac09509e23b6c35e4737903e20548c885ba8d7b4eecac685a706f61aa40d880d72ba60a8439486bc8d5303e4ac28579237e4eeca6885a72b1a0a84339950f01ae574c2dd884f10a2464c8ca94331042322a04ac4f1012917b62d3811315a6035c2c884b70a721aa4b1641db85ea524a04ac09503b617b2337c399150517b62f6839903e22a0a0edc0950b6a1df40ed81b103261da467385a717560d842498cde84ef03ac1ed41db832609da04ac363012a002406b8ecd03b6092433786b5095e1cda337c2490b4e58b4456881f0cde16ea0edc0d706f60e642cf958501d6076ca3984af1516238c1da41db95f20f6c58040098eca002204ac363070216d40f083990342167c9c781810eca3b342b0937701ae16143cf873d0f121ad40ed809511751e2606b81930e521e223cfc3810616568ca834789ab6a14162c985048ed3064c40b47658b3e4e3c1d18180836b06d456646d785de1b5a3aec1e115791abe39e86af1fc11d0e1c4830710151ce62d188108e67163c550471f8b1e30aa38ec4af18e11b5e396891c8da716d43f146b7895e1c72343d6a92c9e213a339c9410e811816a2787428273164c09c45058b1e34f2278c3890b6a1df40cb8fe289df03e4a689585014e028c2bc81a30312589c0b544bba776579ca68429b8cea0a6a1cac5a706e20d6c2c995212c6614948f786050fca1fb433a9193103e59f41ca86f50e661ada1aec70f0eb2222444587d1232a1412145c26b06ba1f9c25d87d3051512ee3f287e70fba46543b2410b82165972229c49b08a50d061a080e889470f340b6449b8936211c450449b8806103c2088f06891f3c6c81683fd1e1d114eb518f1887c717741f1425b8252096a1b9c88b0eb909461ae821f04a10cd63a29046865f18f4aa5432d8a92123a178c8c3114d0b9e29f8254857b0cb48f5425b8a7e12ea0fec2fb03f90956394943d2c59094635a87e081f70c3c138963681e703cc07d801883fb0c1459841a583fa08c40d242398b561ca4a5787bd288507de26a8768834b07f40d28ad303ee2b5435188cb153108de12d947a834b06940fe823715ee0d6c1ba823915e2544c56182ef071a1f948c9943115d908e64ca8aee846f09441ba859d046e035ca8982bd099608e41b688cb02fe03ac12a82f10a8e0b9a12acae10d462a6a11cc59d06b616c412a884b104602dc106856523ce08e215ec23701ae167495889870a5a0af41b688cb02fe03ac17382f195421a8c57c42e78b321c34ab288951136464c41684f109de0ee42b8942f119d0af62ce823701ae261c02f92b10a5a544c1ba85b104aa0e1c4258823016e13f410684530cf6159411c867911361e3437686510eb61d74395870d158d095612a8a8b29be2a8212ac5990e1a27ec24d82ef29be2a0211bc37506b62654a3d8237115e0db446587930b7a2a843cf8ac684a30dd42d88b010d4616742d68aa91096232c4118a93016e0d641068abd05f635741c680d70fca544c8c9964d159d08e62cc94b70ce629fa11bc37528f6229c8ca9565296e2a2a0d2c1fd034a08dc57a8ad311960db42de8a9d108208e4561423783fa08dc56e8ad50d461aac2d68a99104602c4251962906f21e3c55f88ab2a26215c06b423783fa069411b82e6848709443f24237857a09541c383850d862a7c11b8a9716a61aac058937b07c2090c06b42bd86e608e412a83850d462b1212ac5b10e720b2a121c4f50e5a1cf4871423985de)) (q (ReplayFast.packedGroup 6 0x1aac5ff4209811616040dec209037a092e0f08129011609f42d14209902e06f4094824b102e06f42d3808b0a0a08242df42e786020b9a104c84f10b6464c3c9944d0f0e1c820dec08b102e082400480d7037a152c2db41bd8412002406b88170ca606f2104c81701160d8c2a58ad504121fb440f957915f10d8e08980d7102e022c0de885b0f26082434341bd837a0d8a343c11301ae0decac68686801355fc00445a38702167c1b386f7271e21343e144eb8b26169c27540b98b4602e233bc19315bd19160f0827904b904560f08ad3105e2b7a085c3150216118408a94f68227044c0d880f0883703c400a8abd14fe2aec20d8ab28a9b153406b45f78b260b920c1ca9306ce09f40c1969514f5157645c80f08377168c2ae4183a59206ec0c14225896e08922f9d2c9037605f22f8c1a30311179638d8561105116de3158b008b232a8c3158aa88b0329c454c455d88be2c4a2a6c5a308bd13b669584ed1855152e1cc80f0836706cc19b42f18b2e0bc20dfc735037d0a36089828c865b0c0419641f78b2e07da2a1c5ab0ced0b560cb82d484bf03e412f400986ce002229bc5ab29d9126e296849a8a470644ac444f38d22069225dc54b2bc512a61b38764849309240d244a181162faa23bc129066d078609481e084f710b41e5422b84f608aa1f4c6891a550f1e1b094b728863182123c68d048d0ec61778c428757169c37f43638b4a346a19ecb9705122e62199c9190b490c2e53880d685e31c54a2c925b09e50b9625485c084ff1a342a694b684cb2ea43428bb483bb19249a141098b462fcc5f88bf90942117a079c27f2c5903c607880f3011604242d3826503ba0b94abf80d7239606e422f8d3c85cb03c4084826503ba06e45e48d1b1a7a0f1c66f426581e203cc0848b81182a30acaf58c1e83bb1a8ca398bc0821303cc04580f10212307c69e837b06a2538465788952a26464ca3d80d68213169c52c80f3011603c425781090dee55fc05280d703464cbc05882651856077422f4109821212bc0cb83e9102e077416a427f9212229a132d44d0d6a51cc45683330e6d04266009473175903ce07880151af203742d380d7239603cc084845f037312dc34b410981e203748e58d7901ae169c69e84af0e5214e40dc85bb1976213c08882e5232603dcb3e880919d903ce5c88c6b18c257ac63d40f181e603c4045810901ae55fca8985b50efa005438d826528b21c5444a889f204e3a248c9881f032e0bc42f8864484cb005438d858f09760c2a0ecc1d928b222548c994332c5a2fc20eccc1d04ca32b2084c08b021212dc2578c131a460eacb1641098a5e169c2c785bb1332213c2f2827e81e303cc6bc80d70a5e042407881d9054212dc257836729b2348c5ab872908ed076629785a70b1e16ec4cc88530f1a07641b394d90e520ed45b3871305fe1d620ecc4a719cd042629785a70b1e005442a85bb109e21448c991950e5251ec1da832b288631ca079c0dd01160424abf950b2a260dbc2a185b50efa005438d858f01e60ec440c84af03b2339a079c5a7002a4b2c0cb870901e6250a084c0dd0116167c2c780d70a5e1354084938f01d60b641b1827f8ec23092084c0f1002a1c6c29785b507621df440c80d9021212bc744837b2c5a095413f8bab067a229a078c52f01e10ec62d3858f13320d0660485f319cd04262d3858f0e2635d4451882b06f6214406c94be81e3169c1d840dd94b2037408488b5034503761c38501031603c406e8581068112ee3898197204d0b968df811105c911de17f897286231c4c18843e99702205c5e44331a8664614198436386f61eea178ccd319162ea45fe82f128990c46174967884cb1c4c174825481d314bc23b40b98a5e266200ac0e90b1e1644132801503c22bba00ac265002a03a42db858d06d605fc0d987c904fa022c07a823b0a021e7c0c7888301ae02e42da85610a6d0996af880e882e70c6493e40e982e603a400a81b30226035c0f08691032e2b542538ad6836709f404587c9031e02e4a8380d7032e064c56a8abf15ae12bc1f440e9a38a15e40b9827d01160e1ca8591bf01ae1cf407495f904ca16d43be968681d30c4400a827d01164eeca6891c50af20e1c0c68741036600fc92292df2a16169c0b991bf0b6a1df48e880f906d6505425d80e928fa4b6c296855d15d2078cb1089ab088a12742dd8851232a065c58c41b38636567c94b81b30cca4b6a188c27d011605cc00a85b50f0247149dd8579070e542c8df876709a21cf48b58197062106fe0df943282e709f42fb808b06c616d400480d71d9a15840b9873d251906d64278851232646542919433036a2b3a29bc73d0e5214da2fbc36304fa0c642fb469586c246622fbd27d0115118e386839f911a1502185cc950bee33744638ce682e70dfc1858173073d005613e80150115097e1b5831b04be011c9d4425f86360dac13887ef04be1a54acf8018836706ccb3143338a72118a0eccbab0d3a19120b9d6310ef903ce3a4902681d302dc05c8172802b0e1c19b833304e2044400a830f0d2a4abc0ec950b237e54442c080b701e605ac074850100724c041534333870e0cdca85833301ad1f6e2c9858f160d1f262cf86a504191e26b02884916da25945ac4769a19a4d0a38fc3fb22811af601c8f608a4750cc54043378a460cda354c4f50665) (q (ReplayFast.packedGroup 6 0x33da055c009015502fe05f810901e208c43ef8c00821304240888112821313d407894570462042413e873d0e5202fc38d8819191e2eb466f8e8504a1064e5d6823719a902fe0788113017e054a0c3d37b0316060e19f95ba82a716742d89289054a05fa087c2e90ae5042608980f10b3a08c4a2b85b104fa0db400e82c702fe003c08785f100ca019c084811186be5aaa084c4f50e7a1c6c40c8729210a3f048a784f922e2156c0b384830562441a078c00901e204243ef8c04821300240788113185204245c2811117ee1cd42cb871505d214cc1cf4111801203c46148113022202fc4044109801203c461481130442042407594d517ee0de41ed410b801232a4a6f8ba281e31f7c004827d09ea03c4004810a8227054c11881130fbe30220a9c009186a044e3ef81130462515c394864f0b56339c05a86b50eea22ac8d3878f257627745da839919b9042ea4480090732042a089c7df022505360048a568227002413e8cf718ee354c299825505c215da085ccd90d46338a079c009029901e61f6807881e331dc38d94d501d31cf487380d980123d9205fc0eb0173135429982d8813b1ab435a8d48812b087c4a4408b801202fa00acce30013042c0cb80d9013a042c0458095032602e41cc801501d2002406b8ab30e5212bc1da8ab481d30d9c93e82e10012035c394853912e502e631085930226035c07884f3017206dc0368153155502e600a8a7f15622acc050827e812b042c0c980d9013a02540d98aad0172035ca898351157d02e606c809503662ab456a84af0b4e124404e409581b2022c0858ad5095e025404e8645051a06dc55680b915ad025606c8ad515ba1aac256809d0b2602541cc86951505025606c8ad515ba12b42da809d0efe2b4c268868522c60e92045c0d9013a025408581930b26022c00480d70e7203cc0748a9e81e7022c00480f301ad03c62c9811301ae1ce4279845e812b036404a810b01e2064c08580d9030d03c606c839903c217b2074c4af08bd036606c809d01e206c406b82c7073206f4045810901d603a40dc859301e206c42a6410985be4c6206cc09d01e2051407883990362035c04582a101b202e466f86a319a902760858193013a19dc00480d7160213c42538b06813b03c41cc81b101ae06d4a6a809d016206f411291cb0b4e022c0c1852f03b216ec427919308ce50cc3518108836b03c41cc91cb0362169cb488cdd037a12dc1a0418783e209720c1c4ed1a79053e298836282730cfc0c541158a52222444591930fa652d43b8410b822a04e41ba85a7030611dc0858359137215b42c784af18d5042e09c811503c2053c23b810b128e060c35b8b8e829f060c08a8477029e061c29d8545117231e45c891f918d5061e0a78183022a11dc2d38375036a216c3c99587030e06c419e41878b4e053c1ba81b5109e464c3b986a710b61e4cac381150a4621448ca818308ee035c2b58187172e573c5c741878306045423b81e102160db411180ad0c0a075c621414f8306045423b814f0a76151406b80091895053e08a84770306042c1c381e10b3e04a40dd8367271e1c7437b884d013e4a140a781868377045423b81830b4e04a42da8c5109821dfc62996d5171206c42f241b58306045423b88fd0b86130463c4183822a04e43c382f906ae1fb440f854f0756170c2578504827304e408a812900121b4a09cc11508ee16d4093c77d10321c6c874411584120cdc0938abd0216045409c8ab1128e29fc1b085a7057d04e608a810b04120cdc0938abd0b4e12dc1628a7f030601b45554127836a04e40da812704122b3c1ab85ca836b049c0dd84af036a08241a88ac4837706ec0dac20915be049c35482d483070de408a8209021622e44a38735049255aa093c127030604e41ba82091526561c3f6881f09e208242d387db0b81060e0da80d7001208240c184af15a9060e0c181bb8b26169c17241b58c56060e093820915be0b5410484f104120d9c29c8729066e170c429878d0aee1a7c7f082e119ea29ec167875b0ca2493a093c10b00da0456104810b049e04540938183036a0b8c0dd8b1311ce0e520dacacf05122b32093c2090496223c1048b130b26049c2d38493022a17040da82d48497049c08a85a704121304125859312a22a0453386ab1511092e10485a7024e124c12582d58012035a125c1150412049c0da85a5160d04561048115030606ec09c8b12837708241ab918705122c020c1c337157a0a2455d4115824e106c104888f0412169c0938493022a167c2da87790bee0d9c3888182824f0e6408ac5a704120cdc12492bd0b8221448ca8115024e092a08ac2090492169c95e85c110a2465442791930226035c19b81150eba2aec2be8ab0822b16d43bc811301ae082495e82490b4e06ec9d1811484971d7455d8da51561082608581bd828a03c2023c0f9061e4ea402383828217042c12582090116042c1ba81bd05aa12bc2758c2485ab022c1ab856d02150826085808b037a13ac604410b837a042c2ae8aa3001206f4085855d15322a7c45c84af14fa1ccc16a410b89ea042c10481bd0b22022a104c1bd29aa1aba085c209037a022c07883992bee03640858c2b0372178a085c08b06620d5c078836d037a0ccc2978bf90e120eac1c291bf0e460bdc2bc8b270216060206cc0d9181202e46004363980e) (ReplayFast.packedGroup 6 0x42e08f81a908ce120c23b82ef003602e49dd836101ae042c6bc83948353047c25b82e1035211940d282fb05be09c49fc87c8835302fc170811984e202e407c836b01ae4ea48b381192a920b6c0b5855903fd047e25b82e1062213040d4827705e60d8c13880b901f20dacb1b94d1238a035c08f91670af615e408c84610a5601840b544c1896e0c44260801b0987089415294730029130625b83111af2011c19844b7825211dc183830105b202ac09a813f02960424a8983310a6e20cc41581f701e112b621b85fe8937080c9f5449988121fc424c83a485ab321c24d8abb05aa08c4628830706b612b463f8375294222bc0c89592895f1e0c4549432895b31e4a8984ad09360b54118871b0aca0c8c3869108895b0b54118877a894f0db44658b5302fe0f8405184a18b7202ec9bd449b85aa08c401040098012308a0d2c00903490a3e004828e892700243604491801231da241c009188111de00487a688cb002423244678012578222fc0092481114e0048a8e883700245c243c780122a921dac00918690ec60048d348757002468f43a58012154a1cac00917ed0e360048ca88707002464e43638012324a1b0c00919890d460048d0c86830024693433d80122c1219bc0091aa50cce0048d1286630024677432d80123562188c00915b50bde0048cd885d7002466642e580122e52171c00918c90b7e0048ab885b3002462742d58012320a167c00916110b1e0048b10858b002457342c180122e8a15fc00917b90abe0048bc4854b00245d842a180122f42146c00914f10a2e0048b7085130024598427f80122c9213cc009163909de0048b4484e700245bb425f80122daa12ec00916b9095600484c284a300246a3424b801234ea124c009196508de0048b64846b002460c422580123012104c0091a6507f60048afc83e3002463741a38012345a0adc0091a0d04160048c5881ef002460640ad8172035a053c4450ba6111a010c59d238a06ea002c00919ee16742d892b10042001c002820d01ee4a240bf80a7008202a401a833f176a060c13c818b020a1c6c056410599ce33742528cf30b5233742268c5319da03b42ca8da110321ea207bc00919ee16740108007000a083495885b1008a00dc07b803d0e36506c19f818b020202b46768cf309aa2b7c629852d0ac620640ad81050889056e6738cf30b520f3c28187d1111214a2082c651065a22243e88536815b002467b9513130e145c19185651032334487894ff21fd00860048ce719ee1674010815b19e6105c4c38c0919a233b40d1833f0302027ca2688a7101e041466e80ad28e62ed20d1c59d130e017c1658241013613f20adc009004233dc958852d0b62167467684d503460b2c0c58241114a056c94286a52b79068e1c28c950a8602e456f4021801233dc2d8859d2512075c0bf855f18a60cfc9598c950316024c0d1802115be256c67941e1a38a00720ecc009106d01ee43982348037064c05c831b003603e406b827329a20b1c0518461021a01ec0b541d78b3a56120c1c0b901ae543c0c1950a838b002469a8d47055e30d20dec0091a8e5a6463741bb832602e406b80bf0aae16bc2ce85d72a1e542c3bd833f057656ea0b6ca5902da4e0c052810c837300245d8961319ed06d60048bb119ee3364a6f8c048367114c24d81b31142101c89141b38826587a0d8c0091762071462741a9801207f462782ff1689064e00e8173817255fc06b4117822e2dbc3878b2e822f1c343898b32822300240d440fb822e0594030817f0af62322074c2c706da05fc0bd85830f61007605f836d0b3a02e406b85af0aae175c1cc801d29ca1c6c07d86cd0dd62314a2b811100ce016cb4e87890642079c0b98d1128ca03a20b9d0d7219e429477782c12169044605c950f01ad03ee05f859d0172035c2d7855729cd03a66348c7b0c8e317205fc0090e3631dc3be90e8817302e41b580bf02e6011e05c94eb017e13d402381b101bb097c07d4047817253ac1b580bf09ea088c02381b0817303a411880bf01ba02e4074811103264b342d581b30e52527c453919528860f1c5c841b3a8ae0ec46ae4193822202e46298c47189257ac5c4411181d2232c05f40b9817208c407440b98fbe02fc0748111036602e4647814501ba0de40c941b3817e03a40888c9504d60ba42d8838706fa062a05cc35f0b3a02fc05c944301d6226c0bf878d06da0c445cd80dd191657ac6464111a8ae03a607480bf0012051406e8b9518ca31bcaf58c8481d3002438d8c7709ea03a4a6a811082270d7c1c689fb0ade0a2a088c7df0012044405f81451762044c06e8cd882270024ae8411180121f7c67b40bf822208c405f811129d6044c5f08bed132a2f9a089c11104620444a7580bf28ae06cc089835b132a35741778c3c822706cc05f811128ae1674a75864f022506ce0d980bf0222515ca7581b518864b3417541b5817e0444a75839918d21a8c63941b3822202fca758c528227176c1b6817f04ee312a088c009017e044425094d1238a30d42bc8c29237e2fdc36b95cb1809044605f811309ea0dec06c81b3070247f400485ab18de02d408841b389ea02fc08981b18e7a03643be90ea832f00246424113801254448df80b10af216848e28c6f0e520dec088c6b50eea22ac8d3878f257608d4b4d8b948213002467540f18012))))) (q (q (q (ReplayFast.packedGroup 6 0x193432582090b6614842bd800d0b6617541054221ac3a340a105c2c505d606441758351051e0b5c10541ed84060574046815d0a3e489c421849a802f005c1b587c92c7e195a0e2c38305d62534082416f90f2489c0e2844902de0b340e1810105c24ac419981bf07050716166815d04065894243416fa44e0b341f6820904060a8a0b5c77d1c51043600680be81f708841b28193017203e4a68831901ae028c825810d003205bc0b5860d01f506f62ce928902fe400c02d92b2835b097c16a411f815606b41c3811f0322044419e85b3132a0b3a08fc36301320c44084958501fa105c08f41ad815606f40d2819106c604240f6811f88da06b408f41bd81560e6406c81910985065e0ad82eb2c3a0e0a023c20b058e00340de8197038a011c15f41c5a77605141d882510d460ed2023c04727760cb46bc81c4842f1a8c00a40b5802a02d4112420b801a0d8407882ed032202ac0cb835704a216b4078872b03a106e61d98460813316342bc857b01e2167c08482f7013206ec12e804701f2027c198904b02161c340dc801b08c209dc1d9852d0ab20bac25983b90cb6500c1b941b98b3e06e208cc30f023102662cf814d062202640f6c2f70372544c1218015036e1a8c1124099862204242cf857f0af203c419881ad023e14d41b182d906d606e41c293d92b4206340c5809903d908261048217041608ac7884269a19a4352130d3ab207d097e38787131aa9037606e830105fe0a3206ec28906120b7a036c0f101ba0b1c0c8806d032e0be41ab814d04d609841c9826904a2097c3f580b10f4623040d186690efa1bba135c06d01ba03c4163819104d60afc0cb82f904e60ca403a81a71d624f147e3426b832e03c416382f906ae190c07882612ce103760dd806d829a03c40558191058e01b406e4269a9f2098635388d504a1097e24e80ab032e0be4b3894f9057e02c43c887a500ee02840d184c707610976a6881ba84b718cc9a64259a0064f32125c1911031092687790f507ea3be2121c2d901e204241548362846f0dd41bd822484670b1408282f905d50446055819102220692118c90106b6090a116c4e3093108ae10b83f91e4d085e104820b081e0fdc789420b8826104438f4209891e40b420a83ff227507fe18387ce83fb261c1e541f183e21bc444389a283e31bc40f8840707de3c4a0f8cf0707f6443a060c5490181078e0f1800d19b5078e0f181a5032234a4183837523d234da0f1c20903c653ac16a41e38412078c66d957f0412336c0f89457195507c6697826b05d208241be96d083c70e240104043808651ea0ecc79512d107461ba8932837b09f40dd40e5860203920d4c6c30d023f720bdc729116d04861e2851081830bd4060411f89aa150a088d3770f9103962d587290a7e0d72070c70d0b2e1d8a060c72b06f21c340ed942b057a2222021c7950a6d00361c0800d0b664ddc990957f06ce010ca9480e1042e024c953817a80870d9c00684a92642010cadd857f2afe06942d9838126ee544c11885772746039409081a901820e8c59d86e90222124438d81d907ae08cc16082bf05520b92088c20b01320a42060c381001a16cc0c580430aee06a408f85170a3214b49d1812106ce12a499095bb01ca16342bf957f034a4ddca89823126321d0402081bd10ba0304088870d04e5044603a8e9909d23b82060c2e103a20a4ca3e92ed06a6078c116811100ea09d437589971dd63bb47628ee31da203047704111822209e41cf827283a3439c08880751ddd06f600693210952010c98c874100820e042d9818b0aee06a408f851727460d9cadd80e52afe08c42b3851902420b842bf811d034a544c18b83770cd2124422282150dd218944a081d104561aec13481bd2cd60b8c17295eb03e106f60cb836101da1cac7d241a9870200342d9818b264212a44ac95ef2631047e00680e50aee55fc118811f03520c5c1bb8669092212ec86741a9801a4c8425480432746039408f86eb16761d041d186df070216cc0c58577244e0484abf81a5046207f40d481bd04e507f613c81bd8a9242020d4c00d06ce010c25493212b7621742c69513070208c44a08261043a0d343808541112a22748c988130352565ca18838c83531dac1d54121801a12a411882a106820cdcaf5824a823f010c1b3800d09524c84add857b0aee0b842c6957f034a0e042d9818b2a2608c408f898b024209d412f411f8aee0d9c00684a92642010cadd857f0af6544c1188317023e0b041c683612bd60922090c98b04ea044413c82730a92118a08fc3790aee0b841c0800d0b66062c08093212a2655fc1188367064a08540e1845704b20d4c13482b90fb246540de85ad0e560b0a021c00d070216cc0c5811d26ee12a4118836707c205ec9d18b3b00861ba426840e1806e00d498c40d9878e07f4a398452801b003406b80b90462036439e856121a2096c299833c801b035c05c838104620d9c070932f1012062c2bc8693007a024c072811f00da0674b2294c90ac2003407a92c904b2124438d88cd096a433a08fc0d7017203849978381031615e43498093101202ec03288810b71046e12e82370d4609fa072c231092d038606b80b90236048430c81a50462096c2b0941d09221c6c867400d87020d9c070931f0316039400683530afe4e3a070c38106ce15e42c280e1271d) (ReplayFast.packedGroup 6 0xd3476240c583ce4b647d68427264e0d04102902b066e411c00987c10f5a0adc76282c3018a40dc7b3843308f625d47ca4351a5a2411a1a6d3ed1ece030c7e2434198b6084219bc42725a1031610780c51d890cce375904886633e540058fac865b0d5c3e3432b91222032190cf2d22b60a548a3425f84be457a18cc59d06310c7604f80d3073a1e8218cc0b928d2035a18bc615270d0c4e2eb86e30ba90c26413825482c70c240b1943504850c2e894820d22d90c26010824286071a8c5a0424384860c4c18781ba83a316ac39481d08487090c1818305a77607fa181c00d0641090e006824302c60c841b4809902fd090e0b1816903730e2412e8243017247149dd80d70af615e40ff904b03710bfe1f6865c85fb0fb41d242fb87da0eea17cc3ed07810bce1f683be85db0fb41ec42eb87da0f4a174c3ed07a909561f68254816f102c05b42e1881a02da16dc409016d01ce03980b685af12cc05b42cf895602da164c547016d0b1625f80b68587101c05b42c1880a02da15ec411016d0ae629e80b68553100405b42a387fe02da150c3fd016d0a561fd80b685270fe405b429187ee02da147c3f5016d0a261f980b684ff0fc405b427987de02da139c415016d09ae20980b684cf103c05b425f8cb602da0fbc53303ed07161fc81c484b70d646ae40178022005a114c3810929088e111822882435034090404386ea010a124c12909cd090e1c481ba800b003400241ed887a07b2028c05104b508ce30a84ac845716749448037238108869bc96ad0365083620180b68417018c133414f8322053a104c44702da13141e6407780ee02da0fbc3db03ee1c342cb832b105a51da0ffc0b901ae5344a878d790ce507f694981fc83e3052c773418f831e02da0d9c1b3089602da0f6c20f0c05076e1e880b6838b09542498825000255520d4c18d031625540058898834700341934197832e0c2418282f3157d065e0ff8a6a831f0924a7f8ef507f643b20b6c449041202da08ac44503e202da089c789016d04161128191078d03de28485710a0d03a62a880b681ab0c0429f87290b560452068c379038902de00680b705d6034401080d50b62158c31340d5816e332c05b82eb19a233242d6802115a2516c06a40d1816e003466380d1199202dc3518bfa81a3003406880b701d2232c5d340e9801a02dc6638cc92bd63342068c0b7001a0baa05bc0e9031e0344082811301ee0e2405b8bb71a12563c67d94e90992035c01092b115c2544c2968d0324aa038205bc18f01a2044c2d68863032e02dc5bf40e9831e0344089816d176e218c5bf838701ee16c40c5872b0e5203a4092c12501ad02de06880f7031e044c1c4859d00422a143928823016e08345c582d7177105b60cb85ab01ae544c0b6419781ee044c0c783752b0e0e2401087e52326065c0d180d6832f544ca1780e8831f03448f0837502260e443f2919328f6035c68586c501ab544c07440d181a203dc1cc8d01119630443518d0a81a30e6407b8389003a0db40c78113034a065c04680d116560c0c03a85bd063e3ac2068c19703521f943f591930f46076c074943301ae03dc1c4801d034a044c4658b53013e0f849bd80b101a201d45a48b2301aa2d2a0edc84501ed06a61ad837502260e420cbc3750226065c0d480e904e20c349e887012846165c2cc8cfc835303dc1c4801d034a0bb41ad81130c3608820cbc0f7071200740d2835b031e044c0cb80e905da587462a4197916203da0c7c0f707120084089830b04fa03dc2ce84a682b71ca406b410582b6063c1cc81051a15063e1c480f70042044c1ad9187031e03a442281a8831f044c3eb87e5232650cc06b811306b6461c1c480f70042065c0c781a995c2340c16b8c54832f1b2408981a882b7044c0ad8d0106b6461c67d415b871203dc01081a506ea044c36384b902b603a41c288450b7a0b2c62e836d01620be45de80a10f49056e1ba811323021f948c991a51a1504168f08113230d03de1c480f703b602e412e81bb06664eeca878d790ce6041427740f786ea0e2405581bb04660b141478357075e1f948c98a71020a0ccc0ad8197289a16b4092918d01ee1dc414a82ab0e46546a082c2e1071207b408281bb06520c8c1ab81db14e2599c19987e523260e14092815b0b5a2354a2681d10d4e03dc39181cf26e507b608980aa83470d6c1ba838928f622bc3c98113071e042c8e388451889044e08980e92a26068c2d894570ac6189c0c881a48347068c199899506a1044e1ba82ef03da068c0ed8113238a33fc1a841ed8b621cac177811329d6064457581a515c6189c29680e082270e240dd811303222aba0edc1910589044e1b882ef0322069457583990e1e044c54241c585ea1cac0ed94cb111615a47b4416f82de0c0c17e82d882df09dc17c828882db1cac07441118b561ca418381d0803b53ac00e40e981d2003464440e9994203a41c48375022247a464c40e9871206440748ac082233114074c021070501a6034811102b207b40b7816d03d207145dd940f01d22d0a034c11102de489c166806903d20714aef86ed01e5071618e831b017d044691381ed022205bc166806904162e7420b82c9167504460f692270222316c104411180d2082c0f2816f0b660b340e18101001a4ac416282eb022206440e2420b83da05bc91382cd07ba)) (q (ReplayFast.packedGroup 6 0x1e43cb91b724a2020497b82ec82c30adc0169037085e40fc00093a12079020615682d3010103ee000903d207e03ec0acc757206903ee000903d019213e47d684f526620332073c2ed05d218c431c848b208640ac7b386df26cd03268248129009e00b481b80cd01ba4114000903d01ce13947ca8fc5019e0324061903b1e963d9c23a965701f603e40dd40e7800240f417e8751107640fc92882ed0c62410c36f80f281bb187c41c40cd805a40dc000903d208e1d2c81f80c5885e0ada016c3cf0252000481e802d208e13dc98988030e9e20fc81a80d705fa149c27181591f2900b600083cf00de0edc2238443005a132c0278129207a022c0f387f501671e2c822408b80020f3c03783b7088e18f481e931d0cda411427093050fee20fc059402d80020f3c03783b7088e00a40278129207a00b43f987f70ff6494441f879d262601e482381e70c7a022c3369223208a1384059c2fd0eaa13d427c90352b56023e1688fac811700041e7806f076e111c81e92512626411c31e81e70886013c37086e72086410431886070cea0bb427a84f91f5a2eec815819b03de07d481a86f3243900b600083cf00de0edc223903d260a4114221802d03ce0ccc042c61300fb19b42f48716805b000481e9305208a0f3c03783b7088e110c014804f025201e43cb92512626411c01684d108aa0bcc303934b208100b6000903d0dc21b9c82190410c62181c176853305f10006047903f018a000421d8421085a3b1481c9037009e1804014802d00fa04a42ad8d650f3220d417984550c0218b43cd886b010901f6047903f018a000421d8ec5085a40dc2109039009e00b403e80290c0235940d2879908aa0d0203ec0c5000210ec762807d1f89021636a82fe81034bfc815407d8192030c09e81331e960cc47b34031898a0692016d049018a000421d8ec500ea023c81f81fb206a09d40f384212072174c07984c7034a15640b080d71f8a3eb406184ff1ece4c1c823400180020b7200cc0bb00c65b42000c02d018a00c42ad903b011e40fc21a84291ebe40dc81c805b0c0218b403e801926e20bfc7a5886910ce18ec0498835236e080c81580012629006603e80c5006215547af805b085240e421a9037005a156c81d808f207e198c36482610da2412482085c90b9e0214040820301ae40ac0458f4b01260064865904709fe3eb4073858b08de19ea045d2fd0fe617bc8db9557208d021681d863b23ee3d2c81592fd0bde08fc119407d818a00c47af855b2076079c31d8f4b019a3f12016c0c50062156c81d808f207e0b7421a84291ebe40dc81c802d03ce070431d91f71e964eac821845b011500b6047903f018a0b7421490390c5a10d481b80311ebe40d42ad903b00fa18ec7a5802d26e2095c1308753273101f6047903f018a0b7421a90370c0210a481c80310aaa40d481d82130e9a1d4c8239045244a4e547d685eb2085014e9d590430912124a018c0c5006240e421482dc80630cd481b903b011e0f3c08a80311ebe014c03e80851e9618ec0b48165206a042c07d939f25bd0216029808f207e116c04291f72756410c045c48903890216047903f25fa1fcc8db80530c5a40ac0e08059048603349ab80ab049e5a5c192407da0760cd481b808f079e04540188f5f00a640fc316828b00fa3d2c97e93710fe61b2413091b723ee40ac97f85ef0e5a411a03ec031066a023c1e781151ebe014c14580b90c75014e06280830ac1000697e8f4b0002015c02c92431f5a40ac22a800b040606947ca835d206900c619a808f079e045481b903b018a40fc27a805303ce01f4040808501161ffc41a92fd1e96024c00c85b30061022e31682ed05d6000425284b1110900c626c80c5011e40fc31683cf0c021ffc402883510d60bfc36482610da212e40459041248600c47ca80df219614aa042d1d51f89014e062855909ea0cd404783cf022a40fc316903720760d347b3805305664dfc3ff88071e961f1401a93eb2056066c0429625018e02ac02e80ff01ba3eb47ca90350062036c1928003055a02cc0e6434d818a156427a808f207e18b431d8f4b25fa4dfc3f9805924a240ac17591f70912410a19ac0c5086a0b7676282b7866e40ea062c08f207e031415b903b052609ac16e42b7866a40dc15b847508e20314047903f069a40e41548ec502ca05f21a6c2b7066a40dc23884690cc6142c1a683e328150d3619a9037056e11c423a817c866b0314047903f05c20a2416ecec5207205a416e42b7818a0adc7628169011e40fc19a9037051240e416ec2dd274d0cd606282b71d8a05a481a808f207e4ba43a99044856f023c81f82a905c209ac81c9037207654f4822808f207e1d141a840c5811e40fc19a8ec5055240e40628335011e40fc762826b20760b8481b82b708ea3d2c0648fc4856f023c81f83351d8a0b8481b81a50f0a0ada19ac335069a159a19ac08f207e40ec1608293206e40e497482dd04670cd482240c5adfe3eb2047c0c520720d5c762843f04660d341ab8ec506c2224c81a83650dd6023c085436586ae3b149f2836186ae3b1421f80c5207208ce81d8279046640da1aec13f1f890d5e19b903b018a40e421c828f206e4ffc219938324510d362e99048868320d41794337819e3f1215bc12d1f29031621393271d8a0adc81d82c3018a4c4481b42b7a64e) (q (ReplayFast.packedGroup 6 0x12241844055a07200ec7628001206e110c375808a804b008c81f808100763b14000903d083a40dc0129045260a13843fb883f05f90096011878b207d008e01d8001207a19443ab874b206a411c02b8055000240f43a890450e96411c3ab903500ae09347d6808100763b140128419206e03246b28f950f320a7441a81431f8a41040118f4b007a035c06183df011e3d9a012c001207a1d44822874b208e1d5c81a8057049a3eb432486f90ca2020401d8ec503664cfc7ca802501b601e43cb87ab2652041a02bc001207a1d2c8238751208a194401d80dd088d01560f3816880a70fac823403b8076000481e814100a602cc02a8437207e000481e87510e9641149a0904680a700ec000903d017240d201dc0b300aa10dc81f8001207a056401d8fad0166015420f9039086e40fc024903b000240f40418069034a40ac22a805900a61d44822874b208e0b44954403b8166015420f9039086e40fc316803b0102012481d8001207a377c02b93cf0ea2200c822883f05fa1d5c3a59035208e4d2c9459341208211547ca86d10926137426f848480ab0204024903b0166000481e903700fa10ac81f87570c021d443a59035208a411c041824d26c23eb4815862f00aa03247ca829d0286410422c86d101f6079c17f80d710d2219c28e8835236e0bec96b81c90a920ab412781a504520c8a07dc001207a02cc03e842b207e1d44822874b208e1d5c81a8081206e09347d680c91f2a020c0309322819304c4116407da06e0204024903b0166000481e9039088203ec064904309120bac3ff8835026e01f4822874712c2411c824832f208101f609b9039000202cc024844101f6020481d80c9208612241758801104e3f1481b8613029640d4041815d0d9201f20aec049207602cc12a845b23aa18ec7a5414b8c26000481e874f1072411a09bc0010166012422081372079032600080b30092110481e80c9026f23e433390350e9e1d5482388392089032681c80010166012422080fb206e020481d903d0db2410406490450eaa1d1c4b09035208e1fcc9b092512056016417640c98092000405980c9088103ee000903d0c6a18c431c9047208640ac1039361206a1d5482280c9a4ae4122047c093082e02ea024c001207a02cc21e903f02b202cc000903d0106012426281a501923e5401b849b2056023c09b81e7077a03ea047c0c91f2a02cc21e903f000240f404787510e96411482392a9053a410c0a186cb208103260598083009213140d28001019240f2047c0b30106012426281a5000240f404781419f2a03260a08fc4811f02cc2129039011e0ab4041843d207e18b401b849b2056016417688070f8a196497f40498166020c02481a50192079c101902b0daa04de05984252072016421e903f086240dc300862d000240f417f938b10ce3e548db925125fe0bb4156810309ea55747d640c98166020c02481a5087a40fc000903d01921d2c82382d101f73eb409b8fc4819302cc0418049034a10f481f8001207a1d44192904501560a740a08f94809302cc21e903f086240dc21290390092079c101902b0102000481e874b208e016431682ed0ffe201c41a87c50fe24bfc3a88f95055a411414e91f280931154059843d207e109481c862d01921fcc9288049011e0bb402b80591f5a0b34815408f800240f427b84f9011e411a024c0b3084a40e4000903d009213d427c88651f590126059843d207e109481c862d086240dc000903d05da01249918f9508be3f12064c0b3087a40fc21890370c02000481e82fb0fe213847ca9045053a12f2059c001207a02cc81c82a1207e0a4481d8333000240f40599039052240ec150903f209203240f690348193000481e80b320720a8481f827f206e1854909874f208d02e60a58fc481670f9c000903d0c7e192481f874b208d020627a8001207a0ae429f8081207e05b43a587510eae411c8229035016602e4041c08302c502e69a7902b272a069422a84c520763d7c0ee903900b2014a059c001010240f481f874b208e14fc15c853301f60cf2040c001207a14fc299808101720cf2040c001207a0ae427a81c102e202047d684f9207210ac0648ec48103000481e80811d8a057481a875501650706000903d057214fc14081a482e3000481e84f5208e13ec27b8fad130240e20b6c001207a14fc15c853309ea40fc3a587510eae411c8229035269e085413a80fb14e905a6418827481f7000481e80fb1f5a13e481c8649207e13d43a88757208a4e5481a91b3269e410c1568315061e40ac31481630286015413a9041039617f436591b710ce0bfa07dd03f02d2000481e80fb0c9240e40168ec50106058c0ac4169800240f496a82a1207103ee27a903f000240f43a88757208a487c81a40cd82923f12064c02d20723f1406483a7206d03260169039000240f405b842301f5020601683eb207100b6000903d0546000481e80cd0102079c01684f509f23eb45dd902b03de4cc481a402d8102079c066802d206e0f3c0378001207a03240b4903f02da09d43a884c51776128c8224169805a05860629036810300b481b8001207a020482282b7085e1d4481f40fb819e40ea040c02d206e03ec0008081019a01bc9a0817081f70004b3a8081819a00b481b804f079e01bc0948001056e10bc81f80fb0c5a05841048f95004a) (ReplayFast.packedGroup 6 0x1bec1314143841e185433381430ba602120a1c6650cce134a03ec02300fa42b20a0c28f215904de96c937a82631dec869410b9dca0a3c85541078ba2235a082ceb7051e3fea07dc0e901b71c3c46e40c78cca199c06d80c701bb0b5c0f140c781ba184430a849d0cca036c07986670b36218430b86131fa2031c2ea800101f6083c8528f6d2112197c14282a705a903ee30a80dd1fa2033c77040e79d660a547f740dd8cce09e4161820d0c22185424e866501b60b3c23f86170c26177407380dd0001039e16183e705563a4c0638eae81bb42d477190ad041e081c01a92492116417c7d8828505620b5465a967303bd036e33382c481ab152466f40d39d623fa41618fe4819b14d4966823881930a3c7de40c58e7a05ec7f0404f809e44f4790828f223902f6338811281733ccc8a5828f225d02d681d946d00663c0a027c04f22220a54784404f8586013a059c2ef285902861548eb68107020c0508ff504f23ffa050c2c105263fba047c0e502560352045c54901a1021685490b9051e3bca041cffb1fe20a248044081834a003456e837507322a441ac80811616544c566820115fd02060d28399152203cc3ef825b05aa0bbc4228acc80570234015407d9dce0a3c84e407985ee129400a406d80361332034d467059e0eaa029c1a70001006e006801b0996131c02980790322069405681bb0ab203e40dc4053893a014c0934057816a009c08281a5002a0bdc0da831d00d1014e13b8027034a01d417b8015089a0dac084804b01e202642cb80fd01ea047c0c083852a2609c404f80d70b52135402381b5016a57a423080d30b0a541c3d087a306a608dc9ab9561067608746b34047870a0674280818d0b0a08f2013c0270375006e006801b0996131c02b807b0216011c3b684cb098e006c00680570216011c334807d00f606940c88081049e079c36482ad039e01b41c980830fce0abc02982e481070e4c86d90692b1e1f9c31781c705c646548db94c110ce1a2c17f40818102020c11a958f0769020e1c587eb0f46020c1d8839704a1020e1c587e50f96087cac787d50755020615782e5057e106c2cc89a480fb127415282f7002a0b64050844d11b603c2023c10b00f60694055836b008e012c0c88271061a03f40da957d02d608f203dc1ff0375011e02381ff023d015e00684cb0ef9006e00684cb098e01ec00d80ab034a06440db805680f7132c263801b034a01e40c8812680af015c0824079899657f2034c1910132171202bc21705ed015633f807a80a74654b42404b8156064404c9584805719c4015804a809f3c5413c8f2080973acc75d82891d6900ee00d802d860a06ea015c02b1fea0a3c7ff402b85520b847f7402781324712012c025057a083477040259dca02dc84d402380020664011802503ce083c102802d0076012c15180b7216e009c82f90990c2618dc9ff941121723d3c85986eb237a179c02790b1197e182401586750d9e1ecc39388bc809700b41648ed11dc63bc423c87471dc23bcc777861527fe504437591bd1d1e3bb42f3804b1dd6013e239869a809718e402c81990c1200ac33a87b3236e07d439381ca807700b400081990c7a0e8401d8ed11dc63bac02c863904fe182477093ff28223a3c776802b0cea1ecc8db81f503961bcc156873a807718f415180b721324b3c37590b8805b00b477282a3215500b614882bd1dc5009601281630119009601282bd054642ac30190b8804b3b8c1488024804f42d43a390b6804718fc011931107ce009c15e80b72136180c85440279dc20834012cee50c063bca011c63f0002079c107820500463b440128ee1041a00cc3078ee527da3a4c013866b0bbe18443098eeb1dde00a493b8eec8053066431980510cea1efc3e287052781009e10786eb1de5009698486c9004a3b9401382971dd61edc74980291dda0c5c7794029891a18cc028825310ed009e012863f05563cea012d30927fe4fb4a0886e71d1e3a4c7768eeb005646e40284023840a0af405b8023004a417483086eb261100960f38023016e0af40008199004a426c9f68f6d004e02f47a640278c7e1bac8de90a50e8e429c3358611214217849f68205059203a415c8027034a12ec581846b0a3607aa013cf6d03ce0c6c18a920d2146098c319805104a619d43e2870517cd009600080270c7e06649848615062e1b2437586e5218242fc31986750c12009402083c908aa1edc7b780510f7e21bc3da885f0d1e06ac379870304fa1c6486140259ea202f41558f6e804702dc15e90a9218e4ffc9f68f57017a3dd2000c001207a00ec762802304e60af415180b7207e40ec81c90370c7e0ccc9674023804a00ec7628001207a0334011402580763b14000903d009601340278fad205640e40129035244e40fc3a58052804b00ec762804d2056013c81c864d00963eb4000903d0eaa1d3c822922b208d008e01d8ec5004640fc0b0803b1d8a00a40168001207a00948238747208a41243a79035004640fc040803b1d8a108c37590392a76021481581e724d100b681d803b066e3b12012c023207e0094334802c804b00ec7628023207e031401d8ec5004a40e402a8023207e000481e90370fea022c8228667107101560f3802da09200ec7628025207200b40d28455004640fc04080550c2a10bc98d903b0d921b7c07390431002)))) (q (q (ReplayFast.packedGroup 6 0x60a016c027001a01ec00080ab0325009e0168027000202aa013c02d108a01b4013800d032e3f3a013c06d009200b40eb80fd108a0daca0d859d034a009c03495bb015e253c02b82cb012e0d2c289406d805a21140d1402d834a00b4036807300ea003419482490e3601ba039c0491d5d01be08b8fea80db00340d2816f005a190a031c59d06960d14120817e805b009c000806900da018c029859d2b7605dc02481a5001a0ca4016406d804e00042ce92b302fe58acadf40698b3a16c40c3405d8b3a16c405482b508d6157c06f811d0a1e06a2029c0012512037c029805d001a00042ce85b10bae01a494480df243201241f2808480d3131419481a50492425a02ec0012512506c19f83430b62167433086dd243200340ce97090002174c024805d04d2044a02ec0010ba6012400680a7098a25040d2876900ae544c18f405780ae423c0a48ede80af051c0f8405380024a2406f941b06860cfc2d8859d0cc20124013800d003e4864026951300a20694194824914b5014623f847d089e07e422887690229013618f856514b50126024805d077a4a7c94440498b624dec0c5805b067e54a2016c02d028e04fc74c402d9dbe04f47cb40018002009c006802d03220b1c0d2814d00920dac00b811f0476011c06c4049801a00b40d2859f08a60a342f9805305bd0006013800d00920264000818080930034013802d062201240bc800186d617cc0d880008093003401380f3025201240258017021203c4075803d023e544c02380d7046e0f6a024c00d004e06c49648000804f0134028802700920e640d28191001a049a024c00d0732069403a8191029a06dc0244027873200340c980ad028a009c12e81e12a1e03e408c85b3014615ec0a6877d00da02ec0dc820b0ab24cdc034825e80a301341cc800d04ee06440d28145023501360288399001a00740d2807516a60db42ce817f001a00742d8804d0b7a0c9c0cb8ede80a3003400e8399034a232c0c88b3f06062c82026c63b077a0622024c07900ad00ce37084ce801319c4004866a805f0b1406e4013a26245341478f348013031c30a8667002600241038c5b005100960828ff08013185c06380132076002430a86110c26199433385dd03ce009487d911922c241ec01993f70f6646dc01783e705563e049078050805f002406380130c22009487d861322c2185c81d81e70c2a446401993f70f6646dc333804c804b19949078617018e004c81d80090c2a184c33385dd0bf6079c01283e7055646b405a802f00de01240288f771f0635ac7ae4049a0da41f476b80b720f24b44024405180a23c7c87e930b016e4594968915480df41cc88d80511ef500be3df87b5035600bc3df87b5035601bc87f906d1df243f47bb8fb7016e19d412980ef21f24b44880406f850a3c847c280c3201d009630b80c72076002430a861303ce01bc3df87b5004a426a037c009018e185433381e7009b423484d9061215609fc02c885925fe42ec93f8fb3055a431428c95aa80931d2483f402fad7e43ba014c10b21350096019908d27ee430a00cc09d1e71004e30a8667002600640128029005e316c042402f9dba3dac0618fcc80530094009802e804b006433386650046134a00cc6650cce134c2ee82ab0032009401485d30092050477340498cca199c26980290ba60064009820720c500a60098029005f081c83440298cce18542ee82ab010900962ee86670556004c30a802520ea081c04240258032199433384d30c2a127a00cc5dd0cce0aac30a80252132199c30986150a5a17741558025001200a400c82a3005d00a60098615040e4172012c5dd0cce0aac0098665099e115400486170c2a184c2fd81e704fe0094103906b0eaa41da012c0b70a5a009400c40138cca00a4009877a805f1d5477a402584fe138476486551ded006601780248027199433384d30052070c26780090c2a184400980230b36013400c40298386199433384d3099e166c00486150c221bec0148049009a550400c404d8136024c24040498bba199c01482ab0cca1bec30886130336133c22a80090c2e18542fd81e7009a43a402480b91dfe3cd47868ecf1e2e19d401993f70f661ee48db81f50ff201f49d940498092016c85c90a9212e0a1413f8033035604c43dc96810ff2182c7ce404d80de01cc05c804d013b44d41479150809b01342fd809d21e6413c88993f70f6646dc93f92ff226e0ab435c409d809a066c147914d21ee4144319867527ee1ecc3dc91b7117a1fe40e4807d87861c1c04e40298cce199437d86110c26002430b86150bf6079c096813700523cd479c8f331e1a01f4767402980e6030c8139025204200a47e441379d2e3de46198f7d1f1e0a3c3a48f7f25a23e42096c6fb0c22184c30b86150bf601247ba90e1215243a4872807d806600a2017c02f1e1209fc78a402f854602dc8884025a24a450c1478f28804756043bd401386fe0e6c37d91ec8013081410780c70c2e185430886130cca199c2fd81e70002002484d90c3004a42ec8308ee502164b647d980231f32059c00981331fa9004e96c8fb3217e426c0cc808125a2431437a86370cfa004c3418194804713a4096802e8013002430b86670c2a083c011807d27da07ca004c6650cce056433286670286052c95693ed026e002487241598ba6134a0a5d3ed040a) (ReplayFast.packedGroup 6 0x92008c49d00ce01d4008808d0349026639580e0811b12740448063017e544c16b8d2319a6346c65181910c350226031809301f101d600680d7093a00440d28075000a337c0fb853501d6037c6244075893a00440d2819101ae004403a81a480ff0d5406340758e7e01b6538817518e603cc65b406b812e02aa033c067001a0462033c389093a1dec00f403980720a541358ffe80b73fec050900880ab09e474d404b812a1a62024c19119bd01060208fbb01923a9a020c041052a0b0c7dc40459f3e3a7c1478fa08083012475140399d760a4c75a403581ce09e41618eb4805f0104017401580d6026c3c2804508ea11a413d80150bc200d4071809909b500d602280e3238100c60318078805f011405740298c7e0022007c00f2292444c1708f16801f003c14482a91e19005600a858b00ea0d14018400f9e620a3c8964007801e00e4b7f8035001e00e49248007005e4bec0378028806b00d4003800f007201bc02a941f007a5bfc08a804b289501560938007801e00e4036806f00be1b9402d80550a260f1408a9249000e53d202ac03900aa158a02dc00f2dfe00e202ac6e5001e00e4037810502be0f1408a92d502b60152007c03900de003c0d28011820a02b2007c0390252158c02d81290dca0f1401c806f00be01b404e86db00ce003c08a850b0cf253d42fc86b1000e4702007c08d2656003c00894f50b16041c28684d70212075404491d080cf04e40bf405b80ce00e4037805b00fe047202dc6a1025a00e402d932b023d04c604c80ac825b00e404e8188824f1a8401c811f80da207208ec3c50229041e0b2856280cf00e4968806f00ce035c46893792d5a1ca402a406780be00e40368067001e53d4285406780720274036805f21aa179c31186b10f9900ee058818b00ce19041c393590a1500e601c803b00ff1874004403b807249b4083807f005e0f1408e81b300c250a401d411d8072133a083c039078a133c083407f80720f14267807f020d00e61e286e90dca1b6c08e8107007201fe08282208073041c0308087200600e41f38c5b168601fc3de90d8823b1ba437283c5036501fe8eb833f242d00ee0468087007601fc0d280e922b21d148a94107823a041a01ac037006a02ba08ec11f04ce047208fc11f05220834887411fa22e09fc89d411d820e0a8416d910a8237185407741198232078c2588cd2823312e42528ce4807700ec185826705824492083c107222a44341499122820f041c89c828922a5041e13c82c122810056083801480d301a400a4017802e005208bc3130029044e18c8014821b22c400a410b8d7e0052084c22b002904160f4801481f706f400a40f9a95a0052079c845002903c694d801481df07f400a40df83ae005206ec15300290086010801481b31b3400a40d391960052067c2bb0029031e2de8014803f007c00a40bf930e005205ec823002902e614f8014816f506c00a40b585960052058d37b002902be944801481574ac400a40a9a5660052053d2c7002902962d78014813b172400a409b8b8e005204cc5570029025e2aa8014812b16c400a40938eee005203ec4c9002901ee262801480f3176400a40758bae0052039c5d5002901be2e9801480db173c00a406b8b9a0052031c59d002901762cd801480af570c57c405580aa015c79182c11e5d015e17082c322b901568958f0b04d6447a029c0150b0e15fc1a585850b1200c42eb81eb00a656ec1654053802a15fc0bf8181007a028c0314031802a014ca75857f02fe060402f8031002a174c1a58ddd00be10ec6c281331b7a002c1654053802a174c18c857f030205fc01e858506964a92028d47f00290136223811280972d4c00a404984f23a92023c21b042a0c8c0e781d32545010e91885128077456c88e82db22ad00b618080fa8057074406b402798b647240894015801a05340068014804701dc0aa40178ab6155400b800d01ae1ca42d585b100462b7c0fb80eb004e22548c987d10ee214dc1b79614804f51640eb8aac804716c406b8729034a2654021810126f6062c058838707322aa454980951601005e00680d7034a2b5c1cc85b115162be4a3987df1542067c55a4015817e00041b5803b002e0c4408480f10132012c2cb818101fa03d404f8023073206bc0db80a305ee08942fa802701ae089c00a80552ae5009e1b194a50211008e000803b002e03c408f800100760c4402580f501fa0dac04c81810bea011c05281b4802f02ac000803b032206941cc82c70d4a005c2fa811e803b1c34060812b0115000600e80010156043400ec01d001a008c9dd81ba8047003402480270b7a008c193802a8047007401681a10b3e009c0bf884d283602941208049098a132423a80230ba601349bd806b0109013600e859f0092009c426941b014a05fc120802d0342131426484750046174c03380848047008c9bd80670179008e2d885d7030a008a016c01d0b3e009c0bf884d2836029414192850941009e00e80490b62003419f836b26ee062c01380a900ba157c18f802b832e42347e780cf1dbd009e00e86a5003a0cfc1a192b306d64e0c2d8818b01be486401384c509924ddc05d80530b624ddc134802a804f0dac00e9383067e16c40c580df24324acc1a180490732167c006801f00a2544c35f831f009a065c069401d801a009c016801d0b3a)) (q (ReplayFast.packedGroup 6 0xc00280470732005462592cd0099005604a819f01be03cc32780eb07b6323a009c0950031002e04a801b01e2544c00d800b0e36025c2968007000600e40448c95186e323c55f88190aca0c8c07682f10b2e43fc160802c80170254a89801b012e017c0038003000200e4031808906d6037c64a8c8f157e02dc07e80f50e1a00a401b804f126246248dd947d031e04d40058041016a084409181e4800f001ca898095007200540c881a5019e14b400b800701ae014c0098024802b025400a8017000e00e40d280cf2a2600ba00ac0072a260052015c051016e00f407f401581ae001c03f8110802704040254007812a0e240018039000e06945678ac706ea55942cb8895232630e42b2819f002a2a5a003c0950036018c039852d00f2000c0c88307005632ec1ba8031012e01dc1968c4301be03ac3978359174a0e640908007002632b2018c73d065500ae183819106b600ac04a81910036018c039852d000600e404b807706ea0d6c183838923d21cbc07580df06460d3c61e401d812a0072013c093006100960ec94a080070254001801d8126006c018400f806a009c0124003855a000c007819107520254001800f03220ab400d803900c601cc06c872b1fc2145435c801d004e00dc01240138002006c01c82d708ba3adc7f496890026083c0308082803b00d492c8082801f000c04a82ad0072069406782ef06e20e640078359009202ca008c0eb06aa0142001c03900062b7c0d28ad70022229c8ca93d30cdd0046a18801080070bd400081e70d921cac00e80330076035c29f8103007e33b44e6943306f216ac07288a91156532c625965f0a8626140df87af0f061c2c1b580df067209b42ba862f01ee02dc07582ff00b2027c0a88869018601c40488002807f00ec06b81030a7e1cac02984af01ed00ee395801d05ea006c03180ab01b214b401d881901be03f420b8c01007e2eb4a398010807f02541b580b70036007c0008399035e001cab995e880770124a2f4033855a006c7f0873d0d7220e4035801b01d201dc019803f200d00ce04a801b007214640c580b1068e0cfc01f900f1d6e206435e96c2803b152417a82ad0036529406b801d1fc25704019870d1fd6405c80780972ab601dc8008ebd0526224c80e40338036001200ec01b003a0012017c1310ac5009e017811a8033006c0784015a89a0042009c259010d002604b8008801f14b45458a8101322a4a005c147026a04fc020800b1d3a01540224009814a018c098803700be00a401d801f004e00cc00a81a5001e002437d947d002600643af86ab033e016c559403b801a1dea014c5170075009e02f8129006e0294031801f002a00a4013800e805304a401b80290109014e00881db01ad0136394823903ee04bca1540498b5a0042021c0eb01bd00fe1678010804305cc01040238e521bf2008c0110036007a008c0230022024c01f8043008e01244ca94a5189203cc64640498022008c01f80930092010a023c70f06be023a021c03915aa265457c403f8046024c00d8039007e069457d8ad500ba02940398af90a5a1c34ab2889b0f1a544c3a19493158900fe01180110126006c03180d7017e03a40c88cdf0e1a544c64680c102560342011c011012600e4580819119cd004601f8011004601b46a14023812a0044062838526ee00fc1ad80390046044453881a503422aca011c0d70023004400d80a500c602fc0399513196e1cac7f086b90a324b440c580b1067e02dc028865f007a03bc0124011807e0dd401c801123d2544c3a14011803602940088c1f2a261ff4657872b1fc214640554011807e0d6c1ba803915f20c1c1c787e52a2632bc0878c6b007e0dd401c801100ae2c02008c03f00360c1caba87e90f5e004469e854900c6037c05f80eb00450046aba87e523260c1c1ba80a506b6570ca898caf0e560eb4118876f0ad209bc35985250e621c2c0088bc92b1e346c067810b01be14b403b80eb0e5d0046513801b0d9208bc14d845500223f5201fc0930072339c56a803f01be337c075870d03ee022c06b9513191900fe049806300722b54673801b189200fc3878ce101ca0b9c04a81010ffa2ffa01fcce718921c3c18080bf01aa337c38d859701da403c06d82c105e100ce00d806f0226020403b8066802b018c00a802f00a220740be80cb0151009eb7f803a8037006c01c807d034a01dc04a807d003600e40318001001a00dc01980b9022e1bac013803f00ea009c04a83852a26062c7d782cd009a472410a403f801a000403180dd01be088c12283228067010c01c801b006e0034000806300fa01bc04680dd103a05f406f82230e8200fc0238033048a014a046c039003600dc006808d01fa158ca8983230aca3b7a046c0430072018c04a807d011a1ff40c580692cee0d242e2846100ca03fc0008039003600dc46986e72b6d0236031800b257d010e01c801b00c6025405e80b10cc2037401e808d0086158a029c3230aca3bfa021c05300c60f84021408d816a0e1405e80dd0072006c01b800d000201f405c86eb004e01d619195d9053204ec02640278436009c10c403781f600dc0ab96c30161014e1a2805280cf01bc779405b8e261c3c69e40178072069400b80ce809f013c947832100b60aa41498f2080b73c54135913c8073044c0498020806b00e402d4025806a) (q (ReplayFast.packedGroup 4 0x4c00781911fd600545ba800902b63f82007c00f19b9005609490171fd614fc09283228027006c012871307d22f4a003c001000a004c008801f0172001c00b400b800204a4001800b0012005400cc06906d603cc4a780b6802b002c00480d70002000c0348101002e004c072801a80271c6c0029021049645f2001c00300160024017400380f6001400f400180c6002c00080d3021a002401780050e7a004c00f80190872005400e8003004e3f8200ec9d9204900561b680b7014604a4b3b80bb00ca56dc0154011801202e2007c00f0022007400a40038006008a013c003029d009600181ac803b000c123401b80060a1a00cc095014d005e00186a0802b000c5d9401380061b0a008c00303c5003e34482648017000c3bd80b88013000c004400780f600ba002c77b0007004c003801d0006001464a8c8f0022035c04a801b00c602fc02f8073001600e40148037001d0016003801b000a004c003801d0016544c06b87291fc20044079804b18960b44180834e8023013400881f68027025400d806300e6001c00e800300722afc00b95130ac5002e04a801b004e002c06b80070006006c01c80050026069400a8c8f008e07dc0218c36802b0434079804b020203340238c4a80270254009800b0072005400b8562802b006c003800b01ae) (ReplayFast.packedGroup 1 0x42000c00081a4800700340014001801a04a40008007000a004400f80b9005e01ec00c400780160004094871b000e000c034801b0602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33167 : (runProg 6 (evenMask 217) (s33167,get4 s33167 0) p33167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h63 h64 h78 h79 h80 h88 h103 h106 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33167 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7458 u80 80),(R u1 Z3 1)⟩,⟨Z1019,Z4574,Z1019,Z1019⟩,⟨Z1828,(R Z5535 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2525 49),(R (R Z6452 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z183,Z3831,Z7612,Z183⟩,⟨Z1315,Z4954,Z1315,Z1315⟩,⟨Z1975,(R Z5641 u126 126),Z1975,Z1975⟩,⟨Z2736,Z6696,Z2736,Z2736⟩⟩,⟨⟨Z512,Z4273,Z7710,Z512⟩,⟨(R u60 Z1429 60),(R (R Z5034 u103 103) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2210,(R Z5759 u126 126),Z2210,Z2210⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4438 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5424 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7147,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R (R Z7482 u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),(R Z4614 u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1849,(R Z5560 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3879,(R (R Z7647 u24 24) u88 88),(R u8 Z263 8)⟩,⟨Z1354,(R Z4972 u106 106),Z1354,Z1354⟩,⟨Z2032,(R Z5670 u126 126),Z2032,Z2032⟩,⟨(R Z2784 u126 126),Z6766,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4318,(R Z7747 u64 64),(R u79 Z555 79)⟩,⟨(R Z1461 u124 124),Z5329,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2236,(R Z5792 u103 103),Z2236,Z2236⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6860,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5448,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2382,Z6201,Z2382,Z2382⟩,⟨Z3392,Z7257,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R Z7507 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1140,(R Z4655 u106 106),Z1140,Z1140⟩,⟨Z1865,Z5593,Z1865,Z1865⟩,⟨(R u113 Z2605 113),Z6572,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4075,(R (R Z7663 u24 24) u88 88),(R u8 Z357 8)⟩,⟨Z1385,Z4992,Z1385,Z1385⟩,⟨(R u8 Z2050 8),(R Z5696 u126 126),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2836 u103 103),(R (R Z6792 u64 64) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z578,Z4352,Z7776,Z578⟩,⟨(R u93 Z1485 93),(R Z5365 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,(R Z5824 u103 103),Z2253,Z2253⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z6934 u24 24) u80 80) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z934,Z4516,Z934,Z934⟩,⟨Z1736,(R Z5474 u106 106),Z1736,Z1736⟩,⟨(R Z2459 u64 64),(R Z6300 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3503,Z7395,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R (R Z7570 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R Z4704 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1945,(R Z5618 u106 106),Z1945,Z1945⟩,⟨Z2661,Z6632,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z4102,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z440 65)⟩,⟨Z1413,(R Z5013 u103 103),Z1413,Z1413⟩,⟨Z2150,(R Z5726 u103 103),Z2150,Z2150⟩,⟨Z2872,(R (R Z6819 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z601,Z4404,Z7809,Z601⟩,⟨(R u29 Z1509 29),(R Z5388 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5942,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z985,Z4540,Z985,Z985⟩,⟨Z1811,Z5510,Z1811,Z1811⟩,⟨(R u113 Z2508 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,(R (R (R Z7432 u24 24) u80 80) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R Z7462 u80 80),(R u65 Z21 65)⟩,⟨Z1029,(R Z4583 u126 126),Z1029,Z1029⟩,⟨Z1832,(R Z5540 u126 126),Z1832,Z1832⟩,⟨(R u49 Z2529 49),(R (R Z6465 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3858,(R (R Z7633 u24 24) u88 88),(R Z190 u72 72)⟩,⟨Z1327,(R Z4958 u103 103),Z1327,Z1327⟩,⟨Z1983,Z5653,Z1983,Z1983⟩,⟨Z2750,(R Z6705 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z539 79),Z4280,(R Z7731 u64 64),(R u79 Z539 79)⟩,⟨(R u60 Z1433 60),Z5042,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2214,(R Z5764 u103 103),Z2214,Z2214⟩,⟨Z2953,Z6845,Z2953,Z2953⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4443 u106 106),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R u109 Z2325 109),Z6072,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,Z7156,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R (R Z7488 u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R (R Z4623 u103 103) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z5567 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z6532 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3883,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u78 Z291 78)⟩,⟨Z1358,(R Z4977 u126 126),Z1358,Z1358⟩,⟨Z2036,Z5675,Z2036,Z2036⟩,⟨(R u63 Z2792 63),Z6776,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z565,Z4326,Z7756,Z565⟩,⟨(R Z1465 u124 124),Z5341,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2240,(R Z5798 u106 106),Z2240,Z2240⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6866,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z906,Z4480,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),Z6224,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3417,(R (R (R Z7295 u24 24) u80 80) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R (R Z7511 u24 24) u64 64) u88 88),Z88⟩,⟨(R Z1145 u88 88),(R (R Z4666 u106 106) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1869,(R Z5600 u103 103),Z1869,Z1869⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4080,(R (R Z7667 u24 24) u88 88),(R u8 Z364 8)⟩,⟨Z1391,Z4996,Z1391,Z1391⟩,⟨Z2070,(R Z5709 u103 103),Z2070,Z2070⟩,⟨Z2840,Z6797,Z2840,Z2840⟩⟩,⟨⟨Z583,(R Z4362 u126 126),(R Z7786 u64 64),Z583⟩,⟨(R u93 Z1490 93),Z5373,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2258 60),(R (R Z5833 u103 103) u126 126),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3056 60),(R Z6941 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z959,(R Z4523 u103 103),Z959,Z959⟩,⟨Z1761,(R (R Z5481 u103 103) u106 106),Z1761,Z1761⟩,⟨Z2467,(R Z6309 u80 80),Z2467,Z2467⟩,⟨Z3531,(R (R Z7410 u64 64) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1254,Z4939,Z1254,Z1254⟩,⟨Z1951,(R Z5623 u126 126),Z1951,Z1951⟩,⟨Z2673,Z6645,Z2673,Z2673⟩⟩,⟨⟨(R Z455 u77 77),Z4108,(R (R (R Z7686 u24 24) u64 64) u88 88),(R Z455 u77 77)⟩,⟨(R u60 Z1417 60),Z5017,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2156,(R Z5732 u106 106),Z2156,Z2156⟩,⟨Z2880,(R (R Z6823 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z611,(R Z4416 u126 126),Z7815,Z611⟩,⟨(R u93 Z1531 93),(R Z5397 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2297 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7095 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z991,Z4555,Z991,Z991⟩,⟨Z1815,Z5515,Z1815,Z1815⟩,⟨(R u113 Z2512 113),(R Z6400 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R Z7436 u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7466 u80 80),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R Z4595 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1836,(R Z5549 u126 126),Z1836,Z1836⟩,⟨(R u113 Z2549 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z218,Z3866,(R (R Z7637 u24 24) u88 88),Z218⟩,⟨Z1336,Z4962,Z1336,Z1336⟩,⟨Z1996,Z5657,Z1996,Z1996⟩,⟨Z2757,Z6720,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z544 79),Z4292,Z7738,(R u79 Z544 79)⟩,⟨Z1444,(R Z5049 u126 126),Z1444,Z1444⟩,⟨Z2220,(R (R Z5772 u106 106) u126 126),Z2220,Z2220⟩,⟨(R u60 Z2961 60),Z6849,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u8 Z794 8),Z4450,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5436 u106 106),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6100 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z7172 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7495,(R u1 Z44 1)⟩,⟨Z1102,(R Z4631 u103 103),Z1102,Z1102⟩,⟨Z1857,(R Z5575 u126 126),Z1857,Z1857⟩,⟨(R u49 Z2587 49),Z6541,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z4058,(R (R Z7655 u24 24) u88 88),Z300⟩,⟨Z1368,Z4982,Z1368,Z1368⟩,⟨(R u8 Z2040 8),(R Z5681 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u63 Z2802 63),(R Z6782 u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z569,Z4334,(R Z7765 u64 64),Z569⟩,⟨(R u29 Z1471 29),Z5347,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,(R Z5805 u126 126),Z2244,Z2244⟩,⟨(R u63 Z3012 63),(R Z6873 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z921,Z4492,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6248 u24 24) u88 88),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3437,(R (R Z7334 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7538 u64 64),(R u1 Z100 1)⟩,⟨Z1161,Z4676,Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5604,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R Z6600 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z4088,(R (R Z7671 u24 24) u88 88),(R (R u8 Z374 8) u24 24)⟩,⟨Z1396,Z5002,Z1396,Z1396⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5715 u126 126),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2852,(R (R Z6806 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z589,Z4378,(R Z7795 u64 64),Z589⟩,⟨(R u93 Z1497 93),Z5377,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2262 60),(R Z5843 u106 106),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3066 60),(R (R Z6974 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z969,(R Z4527 u106 106),Z969,Z969⟩,⟨Z1770,(R Z5489 u106 106),Z1770,Z1770⟩,⟨Z2475,(R Z6324 u80 80),Z2475,Z2475⟩,⟨Z3563,(R (R (R Z7424 u24 24) u80 80) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3813,(R Z7587 u64 64),(R u8 Z152 8)⟩,⟨(R u93 Z1281 93),Z4943,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1961,(R Z5628 u103 103),Z1961,Z1961⟩,⟨(R Z2679 u124 124),Z6660,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 Z486 78),Z4254,Z7694,(R u78 Z486 78)⟩,⟨Z1421,Z5023,Z1421,Z1421⟩,⟨Z2160,Z5739,Z2160,Z2160⟩,⟨(R Z2892 u88 88),(R (R Z6827 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z616 u80 80),Z4427,Z7830,(R Z616 u80 80)⟩,⟨(R u29 Z1554 29),Z5403,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),Z5993,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7111 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z998,(R Z4560 u103 103),Z998,Z998⟩,⟨Z1820,Z5523,Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z6416,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z7445 u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R Z7472 u80 80),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),Z4603,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1845,Z5554,Z1845,Z1845⟩,⟨(R u113 Z2553 113),Z6496,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R (R Z7643 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1347,Z4968,Z1347,Z1347⟩,⟨Z2002,(R Z5665 u106 106),Z2002,Z2002⟩,⟨Z2776,(R (R Z6752 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z548,Z4300,Z7743,Z548⟩,⟨Z1451,Z5316,Z1451,Z1451⟩,⟨Z2225,(R Z5784 u126 126),Z2225,Z2225⟩,⟨(R (R Z2994 u124 124) u126 126),Z6856,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4462 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,(R Z5441 u126 126),Z1645,Z1645⟩,⟨(R u45 Z2337 45),Z6180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,(R (R Z7230 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R (R Z7503 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),(R (R Z4643 u103 103) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1861,Z5588,Z1861,Z1861⟩,⟨(R u49 Z2591 49),Z6556,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4068,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u79 Z343 79)⟩,⟨Z1381,Z4986,Z1381,Z1381⟩,⟨(R u8 Z2046 8),(R Z5687 u106 106),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2817,(R Z6786 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z573,(R Z4344 u106 106),Z7769,Z573⟩,⟨(R u29 Z1477 29),Z5354,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2248 60),(R (R Z5817 u103 103) u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6882 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z927,(R Z4506 u126 126),Z927,Z927⟩,⟨Z1723,(R Z5466 u106 106),Z1723,Z1723⟩,⟨Z2453,Z6284,Z2453,Z2453⟩,⟨Z3495,Z7353,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7565 u64 64),(R u1 Z104 1)⟩,⟨Z1186,Z4694,Z1186,Z1186⟩,⟨Z1936,Z5612,Z1936,Z1936⟩,⟨(R u60 Z2646 60),Z6620,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),(R Z4095 u106 106),(R (R Z7676 u24 24) u88 88),(R (R u8 Z379 8) u24 24)⟩,⟨Z1409,Z5006,Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6811,Z2867,Z2867⟩⟩,⟨⟨Z594,Z4384,Z7801,Z594⟩,⟨(R u29 Z1502 29),(R Z5383 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2277,(R Z5855 u126 126),Z2277,Z2277⟩,⟨(R (R u60 Z3075 60) u64 64),Z6984,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z980,Z4534,Z980,Z980⟩,⟨Z1789,(R Z5497 u126 126),Z1789,Z1789⟩,⟨(R Z2485 u80 80),(R Z6344 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3574,(R (R (R Z7428 u24 24) u80 80) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z165,Z3826,Z7605,Z165⟩,⟨(R u93 Z1293 93),Z4947,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,(R Z5634 u106 106),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z6676,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z497 78),Z4264,Z7705,(R u78 Z497 78)⟩,⟨Z1425,(R (R Z5029 u103 103) u106 106),Z1425,Z1425⟩,⟨Z2198,(R Z5748 u126 126),Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z6831,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z717 78),Z4432,(R Z7841 u64 64),(R u78 Z717 78)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5418,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2313 109),Z6004,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7127 u64 64),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z1005,Z4567,Z1005,Z1005⟩,⟨Z1824,(R Z5530 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6436,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R (R Z7452 u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7459 u80 80),(R u1 Z18 1)⟩,⟨Z1023,Z4575,Z1023,Z1023⟩,⟨Z1829,Z5536,Z1829,Z1829⟩,⟨(R u49 Z2526 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,Z3832,Z7616,Z187⟩,⟨Z1321,Z4955,Z1321,Z1321⟩,⟨Z1976,Z5643,Z1976,Z1976⟩,⟨Z2738,(R Z6700 u64 64),Z2738,Z2738⟩⟩,⟨⟨Z522,Z4276,(R Z7711 u64 64),Z522⟩,⟨Z1430,(R Z5036 u106 106),Z1430,Z1430⟩,⟨Z2211,(R (R Z5761 u103 103) u106 106),Z2211,Z2211⟩,⟨(R u60 Z2947 60),Z6840,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4439 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1590 93),Z5425,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),Z6024,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7148,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7484 u80 80),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z4615 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R Z5561 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3880,(R (R Z7648 u24 24) u88 88),(R u78 Z281 78)⟩,⟨Z1355,Z4973,Z1355,Z1355⟩,⟨Z2033,(R Z5672 u103 103),Z2033,Z2033⟩,⟨(R Z2785 u126 126),Z6769,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4319,Z7748,(R u79 Z556 79)⟩,⟨(R Z1462 u124 124),Z5330,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2237,(R (R Z5794 u103 103) u126 126),Z2237,Z2237⟩,⟨Z2999,Z6861,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5449,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2383 45),Z6208,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3395,Z7276,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R (R Z7508 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),(R Z4656 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1866,(R Z5596 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z6573,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4076,(R (R Z7664 u24 24) u88 88),(R u8 Z358 8)⟩,⟨Z1386,Z4993,Z1386,Z1386⟩,⟨Z2051,Z5698,Z2051,Z2051⟩,⟨(R (R Z2837 u103 103) u127 127),Z6793,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z579,Z4354,Z7779,Z579⟩,⟨(R u93 Z1486 93),(R Z5366 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2254 60),(R (R Z5826 u103 103) u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3051 u127 127),(R Z6935 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z936,Z4519,Z936,Z936⟩,⟨Z1737,Z5475,Z1737,Z1737⟩,⟨(R Z2460 u64 64),(R (R (R Z6301 u24 24) u80 80) u88 88),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3505,(R Z7398 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R (R Z7571 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),(R Z4714 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1946,Z5619,Z1946,Z1946⟩,⟨Z2664,Z6636,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z4103,(R (R Z7683 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1414,(R Z5014 u106 106),Z1414,Z1414⟩,⟨Z2151,(R Z5727 u103 103),Z2151,Z2151⟩,⟨Z2874,(R (R Z6820 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z605,Z4407,(R Z7811 u64 64),Z605⟩,⟨(R u93 Z1527 93),(R Z5391 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5972 u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7073 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z986,(R Z4546 u126 126),Z986,Z986⟩,⟨(R Z1812 u103 103),Z5512,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2509 113),Z6360,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7463 u80 80),(R u65 Z22 65)⟩,⟨Z1030,(R Z4584 u126 126),Z1030,Z1030⟩,⟨Z1833,(R Z5543 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z6468 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3859,(R (R Z7634 u24 24) u88 88),Z191⟩,⟨Z1329,(R Z4959 u106 106),Z1329,Z1329⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨Z2752,(R Z6708 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z541,(R Z4284 u103 103),Z7733,Z541⟩,⟨Z1440,Z5043,Z1440,Z1440⟩,⟨Z2217,(R (R Z5766 u103 103) u126 126),Z2217,Z2217⟩,⟨(R u60 Z2957 60),Z6846,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4444 u106 106),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1627 u24 24),Z5433,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6084,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3331,(R Z7157 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7489 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z4624 u103 103) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R (R Z5570 u106 106) u126 126),Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z6533,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3884,(R (R Z7652 u24 24) u88 88),Z292⟩,⟨Z1359,Z4979,Z1359,Z1359⟩,⟨(R u8 Z2037 8),Z5676,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u63 Z2795 63),(R Z6779 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z566,Z4327,Z7757,Z566⟩,⟨(R u29 Z1468 29),Z5342,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,(R (R Z5800 u106 106) u126 126),Z2241,Z2241⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6867,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z907,(R Z4484 u103 103),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6232 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3422,(R Z7305 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,Z7516,(R u1 Z90 1)⟩,⟨Z1146,(R (R Z4667 u106 106) u126 126),Z1146,Z1146⟩,⟨Z1870,(R Z5601 u106 106),Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6588,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4083,(R (R Z7668 u24 24) u88 88),(R u8 Z366 8)⟩,⟨Z1393,Z4997,Z1393,Z1393⟩,⟨Z2073,(R Z5710 u106 106),Z2073,Z2073⟩,⟨Z2841,Z6799,Z2841,Z2841⟩⟩,⟨⟨Z584,(R Z4363 u126 126),(R Z7790 u64 64),Z584⟩,⟨(R u93 Z1492 93),(R Z5374 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2259 60),(R Z5838 u106 106),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3060 60),(R (R Z6947 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z960,(R Z4524 u103 103),Z960,Z960⟩,⟨(R Z1762 u106 106),(R Z5482 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2469,(R Z6313 u80 80),Z2469,Z2469⟩,⟨Z3536,(R (R (R Z7411 u24 24) u80 80) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7579,(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z4940,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,(R (R Z5625 u103 103) u106 106),Z1954,Z1954⟩,⟨(R Z2675 u124 124),Z6648,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z459,(R Z4114 u126 126),(R (R (R Z7687 u24 24) u64 64) u88 88),Z459⟩,⟨Z1418,(R Z5019 u126 126),Z1418,Z1418⟩,⟨Z2157,(R Z5733 u106 106),Z2157,Z2157⟩,⟨Z2883,(R (R Z6824 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z612 u80 80),Z4422,(R Z7817 u64 64),(R Z612 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5398 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3183 u61 61),(R Z7106 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z992,Z4556,Z992,Z992⟩,⟨(R Z1817 u103 103),Z5516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,(R Z7441 u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R (R Z7467 u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),(R Z4596 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,(R Z5551 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7640 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1337,(R Z4964 u126 126),Z1337,Z1337⟩,⟨Z1998,Z5658,Z1998,Z1998⟩,⟨Z2759,(R (R Z6736 u24 24) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u79 Z545 79),Z4294,(R Z7740 u64 64),(R u79 Z545 79)⟩,⟨Z1445,(R Z5052 u126 126),Z1445,Z1445⟩,⟨Z2222,Z5774,Z2222,Z2222⟩,⟨(R u60 Z2962 60),Z6850,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u8 Z795 8),Z4451,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5437,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u45 Z2332 45),(R (R Z6124 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R (R (R Z7190 u24 24) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R Z7500 u64 64),(R u1 Z45 1)⟩,⟨Z1114,(R Z4632 u103 103),Z1114,Z1114⟩,⟨Z1858,Z5577,Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6544,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z303 8),Z4060,(R (R Z7656 u24 24) u88 88),(R u8 Z303 8)⟩,⟨Z1369,(R Z4983 u103 103),Z1369,Z1369⟩,⟨(R u8 Z2043 8),(R Z5682 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 Z2805 63),(R Z6783 u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z570,Z4336,Z7766,Z570⟩,⟨(R u29 Z1473 29),(R Z5350 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2245 60),Z5807,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 Z3017 63),(R Z6877 u64 64),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z923,Z4495,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6252,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3488,(R (R Z7335 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,Z7546,(R u1 Z101 1)⟩,⟨Z1167,Z4680,Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R Z5606 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2633 60),Z6604,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4091 u103 103),(R (R (R Z7672 u24 24) u64 64) u88 88),(R (R u8 Z376 8) u24 24)⟩,⟨Z1406,Z5003,Z1406,Z1406⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5717 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6807,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z590,Z4379,Z7797,Z590⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5378,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2264,(R (R Z5845 u106 106) u126 126),Z2264,Z2264⟩,⟨(R u60 Z3067 60),(R (R Z6977 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z970,(R Z4528 u106 106),Z970,Z970⟩,⟨Z1786,(R (R Z5492 u106 106) u126 126),Z1786,Z1786⟩,⟨Z2478,(R Z6328 u80 80),Z2478,Z2478⟩,⟨Z3564,(R (R (R Z7425 u24 24) u80 80) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3821,Z7589,(R u8 Z154 8)⟩,⟨(R u93 Z1286 93),(R Z4944 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,(R (R Z5630 u103 103) u126 126),Z1962,Z1962⟩,⟨(R Z2680 u124 124),Z6664,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z488,Z4256,(R Z7696 u64 64),Z488⟩,⟨(R u60 Z1422 60),Z5024,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2162,(R Z5741 u126 126),Z2162,Z2162⟩,⟨Z2893,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z617 u80 80),Z4428,(R Z7831 u64 64),(R Z617 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5406 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2305 45),Z5996,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7115 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z999,(R Z4563 u106 106),Z999,Z999⟩,⟨Z1821,(R Z5524 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z6424,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R Z7446 u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3683,(R (R Z7473 u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),Z4606,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1846,Z5555,Z1846,Z1846⟩,⟨(R u113 Z2554 113),Z6500,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R (R Z7644 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1348,Z4969,Z1348,Z1348⟩,⟨Z2003,Z5666,Z2003,Z2003⟩,⟨(R Z2781 u126 126),Z6754,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4306 u126 126),Z7744,(R u79 Z550 79)⟩,⟨Z1453,Z5317,Z1453,Z1453⟩,⟨Z2229,(R (R Z5789 u103 103) u106 106),Z2229,Z2229⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6857,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4463 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5443,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,(R (R Z7235 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R (R Z7504 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R (R Z4644 u103 103) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1862,Z5589,Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4070,(R (R Z7660 u24 24) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1382,Z4987,Z1382,Z1382⟩,⟨Z2047,(R (R Z5691 u106 106) u126 126),Z2047,Z2047⟩,⟨Z2820,(R Z6787 u80 80),Z2820,Z2820⟩⟩,⟨⟨Z574,Z4346,Z7770,Z574⟩,⟨(R u29 Z1478 29),Z5358,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2249,(R (R Z5818 u103 103) u106 106),Z2249,Z2249⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6889 u24 24) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z930,(R Z4507 u126 126),Z930,Z930⟩,⟨Z1733,Z5469,Z1733,Z1733⟩,⟨(R Z2456 u64 64),Z6288,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3496,Z7354,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R (R Z7567 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1190,Z4696,Z1190,Z1190⟩,⟨Z1937,Z5613,Z1937,Z1937⟩,⟨(R u60 Z2648 60),Z6624,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4096 u106 106),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u1 Z408 1)⟩,⟨Z1410,Z5007,Z1410,Z1410⟩,⟨(R Z2133 u106 106),Z5721,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2868,Z6812,Z2868,Z2868⟩⟩,⟨⟨Z595,Z4388,Z7805,Z595⟩,⟨(R u29 Z1504 29),Z5384,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2286,(R Z5858 u126 126),Z2286,Z2286⟩,⟨(R (R u60 Z3077 60) u64 64),Z7011,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z981,Z4535,Z981,Z981⟩,⟨Z1791,Z5499,Z1791,Z1791⟩,⟨(R u49 Z2505 49),(R (R Z6345 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,(R (R (R Z7429 u24 24) u80 80) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z175,Z3827,Z7607,Z175⟩,⟨Z1304,(R Z4950 u126 126),Z1304,Z1304⟩,⟨Z1971,(R (R Z5636 u106 106) u126 126),Z1971,Z1971⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4266,Z7707,Z499⟩,⟨(R u60 Z1426 60),(R Z5030 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2199,(R Z5753 u103 103),Z2199,Z2199⟩,⟨(R u113 Z2927 113),Z6833,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4434,(R Z7845 u64 64),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5419,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7129,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z1009,Z4568,Z1009,Z1009⟩,⟨Z1825,Z5532,Z1825,Z1825⟩,⟨Z2522,Z6440,Z2522,Z2522⟩,⟨Z3641,(R Z7453 u80 80),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R (R Z7460 u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z1024,Z4576,Z1024,Z1024⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R u49 Z2527 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3835,Z7630,(R Z188 u72 72)⟩,⟨Z1322,Z4956,Z1322,Z1322⟩,⟨Z1978,(R Z5645 u126 126),Z1978,Z1978⟩,⟨Z2748,Z6701,Z2748,Z2748⟩⟩,⟨⟨(R Z534 u15 15),Z4277,Z7716,(R Z534 u15 15)⟩,⟨(R u60 Z1431 60),(R Z5037 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2212,(R Z5762 u103 103),Z2212,Z2212⟩,⟨(R u60 Z2950 60),Z6841,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4440 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5426,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2320 109),(R Z6028 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z7149,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R (R Z7485 u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R Z4616 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R (R Z5564 u103 103) u126 126),Z1851,Z1851⟩,⟨Z2574,Z6524,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z282 78),Z3881,(R (R Z7649 u24 24) u88 88),(R u78 Z282 78)⟩,⟨Z1356,Z4974,Z1356,Z1356⟩,⟨(R u8 Z2034 8),(R Z5673 u106 106),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2786 u126 126),Z6770,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4320,Z7751,(R u79 Z557 79)⟩,⟨(R Z1463 u124 124),Z5335,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2238,(R Z5796 u106 106),Z2238,Z2238⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6862 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z883,Z4475,Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5452 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2384 45),Z6212,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3397,Z7290,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R (R Z7509 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),(R Z4659 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,Z5598,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6576,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4078,(R (R Z7665 u24 24) u88 88),(R u8 Z360 8)⟩,⟨Z1388,(R Z4994 u103 103),Z1388,Z1388⟩,⟨Z2067,(R Z5700 u126 126),Z2067,Z2067⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6794 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z580,Z4355,Z7780,Z580⟩,⟨(R u93 Z1488 93),Z5368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2255,(R Z5828 u103 103),Z2255,Z2255⟩,⟨(R u60 Z3054 60),(R Z6936 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z941,Z4520,Z941,Z941⟩,⟨(R Z1759 u106 106),Z5476,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2461 u64 64),(R (R (R Z6304 u24 24) u80 80) u88 88),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3506,(R (R (R Z7399 u24 24) u80 80) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R (R Z7572 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R Z4715 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1948,Z5620,Z1948,Z1948⟩,⟨Z2667,Z6640,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1415,Z5015,Z1415,Z1415⟩,⟨Z2152,(R Z5728 u103 103),Z2152,Z2152⟩,⟨Z2877,(R (R Z6821 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z606,Z4408,Z7813,Z606⟩,⟨(R u93 Z1528 93),(R Z5392 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2293 u124 124),Z5980,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7080 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z988,(R Z4547 u126 126),Z988,Z988⟩,⟨(R Z1813 u103 103),(R Z5513 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2510 113),Z6384,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R Z7434 u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7464 u80 80),(R u65 Z23 65)⟩,⟨Z1031,(R Z4591 u103 103),Z1031,Z1031⟩,⟨Z1834,Z5546,Z1834,Z1834⟩,⟨(R u49 Z2531 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3860,(R (R Z7635 u24 24) u88 88),(R Z192 u72 72)⟩,⟨Z1330,Z4960,Z1330,Z1330⟩,⟨Z1987,(R Z5655 u103 103),Z1987,Z1987⟩,⟨Z2754,(R Z6712 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z542,(R Z4286 u106 106),Z7734,Z542⟩,⟨Z1441,(R Z5045 u126 126),Z1441,Z1441⟩,⟨Z2218,(R Z5769 u106 106),Z2218,Z2218⟩,⟨(R u60 Z2958 60),(R Z6847 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4447,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5434,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨Z3333,(R Z7169 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7490,(R u1 Z42 1)⟩,⟨Z1091,(R Z4627 u103 103),Z1091,Z1091⟩,⟨Z1855,Z5572,Z1855,Z1855⟩,⟨(R u49 Z2578 49),Z6536,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3885,(R (R Z7653 u24 24) u88 88),(R u78 Z293 78)⟩,⟨Z1360,Z4980,Z1360,Z1360⟩,⟨Z2038,(R Z5678 u126 126),Z2038,Z2038⟩,⟨(R u63 Z2796 63),(R Z6780 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z567,Z4328,(R Z7758 u64 64),Z567⟩,⟨(R u29 Z1469 29),Z5343,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,Z5802,Z2242,Z2242⟩,⟨(R u60 Z3009 60),Z6871,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z908,(R Z4487 u106 106),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6233 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3427,(R (R Z7308 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7521 u64 64),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z4668 u106 106) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),Z5602,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),Z6592,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z368 8),Z4084,(R (R Z7669 u24 24) u88 88),(R u8 Z368 8)⟩,⟨Z1394,Z4998,Z1394,Z1394⟩,⟨(R (R Z2078 u72 72) u103 103),Z5712,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2843,Z6800,Z2843,Z2843⟩⟩,⟨⟨Z585,(R Z4364 u126 126),(R Z7793 u64 64),Z585⟩,⟨(R u93 Z1493 93),(R Z5375 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2260,(R Z5839 u106 106),Z2260,Z2260⟩,⟨(R u60 Z3061 60),(R (R Z6972 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z962,(R Z4525 u106 106),Z962,Z962⟩,⟨(R Z1763 u106 106),(R Z5483 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2472,(R Z6317 u80 80),Z2472,Z2472⟩,⟨Z3540,(R (R Z7422 u64 64) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7580,(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),Z4941,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1957,(R Z5626 u103 103),Z1957,Z1957⟩,⟨(R Z2676 u124 124),(R Z6652 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z475,(R Z4115 u126 126),Z7688,Z475⟩,⟨Z1419,(R Z5021 u103 103),Z1419,Z1419⟩,⟨Z2158,(R (R Z5736 u106 106) u126 126),Z2158,Z2158⟩,⟨(R Z2889 u88 88),(R (R Z6825 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z613 u80 80),Z4424,Z7820,(R Z613 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5399 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2299 45),Z5989,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7108 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z993,(R Z4558 u103 103),Z993,Z993⟩,⟨Z1818,(R Z5519 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2514 113),Z6408,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R (R Z7443 u64 64) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7468 u80 80),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z4597,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,(R Z5552 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R (R Z7641 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1344,Z4966,Z1344,Z1344⟩,⟨Z1999,(R Z5661 u126 126),Z1999,Z1999⟩,⟨Z2764,Z6746,Z2764,Z2764⟩⟩,⟨⟨Z546,Z4296,Z7741,Z546⟩,⟨Z1447,Z5314,Z1447,Z1447⟩,⟨Z2223,(R Z5777 u126 126),Z2223,Z2223⟩,⟨Z2965,Z6853,Z2965,Z2965⟩⟩,⟨⟨Z796,Z4452,Z796,Z796⟩,⟨(R (R Z1632 u24 24) u64 64),Z5438,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u45 Z2334 45),Z6148,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,(R (R Z7203 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R (R Z7501 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1117 u24 24),(R Z4635 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,(R Z5579 u126 126),Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z6548,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z310 8),Z4062,(R (R Z7657 u24 24) u88 88),(R u8 Z310 8)⟩,⟨Z1370,(R Z4984 u106 106),Z1370,Z1370⟩,⟨Z2044,(R Z5683 u103 103),Z2044,Z2044⟩,⟨(R u63 Z2807 63),(R Z6784 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z571,(R Z4340 u103 103),(R Z7767 u64 64),Z571⟩,⟨(R u29 Z1474 29),Z5352,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2246,(R Z5809 u126 126),Z2246,Z2246⟩,⟨(R u63 Z3018 63),(R Z6880 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z924,Z4496,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5462 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨Z3489,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,Z7550,(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R Z4687 u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R Z5609 u103 103),Z1924,Z1924⟩,⟨(R u60 Z2639 60),Z6608,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),(R Z4092 u103 103),(R (R Z7673 u24 24) u88 88),(R (R u8 Z377 8) u24 24)⟩,⟨Z1407,(R Z5004 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2084 45),(R Z5718 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6809,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z591,Z4382,Z7799,Z591⟩,⟨Z1500,(R Z5380 u126 126),Z1500,Z1500⟩,⟨Z2273,(R (R Z5848 u106 106) u126 126),Z2273,Z2273⟩,⟨(R u60 Z3068 60),(R (R Z6979 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z972,Z4531,Z972,Z972⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨(R Z2483 u80 80),(R Z6336 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3566,(R (R (R Z7426 u24 24) u80 80) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3823,(R Z7596 u64 64),(R u8 Z158 8)⟩,⟨(R u93 Z1287 93),(R Z4945 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,(R Z5632 u106 106),Z1963,Z1963⟩,⟨(R u49 Z2682 49),Z6668,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z491 78),Z4258,Z7697,(R u78 Z491 78)⟩,⟨(R u60 Z1423 60),Z5025,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6829,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4430,(R Z7832 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5408,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2306 45),Z6000,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z1003,(R Z4564 u106 106),Z1003,Z1003⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R Z7447 u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7476 u80 80),(R u65 Z31 65)⟩,⟨Z1042,Z4607,Z1042,Z1042⟩,⟨Z1847,(R Z5557 u126 126),Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6504,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3877,(R (R Z7645 u24 24) u88 88),(R Z244 u77 77)⟩,⟨Z1349,Z4970,Z1349,Z1349⟩,⟨Z2030,Z5667,Z2030,Z2030⟩,⟨(R Z2782 u126 126),Z6755,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4308 u126 126),Z7745,(R u79 Z551 79)⟩,⟨Z1456,Z5322,Z1456,Z1456⟩,⟨Z2232,(R Z5790 u103 103),Z2232,Z2232⟩,⟨(R (R Z2996 u106 106) u124 124),Z6858,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4464 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),Z5444,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6188 u24 24) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3359,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R (R Z7505 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1127,(R Z4651 u106 106),Z1127,Z1127⟩,⟨Z1863,(R Z5591 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4071,(R (R Z7661 u24 24) u88 88),(R u8 Z354 8)⟩,⟨Z1383,(R Z4989 u126 126),Z1383,Z1383⟩,⟨(R u8 Z2048 8),Z5693,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6790 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z576,Z4348,Z7773,Z576⟩,⟨(R (R u29 Z1483 29) u61 61),Z5363,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2250 60),(R (R (R Z5821 u103 103) u106 106) u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6932 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z932,(R Z4508 u126 126),Z932,Z932⟩,⟨Z1734,(R Z5471 u126 126),Z1734,Z1734⟩,⟨Z2457,(R Z6292 u64 64),Z2457,Z2457⟩,⟨Z3498,Z7362,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R (R Z7568 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1193,(R Z4702 u126 126),Z1193,Z1193⟩,⟨Z1940,(R Z5615 u126 126),Z1940,Z1940⟩,⟨Z2651,(R Z6625 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z421 1),Z4099,(R (R Z7679 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1411,Z5008,Z1411,Z1411⟩,⟨Z2140,(R Z5723 u126 126),Z2140,Z2140⟩,⟨Z2869,(R Z6817 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z599,(R Z4395 u106 106),Z7806,Z599⟩,⟨(R u29 Z1505 29),Z5385,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5864 u126 126),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7060,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z983,Z4536,Z983,Z983⟩,⟨Z1799,(R Z5501 u126 126),Z1799,Z1799⟩,⟨(R u113 Z2506 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R (R (R Z7430 u24 24) u80 80) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z177,Z3829,Z7609,Z177⟩,⟨Z1307,Z4952,Z1307,Z1307⟩,⟨Z1972,Z5638,Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z6688 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4268,Z7708,(R u78 Z502 78)⟩,⟨Z1427,(R Z5031 u103 103),Z1427,Z1427⟩,⟨Z2203,(R Z5754 u106 106),Z2203,Z2203⟩,⟨(R u113 Z2933 113),Z6836,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4435,(R Z7847 u64 64),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1580 93),Z5420,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z6012,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7136 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z1017,Z4571,Z1017,Z1017⟩,⟨Z1826,Z5533,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6444,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,(R Z7454 u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7461 u80 80),(R u65 Z20 65)⟩,⟨Z1025,(R Z4582 u126 126),Z1025,Z1025⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨(R u49 Z2528 49),(R (R Z6464 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3854,(R Z7631 u64 64),(R Z189 u72 72)⟩,⟨Z1323,Z4957,Z1323,Z1323⟩,⟨Z1982,(R Z5648 u126 126),Z1982,Z1982⟩,⟨Z2749,Z6704,Z2749,Z2749⟩⟩,⟨⟨Z536,Z4278,Z7730,Z536⟩,⟨(R u60 Z1432 60),(R (R Z5040 u106 106) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2213,(R Z5763 u103 103),Z2213,Z2213⟩,⟨Z2952,Z6842,Z2952,Z2952⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4442 u106 106),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5431,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2323 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R (R Z7487 u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R Z4621 u103 103) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5566 u106 106),Z1852,Z1852⟩,⟨Z2575,Z6528,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z290 78),Z3882,(R (R Z7650 u24 24) u88 88),(R u78 Z290 78)⟩,⟨Z1357,Z4975,Z1357,Z1357⟩,⟨Z2035,Z5674,Z2035,Z2035⟩,⟨Z2787,Z6771,Z2787,Z2787⟩⟩,⟨⟨Z562,Z4324,Z7752,Z562⟩,⟨(R Z1464 u124 124),(R Z5338 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2239,(R Z5797 u106 106),Z2239,Z2239⟩,⟨(R u60 Z3003 60),Z6863,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z894,Z4476,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6220,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3399,(R Z7291 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R (R Z7510 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),(R Z4660 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,Z5599,Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z6580,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z362 8),Z4079,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u8 Z362 8)⟩,⟨Z1390,(R Z4995 u106 106),Z1390,Z1390⟩,⟨Z2068,Z5708,Z2068,Z2068⟩,⟨(R (R Z2839 u103 103) u127 127),Z6795,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z582,Z4356,Z7784,Z582⟩,⟨(R u93 Z1489 93),(R Z5371 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2256 60),(R (R Z5830 u103 103) u126 126),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3055 60),(R Z6938 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z958,(R Z4522 u103 103),Z958,Z958⟩,⟨(R Z1760 u106 106),(R Z5479 u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2466,(R Z6308 u80 80),Z2466,Z2466⟩,⟨Z3528,(R Z7400 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R (R Z7575 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R Z4716 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1949,Z5621,Z1949,Z1949⟩,⟨Z2670,Z6644,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z447 65),Z4105,(R (R Z7685 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1416,Z5016,Z1416,Z1416⟩,⟨Z2153,(R (R Z5730 u103 103) u126 126),Z2153,Z2153⟩,⟨Z2878,(R (R Z6822 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z607,(R Z4415 u126 126),(R Z7814 u64 64),Z607⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5395 u103 103) u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5981 u24 24) u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7083 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z989,(R Z4548 u126 126),Z989,Z989⟩,⟨(R Z1814 u103 103),(R Z5514 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R Z7435 u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7465 u80 80),(R u65 Z24 65)⟩,⟨Z1035,(R Z4592 u103 103),Z1035,Z1035⟩,⟨Z1835,Z5547,Z1835,Z1835⟩,⟨(R u49 Z2532 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3861,(R (R Z7636 u24 24) u88 88),(R Z193 u72 72)⟩,⟨Z1335,Z4961,Z1335,Z1335⟩,⟨Z1989,(R Z5656 u106 106),Z1989,Z1989⟩,⟨Z2755,(R (R Z6719 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z543 79),(R Z4288 u106 106),Z7735,(R u79 Z543 79)⟩,⟨Z1442,Z5047,Z1442,Z1442⟩,⟨Z2219,(R Z5770 u106 106),Z2219,Z2219⟩,⟨(R u60 Z2959 60),Z6848,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4448,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1629 u64 64),(R Z5435 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u45 Z2330 45),Z6096,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7171 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z7494,(R u1 Z43 1)⟩,⟨Z1095,(R Z4628 u103 103),Z1095,Z1095⟩,⟨Z1856,Z5573,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6540,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3886,(R (R Z7654 u24 24) u88 88),(R Z296 u72 72)⟩,⟨Z1362,Z4981,Z1362,Z1362⟩,⟨(R u8 Z2039 8),(R (R Z5680 u103 103) u106 106),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2797,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z568,Z4332,(R Z7762 u64 64),Z568⟩,⟨(R u29 Z1470 29),(R Z5345 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z5803,Z2243,Z2243⟩,⟨(R u63 Z3011 63),Z6872,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z920,Z4491,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z6244,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,Z7323,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R Z7530 u64 64),(R u1 Z92 1)⟩,⟨Z1148,Z4675,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z5603,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z6596,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z371 8),Z4087,(R (R Z7670 u24 24) u88 88),(R u8 Z371 8)⟩,⟨Z1395,(R Z5000 u126 126),Z1395,Z1395⟩,⟨(R (R Z2079 u72 72) u103 103),Z5713,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2846,(R Z6805 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z588,Z4376,Z7794,Z588⟩,⟨(R u93 Z1495 93),Z5376,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2261 60),(R (R Z5841 u106 106) u126 126),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3062 60),(R (R Z6973 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z967,(R Z4526 u106 106),Z967,Z967⟩,⟨Z1765,(R Z5488 u106 106),Z1765,Z1765⟩,⟨Z2473,(R Z6321 u80 80),Z2473,Z2473⟩,⟨Z3543,(R (R (R Z7423 u24 24) u80 80) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z7582,Z141⟩,⟨(R u29 Z1267 29),Z4942,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1960,(R Z5627 u103 103),Z1960,Z1960⟩,⟨(R Z2678 u124 124),Z6656,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z483,(R Z4116 u126 126),Z7689,Z483⟩,⟨(R u60 Z1420 60),(R Z5022 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨(R Z2891 u88 88),(R (R Z6826 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z614 u80 80),Z4426,Z7828,(R Z614 u80 80)⟩,⟨Z1553,(R (R Z5401 u106 106) u126 126),Z1553,Z1553⟩,⟨(R u45 Z2301 45),Z5992,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7110 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z997,(R Z4559 u103 103),Z997,Z997⟩,⟨Z1819,Z5521,Z1819,Z1819⟩,⟨(R u113 Z2515 113),Z6412,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R Z7444 u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7471 u80 80),(R u65 Z28 65)⟩,⟨Z1039,Z4599,Z1039,Z1039⟩,⟨Z1840,Z5553,Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1345,Z4967,Z1345,Z1345⟩,⟨Z2001,(R Z5664 u103 103),Z2001,Z2001⟩,⟨Z2773,(R Z6747 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z547,Z4298,Z7742,Z547⟩,⟨Z1450,Z5315,Z1450,Z1450⟩,⟨Z2224,(R Z5781 u126 126),Z2224,Z2224⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6855 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u8 Z797 8),Z4456,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1639,Z5439,Z1639,Z1639⟩,⟨(R u45 Z2335 45),(R Z6168 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,(R (R Z7227 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R (R Z7502 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1118 u24 24),(R Z4636 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,Z5587,Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6552,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4064,(R (R Z7658 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1380,Z4985,Z1380,Z1380⟩,⟨(R u8 Z2045 8),(R (R Z5685 u103 103) u126 126),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2810,(R Z6785 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z572,(R Z4343 u106 106),(R Z7768 u64 64),Z572⟩,⟨(R u29 Z1475 29),Z5353,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,(R Z5812 u126 126),Z2247,Z2247⟩,⟨Z3045,Z6881,Z3045,Z3045⟩⟩,⟨⟨Z926,Z4500,Z926,Z926⟩,⟨Z1712,(R Z5465 u103 103),Z1712,Z1712⟩,⟨Z2448,Z6280,Z2448,Z2448⟩,⟨Z3493,Z7345,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7564,(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),(R Z4688 u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1930,(R Z5610 u106 106),Z1930,Z1930⟩,⟨(R u60 Z2645 60),Z6612,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R u8 Z378 8) u24 24),(R Z4094 u106 106),(R (R Z7675 u24 24) u88 88),(R (R u8 Z378 8) u24 24)⟩,⟨Z1408,(R Z5005 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z5719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6810,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z593,Z4383,Z7800,Z593⟩,⟨(R u29 Z1501 29),(R Z5382 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2275,Z5853,Z2275,Z2275⟩,⟨(R u60 Z3072 60),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z979,Z4532,Z979,Z979⟩,⟨Z1788,Z5495,Z1788,Z1788⟩,⟨(R Z2484 u80 80),(R Z6340 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3572,(R (R (R Z7427 u24 24) u80 80) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3825,Z7602,(R u8 Z159 8)⟩,⟨(R u93 Z1292 93),Z4946,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R Z5633 u106 106),Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z6672 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4262,(R Z7704 u64 64),(R u78 Z496 78)⟩,⟨Z1424,(R Z5027 u126 126),Z1424,Z1424⟩,⟨Z2197,(R Z5745 u126 126),Z2197,Z2197⟩,⟨(R Z2916 u61 61),Z6830,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u78 Z714 78),Z4431,Z7834,(R u78 Z714 78)⟩,⟨(R u29 Z1564 29),(R Z5410 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6001,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3310,Z7120,Z3310,Z3310⟩⟩,⟨⟨Z1004,Z4566,Z1004,Z1004⟩,⟨Z1823,Z5527,Z1823,Z1823⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,(R Z7448 u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3686,(R (R Z7478 u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z4608,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R (R Z5559 u103 103) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6508,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3878,(R (R Z7646 u24 24) u88 88),Z247⟩,⟨Z1353,(R Z4971 u103 103),Z1353,Z1353⟩,⟨Z2031,Z5668,Z2031,Z2031⟩,⟨Z2783,Z6756,Z2783,Z2783⟩⟩,⟨⟨Z554,Z4316,Z7746,Z554⟩,⟨Z1460,Z5327,Z1460,Z1460⟩,⟨Z2235,(R Z5791 u103 103),Z2235,Z2235⟩,⟨(R (R Z2997 u106 106) u126 126),Z6859,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5446 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6192,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3366,Z7249,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R (R Z7506 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1131,(R Z4652 u106 106),Z1131,Z1131⟩,⟨Z1864,Z5592,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z6568 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4072,(R (R Z7662 u24 24) u88 88),(R u8 Z355 8)⟩,⟨Z1384,Z4991,Z1384,Z1384⟩,⟨(R u8 Z2049 8),Z5694,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2835 u127 127),(R Z6791 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z577,Z4351,(R Z7775 u64 64),Z577⟩,⟨(R u93 Z1484 93),Z5364,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),(R Z5823 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3049 u124 124),(R Z6933 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z933,Z4515,Z933,Z933⟩,⟨Z1735,(R Z5473 u103 103),Z1735,Z1735⟩,⟨(R Z2458 u64 64),(R Z6296 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3500,Z7380,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R (R Z7569 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),(R Z4703 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1943,(R Z5617 u103 103),Z1943,Z1943⟩,⟨Z2660,(R Z6628 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R (R Z7680 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1412,(R Z5010 u126 126),Z1412,Z1412⟩,⟨Z2149,(R (R Z5725 u103 103) u106 106),Z2149,Z2149⟩,⟨Z2871,(R (R Z6818 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z600,Z4403,(R Z7807 u64 64),Z600⟩,⟨(R u29 Z1507 29),Z5386,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2290 u106 106),(R (R Z5906 u24 24) u88 88),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7068 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z984,Z4539,Z984,Z984⟩,⟨Z1800,Z5509,Z1800,Z1800⟩,⟨(R u113 Z2507 113),(R (R Z6353 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R (R (R Z7431 u24 24) u80 80) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z181,Z3830,Z7610,Z181⟩,⟨Z1310,Z4953,Z1310,Z1310⟩,⟨Z1973,Z5639,Z1973,Z1973⟩,⟨Z2734,Z6692,Z2734,Z2734⟩⟩,⟨⟨(R Z509 u106 106),Z4270,Z7709,(R Z509 u106 106)⟩,⟨(R u60 Z1428 60),(R Z5032 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2209,Z5757,Z2209,Z2209⟩,⟨Z2942,(R Z6838 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4436,(R Z7852 u64 64),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1581 93),Z5421,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7144 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z1018,Z4572,Z1018,Z1018⟩,⟨Z1827,(R Z5534 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2524 49),(R Z6448 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,(R Z7455 u80 80),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33167 ok33167)
