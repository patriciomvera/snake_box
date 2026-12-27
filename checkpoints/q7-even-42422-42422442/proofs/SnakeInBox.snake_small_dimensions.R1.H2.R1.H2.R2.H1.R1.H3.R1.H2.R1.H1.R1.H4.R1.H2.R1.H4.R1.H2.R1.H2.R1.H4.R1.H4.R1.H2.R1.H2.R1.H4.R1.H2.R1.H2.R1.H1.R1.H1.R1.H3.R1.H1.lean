import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 819750800968704134) (lf 98967723868206) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15772246155) (lf 107762541953080) (lf 15772246155) (lf 15772246155)) (node (lf 1080994218402152620) (lf 1153055655092715542) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9740205152083120300038) (lf 9150404794865009737744) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664260750) (lf 7896107283534492270646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 7305658325498614562824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 8560181054193896308774) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1225023080250851336) (lf 7896071241543333707806) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516157) (lf 1753174) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 8560172032700990390284) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653533) (lf 140751447654456) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10067542152) (lf 109962437656616) (lf 10067542152) (lf 10067542152)) (node (lf 125908377215173) (lf 1130485979774369812) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 131953073193006) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978771065159878) (lf 1130531062973005892) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856946257) (lf 130852890460196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 7822320312737077985344) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108003719927611542) (lf 936823494652919816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 15570108472) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 116558836432926) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 9298239993616737894484) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 7231862345302922264590) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157563659344281792) (lf 9076734940747651481668) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12819095703) (lf 9150539916047970631720) (lf 12819095703) (lf 12819095703)) (node (lf 14430052551) (lf 10403102742) (lf 14430052551) (lf 14430052551)) (node (lf 108807751456828358694338600) (lf 9003056024455457079316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309881))) (node (node (node (lf 7231862348606289805445) (lf 8855148803294062952464) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 8265006135112823734324) (lf 11745452171) (lf 11745452171)) (node (lf 14027399313) (lf 1130537660848177232) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731837160) (lf 1153029267752779812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79174300680324) (lf 136349106503696) (lf 79174300680324) (lf 79174300680324)) (node (lf 1499191) (lf 8855401031261475225664) (lf 1499191) (lf 1499191)) (node (lf 1549304248285167688) (lf 8707908112678497615880) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528440393833) (lf 134153707094086) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12147925125) (lf 94569274638376) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 1130485978969063432) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 936826793187803150) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 1153055658313941062) (lf 3514795) (lf 3514795))) (node (node (lf 10773348923201055662084) (lf 98967589650476) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7047028807) (lf 11141341222) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 7674593214670058078230) (lf 136905372803241) (lf 136905372803241)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 94567664025616) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 8265096207105371308084) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 639585917635510280) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 127554489745446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 9150359766565317345310) (lf 9731956871) (lf 9731956871)) (node (lf 1107986125593821334) (lf 116561655005256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 9076536751577721241612) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284712) (lf 17181802604) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 9150395800859894513704) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 1130538755527983112) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 738671706507608084) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 1153055660595642472) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 13288824902) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 1062931982679736342) (lf 15772246187) (lf 15772246187)) (lf 3293529)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 100067235512366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966988999) (lf 114359611818040) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 7305658340891777351716) (lf 1957999) (lf 1957999))) (node (node (lf 13490004103) (lf 105562780467216) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (node (lf 6376054807) (lf 1153012773199069192) (lf 6376054807) (lf 6376054807)) (node (lf 136905641205941) (lf 9002947947960004640806) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956873) (lf 9150485867354883948574) (lf 9731956873) (lf 9731956873)) (node (lf 1548459) (lf 136355548954736) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 9002947933666353479692) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 1099008059235991608) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 156134677839884) (lf 9150485872852442087464) (lf 156134677839884) (lf 156134677839884)) (node (lf 125358554284229) (lf 16845537300) (lf 125358554284229) (lf 125358554284229)) (node (lf 16040911015) (lf 936830091722686484) (lf 16040911015) (lf 16040911015)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 92919873962120) (lf 116559910174766) (lf 92919873962120) (lf 92919873962120)) (node (lf 1071978771065127054) (lf 1130538759554515012) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657386792662138960) (lf 882795691481956388) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13624270987) (lf 8855391997673941401616) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167561) (lf 7674728314962298044424) (lf 5839167561) (lf 5839167561)) (node (lf 136905775440087) (lf 16509747256) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14161436819) (lf 9298239963929923944478) (lf 14161436819) (lf 14161436819)) (node (lf 4362575917) (lf 138552693194836) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 1153011674090078222) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 1153051260133146692) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 9150548923247225389096) (lf 1302673) (lf 1302673)) (node (lf 118210990497927) (lf 1130511268676403222) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 90170020102166) (lf 132506789404873) (lf 132506789404873)) (lf 3506491))) (node (node (node (lf 2617319431) (lf 6641584550441164013584) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 1130538761970434152) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011597586640) (lf 1153030367264423972) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 94567664820356) (lf 6715371534432717832222) (lf 94567664820356) (lf 94567664820356)) (node (lf 65424633159703) (lf 9298276011418640646208) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007711) (lf 1153055654153191432) (lf 1007711) (lf 1007711)) (node (lf 66528440295481) (lf 129756331606096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 954862087049461892) (lf 95668786282536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 16845438984) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 8707908115977032499214) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 9003056057440805912656) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 7084369473998944649260) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 1130511269750145062) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063144) (lf 10066788374) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 6715398548333900709904) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 9150593965840568942644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5704818709) (lf 1153002877594271752) (lf 5704818709) (lf 5704818709)) (node (lf 68727329169461) (lf 17181229094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222795) (lf 95668115193886) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 117661166649416) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 1153012773467504652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140754200461544) (lf 891820483057057848) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12282159239) (lf 100066832859176) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028284) (lf 1130494775330652172) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449944167) (lf 9076536755975767752724) (lf 7449944167) (lf 7449944167)) (node (lf 3277079) (lf 1153056760912593012) (lf 3277079) (lf 3277079))) (node (node (lf 10847144907794660253702) (lf 136350985551916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128106595131529) (lf 15570526312) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1153029266813255702) (lf 68727060930605) (lf 68727060930605)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 100067235512366) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040730767) (lf 138005084799032) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 9076545771971115532324) (lf 16175194343) (lf 16175194343))) (node (node (lf 11342520453) (lf 7896107262643771342864) (lf 11342520453) (lf 11342520453)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 114358336749576) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 8781695105466144456742) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 117658348077086) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564843) (lf 2031736) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 81373390077966) (lf 1843297) (lf 1843297)) (node (lf 141304224751857) (lf 140753863868472) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (node (lf 125358554259588) (lf 1130512368053829652) (lf 125358554259588) (lf 125358554259588)) (node (lf 9076870068535266164902) (lf 7674728321559367811092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 127554691563656) (lf 100067638165556) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750363153) (lf 1044943975603830854) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 1098968476816965668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3020005387) (lf 9150548910053085855760) (lf 3020005387) (lf 3020005387)) (node (lf 134702859460773) (lf 136352327729216) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885321) (lf 7674737322161552801800) (lf 8120885321) (lf 8120885321)) (node (lf 135805189939383) (lf 127556503011396) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5704425491) (lf 138549069316126) (lf 5704425491) (lf 5704425491)) (node (lf 8389107765) (lf 138552827412566) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 107761669537806) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 8707800060372300988486) (lf 3227907) (lf 3227907))) (node (node (lf 1843345) (lf 9298275998224501112872) (lf 1843345) (lf 1843345)) (node (lf 1035945575462789254) (lf 11007123492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608430249) (lf 8560027923010472411158) (lf 128108608430249) (lf 128108608430249)) (lf 3440961))) (node (node (node (lf 4764852231) (lf 7822176171160722800656) (lf 4764852231) (lf 4764852231)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 1130538762373087342) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 1153049058962374692) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603766799) (lf 7822176178857304195102) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418967) (lf 117661166649416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 6051198665889813790732) (lf 1810635) (lf 1810635)) (node (lf 8121131065) (lf 17181573200) (lf 8121131065) (lf 8121131065))) (node (node (lf 47832447049751) (lf 95668786282536) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 1130512367248523272) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 6124994653782087483412) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1153051260938453072) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 7896071249239915102252) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094345) (lf 1130531060959739942) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052578913616040) (lf 127553416003606) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342663))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 138550545711156) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 1153003977105915912) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434528969722038816768052) (lf 1044926379994841126) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6420178585566483398790) (lf 9297969747952281223198) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953542185) (lf 136352864600136) (lf 35737953542185) (lf 35737953542185)) (node (lf 794717) (lf 127552744914956) (lf 794717) (lf 794717)) (node (lf 2056427) (lf 1044943972181000248) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 9150404808059149271080) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248559293) (lf 1130537656284774412) (lf 17248559293) (lf 17248559293)) (node (lf 7986864231) (lf 7674593213570546450452) (lf 7986864231) (lf 7986864231)) (lf 3391773)) (node (node (lf 96218610196615) (lf 9298113870836938735660) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560226109437932765320) (lf 15973179502) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 8781541974282720559126) (lf 132507057873069) (lf 132507057873069)) (lf 3473761)))) (node (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 7896107279136445759534) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845511) (lf 891820488761327684) (lf 16040845511) (lf 16040845511)) (node (lf 16040911023) (lf 108862657576996) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490266249) (lf 109960827043856) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 9298276005921082507318) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 134149546344456) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618382004) (lf 1153055656166457382) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1204243) (lf 1294366) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 117661971955796) (lf 1466523) (lf 1466523)) (node (lf 141302345474257) (lf 1153003977508569102) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224686273) (lf 1153030369411907652) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1288081172555022350) (lf 138549740404776) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1468220762355195910) (lf 1130538756333289492) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129453998121) (lf 8560226080294565445652) (lf 62129453998121) (lf 62129453998121)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 7084261372214724771856) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 100067638165556) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1513262256791027728) (lf 1130537660177088582) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 141303419347177) (lf 8560172045895129923620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887652990688889487364) (lf 123154966773776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098981675319574676) (lf 8855392024062220468288) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967241) (lf 8707800026287440527368) (lf 8120967241) (lf 8120967241)) (node (lf 9150697582724241866934) (lf 114362497499206) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981059645083369476) (lf 7379472340983537303592) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559221) (lf 138554572243056) (lf 12953559221) (lf 12953559221)) (node (lf 133056612319460) (lf 129751902421006) (lf 133056612319460) (lf 133056612319460)) (node (lf 3318163) (lf 8781695123058330501190) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 7822203208151649861676) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1130512369127571492) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 1153011674626949142) (lf 136904835899593) (lf 136904835899593)) (lf 3547567))) (node (node (node (lf 79187223900077411688054791) (lf 92368640737296) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 130304812884133) (lf 131953475846196) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 7305541231908302716936) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 11140530214) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961448981879698046982) (lf 7084324430306089467934) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135801968320663) (lf 1638472) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 135255500439656) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10256777044238822162438) (lf 98967321215016) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 7674521155976508391444) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 1153056758496673872) (lf 3408145) (lf 3408145))) (node (node (lf 1026919682631073957) (lf 109962706092076) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912455614661) (lf 1269816) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 17181098006) (lf 15906726091) (lf 15906726091)) (lf 3244369))) (node (node (node (lf 9740061023700435124228) (lf 98965710602256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 8265006136212335362102) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 9002749773083725561864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320629) (lf 8560172046994641551398) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361898505) (lf 7896026205547059920926) (lf 44531361898505) (lf 44531361898505)) (node (lf 94300641436780481776877608) (lf 138552693194836) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15101305045) (lf 17181016076) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675216444) (lf 1044949469739221048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1237141) (lf 8265006128515753967656) (lf 1237141) (lf 1237141)) (node (lf 1459212463588810756) (lf 16845488142) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7986798631) (lf 107762072190996) (lf 7986798631) (lf 7986798631)) (lf 3408159)) (node (node (lf 127004935774343) (lf 131952938975276) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 16510050422) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 9076734915458884042774) (lf 139104396091565) (lf 139104396091565)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 1035927981531660455) (lf 9297969756748374245422) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027415751) (lf 138001863180344) (lf 14027415751) (lf 14027415751)) (node (lf 1135039063399415980) (lf 91270471270436) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9740205152083120300036) (lf 9297978747454954586128) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071961176664227982) (lf 9150485880549023481910) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653250196) (lf 7674593206973476683784) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028053) (lf 1153030367398641702) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1225023080250834952) (lf 9150449838557864919070) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11585104751533025017898) (lf 136354475212896) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510338079) (lf 1153029266142167052) (lf 6510338079) (lf 6510338079)) (node (lf 141304224653501) (lf 1099005860212703288) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302683) (lf 7822320299542938452008) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 1130493676355878932) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 136351119769646) (lf 128104447402149) (lf 128104447402149)) (node (lf 999913480043151502) (lf 1130533261996294212) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856913489) (lf 134151425392676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476770955) (lf 138548129792016) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 9150485886046581620800) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 1098953083654176776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440148023) (lf 15838576696) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161191059) (lf 9150548917749667250206) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 131955623329876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 7305649321597894688782) (lf 843877) (lf 843877)) (node (lf 1157563659344150720) (lf 1153035866970128452) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 14966579351) (lf 9298113868637915480104) (lf 14966579351) (lf 14966579351)) (node (lf 15503794375) (lf 16845553686) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 1153049057888632852) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326265))) (node (node (node (lf 1105927) (lf 9150296708473952649232) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 9150449850652492824628) (lf 15772016811) (lf 15772016811)) (node (lf 16175079633) (lf 1130533264412213352) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919587536) (lf 8560181053094384680996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774698310208405636) (lf 138548129792016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 9150548936441364922432) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956272712) (lf 1153049057083326472) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147509) (lf 135253218738246) (lf 8121147509) (lf 8121147509))) (node (node (lf 14295408773) (lf 6641611585233067819048) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 1130493675550572552) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 140747018272782) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1153056757825585222) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927599102173188) (lf 7822230229749414133804) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4899528713) (lf 16845684774) (lf 4899528713) (lf 4899528713)) (node (lf 132506789159081) (lf 8560036930209727168534) (lf 132506789159081) (lf 132506789159081)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 9150359758868735950864) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 8855392017465150701620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933397) (lf 7674485120582419595272) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867061) (lf 129753513033766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671497359) (lf 94568603549726) (lf 10671497359) (lf 10671497359)) (node (lf 1107989974220062870) (lf 8855401035659521736776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 1153011673955860492) (lf 1728667) (lf 1728667)) (node (lf 140754200477940) (lf 17181818990) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10671546503) (lf 9297969753449839362088) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 140747891343368) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 7231862348601457147924) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1153056760107286632) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 117659287601196) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 16845946950) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1098960780235571222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 7822239238048180518958) (lf 1384489) (lf 1384489)) (node (lf 16040730823) (lf 138004279394360) (lf 16040730823) (lf 16040730823)) (node (lf 13503521126143666995246) (lf 8560036937906308562980) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731907717) (lf 7822284257551779889168) (lf 9731907717) (lf 9731907717)) (node (lf 12282405043) (lf 1490998) (lf 12282405043) (lf 12282405043)) (node (lf 7986667591) (lf 9127264264) (lf 7986667591) (lf 7986667591)) (node (lf 136905641074869) (lf 9076734924254977064998) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059465) (lf 9298059819944828796958) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548443) (lf 138554572243056) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 8707908114877520871436) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 140753326932024) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 156136825323532) (lf 9298059825442386935848) (lf 156136825323532) (lf 156136825323532)) (node (lf 116561655931012) (lf 85222083723284) (lf 116561655931012) (lf 116561655931012)) (node (lf 16577781959) (lf 1044916484390191124) (lf 16577781959) (lf 16577781959)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580068) (lf 131953073193006) (lf 127554691580068) (lf 127554691580068)) (node (lf 1071978770662473870) (lf 140750642962500) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792527921232) (lf 891802890870915108) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7453250302387237781643) (lf 9150539902853831098384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 117660629778496) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120885333) (lf 8560172030501967134728) (lf 8120885333) (lf 8120885333)) (node (lf 136905775440055) (lf 2097208) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7748434236364146507923) (lf 131951999451166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532541) (lf 9150666042126304673878) (lf 532541) (lf 532541)) (node (lf 1594336947366314084) (lf 91268994875406) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3187075) (lf 1153055658179723332) (lf 3187075) (lf 3187075))) (node (node (lf 1581215) (lf 117659019165736) (lf 1581215) (lf 1581215)) (node (lf 15503909063) (lf 1130512368188047382) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404841) (lf 738672806019235862) (lf 132506789404841) (lf 132506789404841)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 6715371526736136437776) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 7822320306140008218676) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178546321) (lf 140753058881640) (lf 132505178546321) (lf 132505178546321)) (node (lf 1990771) (lf 8707908128071660404772) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 7084306415907579953182) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 136352327729216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844770111562) (lf 1153056753664835592) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8121147449) (lf 130855843250256) (lf 8121147449) (lf 8121147449))) (node (node (lf 1237015) (lf 7822203205952626606120) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 137997836550152) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 1153055654555844622) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 9076843033735778336848) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 9150404810258172526636) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 1130512369261789222) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 107762206408726) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227975))) (node (node (node (lf 13355901063) (lf 7822203192758487072784) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9298167918430513791028) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 6124994647185017716744) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389332) (lf 882796790993584166) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10671480967) (lf 98966650126366) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558569) (lf 123158724870216) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 9395699724) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 936856480001851448) (lf 1024123) (lf 1024123))) (node (node (lf 14429642887) (lf 7822239234749645635624) (lf 14429642887) (lf 14429642887)) (node (lf 175926223028280) (lf 10403020812) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986815079) (lf 91269397528596) (lf 7986815079) (lf 7986815079)) (lf 3293463)) (node (node (lf 10847144912192706764806) (lf 138550008840236) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 128107132035209) (lf 16846225512) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788193594314408036) (lf 7674737329858134196246) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 7822284274044454305838) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040681671) (lf 138005219033144) (lf 16040681671) (lf 16040681671)) (node (lf 132507192058031) (lf 1153012775078117412) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13490004101) (lf 8265042144118633463824) (lf 13490004101) (lf 13490004101)) (node (lf 16308953267) (lf 9150548930943806783542) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 127552476479496) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 9003056034351061729318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14026940557) (lf 131951999451166) (lf 14026940557) (lf 14026940557)) (node (lf 1564827) (lf 2064508) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 6051207674188580175886) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224751841) (lf 140753998102584) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 34636696838159) (lf 123156577386536) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 1130531059751780372) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8560181044298291658772) (lf 1908841) (lf 1908841)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 7896026217641687826484) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 1130531063107223622) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 1107975676205924388) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140957189) (lf 9298122862643030704144) (lf 1140957189) (lf 1140957189)) (node (lf 134702322458773) (lf 138551351017536) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256201) (lf 8560181037701221892104) (lf 6510256201) (lf 6510256201)) (node (lf 1117028513516142806) (lf 129755526299716) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 3556941829) (lf 6641602578033813061672) (lf 3556941829) (lf 3556941829)) (node (lf 499757) (lf 9298276029010826690656) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 108861181181966) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 8781587036667273412678) (lf 3260675) (lf 3260675))) (node (node (lf 1843393) (lf 136350717116456) (lf 1843393) (lf 1843393)) (node (lf 1646665) (lf 16845668388) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 8707601875600417259542) (lf 136905372803301) (lf 136905372803301)) (lf 3473729))) (node (node (node (lf 2617434119) (lf 7895963147455695224848) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125925) (lf 116560312827956) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 1130538762775740532) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 1153051257985663012) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750411) (lf 9150341752166807830558) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642742935) (lf 131954818023496) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 1153002877862707212) (lf 2056413) (lf 2056413)) (node (lf 8121032761) (lf 129757942218856) (lf 8121032761) (lf 8121032761))) (node (node (lf 10256632915856606773254) (lf 6715425583125804515368) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 936833943771676680) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 82473304375316) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1153052360450097232) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 9150449846254446313516) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416009) (lf 1130533259983028262) (lf 5436416009) (lf 5436416009)) (node (lf 1925227) (lf 129752439291926) (lf 1925227) (lf 1925227)) (lf 3162443))) (node (node (node (lf 22541129293831) (lf 7822230214356251344912) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971407) (lf 105565330604086) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 90169080578056) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 1098969576328593446) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1187857) (lf 98966650126366) (lf 1187857) (lf 1187857)) (node (lf 66524816023605) (lf 138551887888456) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 129751768203276) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 1062958370958917688) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 100066832859176) (lf 100615985488007) (lf 100615985488007)) (node (lf 140750441922748) (lf 140747891376140) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 8560036929110215540756) (lf 7449927751) (lf 7449927751)) (lf 3490077)) (node (node (lf 127005338443943) (lf 116559775957036) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 16846274670) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 9076689879462610255894) (lf 139104127639725) (lf 139104127639725)) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 9150485876150976970798) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966907023) (lf 1130512371275055172) (lf 14966907023) (lf 14966907023)) (node (lf 1080995317913796782) (lf 114360215797796) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7379454313395251101828) (lf 116557896908816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64324987412501) (lf 136351656640566) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951430) (lf 135249057988616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150688575524852891828) (lf 13153894456) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1543675923) (lf 7896161313535881281566) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 9150593983432754987092) (lf 2056371) (lf 2056371)) (node (lf 15101305041) (lf 6125057700878335901710) (lf 15101305041) (lf 15101305041)) (node (lf 141303956250849) (lf 8560226106682844512324) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1288081174635470870) (lf 1376296) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1468229558448218118) (lf 140747891441684) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 108807751488355205487820872) (lf 9002947938064399990804) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178809))) (node (node (node (lf 11074183301) (lf 7379409277394614468624) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 105565196386356) (lf 11745468587) (lf 11745468587)) (node (lf 1513271052884049936) (lf 1130538759688732742) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507057856721) (lf 8781532974780047196196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95117487743115) (lf 9298239956233342550032) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098977826827436180) (lf 9150539929242110165056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900407449786155080) (lf 8781587002582412951560) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1117028512710705334) (lf 127556637229126) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147925139) (lf 7822194198753371848744) (lf 12147925139) (lf 12147925139)) (node (lf 12953559213) (lf 138555109113976) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 9003056051943247773766) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 8855220876281263800364) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1130537657895387172) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 91269531746326) (lf 136904835899561) (lf 136904835899561)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 6641602564839673528336) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 136351522422836) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 7674476113383164837896) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 107763280150566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387275) (lf 7379472335485979164702) (lf 96216999387275) (lf 96216999387275)) (node (lf 855784546461073558) (lf 7896161336625625464904) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 738667308461096972) (lf 2056415) (lf 2056415)) (node (lf 141303956300009) (lf 17181769832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10256777044239291965446) (lf 7822230227550390878248) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 1130533257969762312) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 9002686729286012026900) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 8781713156148537688168) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284316102788) (lf 9150485875051465343020) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595147973) (lf 2056248) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 891795194289520662) (lf 15906726059) (lf 15906726059)) (lf 3178841))) (node (node (node (lf 9740205138888510980100) (lf 7379517363785671557136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855780147877691534) (lf 8855301946572114755638) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990909030104334484) (lf 1153011673687425032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 9002893904764476096550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 9150404802561591132190) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511308765289750364200) (lf 1736788) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980386013) (lf 936825693676175372) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 1062963868517138488) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10134659209) (lf 9150449844055423057960) (lf 10134659209) (lf 10134659209)) (node (lf 1459221259681832964) (lf 85221681070094) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 6912794663) (lf 108861583835156) (lf 6912794663) (lf 6912794663)) (lf 3178789)) (node (node (lf 100617059360903) (lf 9298276000423524368428) (lf 100617059360903) (lf 100617059360903)) (node (lf 181426532737034) (lf 16846340214) (lf 181426532737034) (lf 181426532737034)) (node (lf 139104127590573) (lf 1153035863883120662) (lf 139104127590573) (lf 139104127590573)) (lf 3178857))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 98967723868206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16040730827) (lf 108862053597240) (lf 16040730827) (lf 16040730827)) (node (lf 1135037413930598572) (lf 747687701855387684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731907719) (lf 100065222246416) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959233624260750) (lf 109963377180726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 8707610875103090622472) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 8560226090190170095654) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 79724190736521) (lf 105563719991326) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564861) (lf 138553498501216) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7674737324360576057356) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527069) (lf 1108013059601662008) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269907) (lf 7896107275837910876200) (lf 1269907) (lf 1269907)) (node (lf 125907571875973) (lf 1130494775867523092) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 17181081620) (lf 16577847527) (lf 16577847527)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 1425454) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071971074081079438) (lf 1130534361507938372) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722695761) (lf 135250937036836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 1179664) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 9298059838636526469184) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 140746615619592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538391) (lf 15972810808) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 9298276022413756923988) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 8560027918612425900046) (lf 942181) (lf 942181)) (node (lf 1157563658807279808) (lf 9003056050843736145988) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12819095695) (lf 116559507521576) (lf 12819095695) (lf 12819095695)) (node (lf 13490512007) (lf 85222217941014) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 1153055654958497812) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 9297870661063897497616) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 9298023803242437673012) (lf 15771984011) (lf 15771984011)) (node (lf 15101206673) (lf 1130534363923857512) (lf 15101206673) (lf 15101206673)) (node (lf 1153054011731837136) (lf 8707755005684329529380) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 94567664820362) (lf 6346436652957855711262) (lf 94567664820362) (lf 94567664820362)) (node (lf 65424767508519) (lf 9298122889031309770816) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956256328) (lf 9003074032256896827400) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 66528440393785) (lf 17181491270) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295670933) (lf 6715398561528040243240) (lf 14295670933) (lf 14295670933)) (node (lf 1135012671898681516) (lf 1130494775062216712) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852630117) (lf 1153029266276384782) (lf 7852630117) (lf 7852630117)) (node (lf 3358983) (lf 8707908152260916215888) (lf 3358983) (lf 3358983))) (node (node (lf 10773348927599370608644) (lf 9297969755648862617644) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729259986953) (lf 91269867438118) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 8707610882799672016918) (lf 136904835670185) (lf 136904835670185)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 94567664025616) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674252) (lf 9150539922645040398388) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6241820693) (lf 81372987424776) (lf 6241820693) (lf 6241820693)) (node (lf 66528305913909) (lf 134151559610406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745239183) (lf 7822203200455068467230) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558581) (lf 9150548940839411433544) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 91268860657676) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 17181868148) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282224791) (lf 98967321215016) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702584) (lf 1130484879725854732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 7305649324896429572116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162391) (lf 1153055660864077932) (lf 3162391) (lf 3162391))) (node (node (lf 56628003266567) (lf 123156845821996) (lf 56628003266567) (lf 56628003266567)) (node (lf 128107132035269) (lf 13959913552) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 140747555143702) (lf 1941613) (lf 1941613)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 7896026214343152943150) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027382927) (lf 138004547862584) (lf 14027382927) (lf 14027382927)) (node (lf 16175194347) (lf 8707610890496253411364) (lf 16175194347) (lf 16175194347))) (node (node (lf 92918464454789) (lf 109960827043856) (lf 92918464454789) (lf 92918464454789)) (node (lf 12148170899) (lf 8855392018564662329398) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 107761266884616) (lf 5839052823) (lf 5839052823)) (node (lf 139104664461525) (lf 1153035864956862502) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026940559) (lf 109961766567966) (lf 14026940559) (lf 14026940559)) (node (lf 2056381) (lf 1966192) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1153049057351761932) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513899808129212) (lf 140753461166136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 156136825651220) (lf 109962437656616) (lf 156136825651220) (lf 156136825651220)) (node (lf 125357748953220) (lf 137998641856532) (lf 125357748953220) (lf 125357748953220)) (node (lf 16577781927) (lf 1098959680723943444) (lf 16577781927) (lf 16577781927)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 136351119769646) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 936857584546742342) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 1044925280483213348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 9298113855443775946768) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 123158187999296) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272585) (lf 8707745983091911983112) (lf 6510272585) (lf 6510272585)) (node (lf 136905775308983) (lf 108864805060676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1220629) (lf 9298275992726942973982) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 131955757547606) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 7674593210272011567118) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 1153056757691367492) (lf 3195139) (lf 3195139))) (node (node (lf 1843359) (lf 9150593959243499175976) (lf 1843359) (lf 1843359)) (node (lf 14430036103) (lf 1130531059885998102) (lf 14430036103) (lf 14430036103)) (node (lf 136904835915977) (lf 7231862349700968775702) (lf 136904835915977) (lf 136904835915977)) (lf 3375425))) (node (node (node (lf 1543626759) (lf 7084306408210998558736) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7896107282434980642868) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353681) (lf 1130537662727225452) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986913395) (lf 9003056033251550101540) (lf 7986913395) (lf 7986913395))) (node (node (lf 17043571204107) (lf 7379454321087469649950) (lf 17043571204107) (lf 17043571204107)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 78074720927756) (lf 1827037) (lf 1827037)) (node (lf 8121131113) (lf 134154378182736) (lf 8121131113) (lf 8121131113))) (node (node (lf 30238650327059) (lf 9150368779262130241576) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592287) (lf 882790748243132424) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1153056754067488782) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 1153049061915164752) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063557) (lf 9297978762848117375020) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899512329) (lf 936839992360697894) (lf 4899512329) (lf 4899512329)) (node (lf 9150634525732254580904) (lf 108861718052886) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743))) (node (node (node (lf 13356032135) (lf 95667175669776) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 131953475846196) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 7305586267904576503816) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389300) (lf 891803990382542886) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222791) (lf 7822230222052832739358) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 131954818023496) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321749) (lf 107761535320076) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 140750642249784) (lf 2072827) (lf 2072827))) (node (node (lf 14429905047) (lf 8264961092519480180776) (lf 14429905047) (lf 14429905047)) (node (lf 175926223011896) (lf 16845471756) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047274567) (lf 7231871355800711905300) (lf 7047274567) (lf 7047274567)) (lf 3326231)) (node (node (lf 10847144912193109417990) (lf 1409068) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1044949476249747652) (lf 15838961772) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429734148749317144620) (lf 8560181045397803286550) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375457)))) (node (node (node (node (lf 80273610948740) (lf 3195253) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999399) (lf 7896071250339426730030) (lf 57728185999399) (lf 57728185999399)) (node (lf 13624729743) (lf 17181139000) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 11006312484) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342585993) (lf 9150485859658302554128) (lf 11342585993) (lf 11342585993)) (node (lf 16308920467) (lf 9150666024534118629430) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 129751499767816) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618513108) (lf 1153049059096592422) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14026940553) (lf 136350046027806) (lf 14026940553) (lf 14026940553)) (node (lf 2056383) (lf 8855401042256591503444) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 6124994650483552600078) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224751809) (lf 7674737355146901635140) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 52228882882575) (lf 131952670539816) (lf 52228882882575) (lf 52228882882575)) (node (lf 56630687883271) (lf 1130533258775068692) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642313) (lf 9002902902068126203924) (lf 66528037642313) (lf 66528037642313)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 6198817656675055681552) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 8264961099116549947444) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192721) (lf 1130533262130511942) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 140748494667812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3020038157) (lf 9150593946049359642640) (lf 3020038157) (lf 3020038157)) (node (lf 846776247694688404) (lf 1572928) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967253) (lf 1153030365385375752) (lf 8120967253) (lf 8120967253)) (node (lf 1117028513516142774) (lf 134153572876356) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 5704425477) (lf 6715389554328785485864) (lf 5704425477) (lf 5704425477)) (node (lf 8389107757) (lf 9298276037806919712880) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 114358739402766) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 9076734941847163109446) (lf 3285391) (lf 3285391))) (node (node (lf 15101075601) (lf 138549740404776) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453701) (lf 137999715598372) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 9002749780780306956310) (lf 132506789388489) (lf 132506789388489)) (lf 3506497))) (node (node (node (lf 4764917767) (lf 9150341744470226436112) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 117659824472116) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309199059) (lf 76974940848136) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 1153052357497307172) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750407) (lf 9297915704756752678942) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505322663) (lf 136352864600136) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 6051207673089068548108) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 130857453863016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777031044682629126) (lf 7084360464600666636328) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 1130517864806744072) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 675621311724306452) (lf 15638241477) (lf 15638241477)) (node (lf 3162383) (lf 9076897076931306881104) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436549) (lf 9298023798844391161900) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 130851950936086) (lf 7449976939) (lf 7449976939)) (lf 3178833))) (node (node (node (lf 40133315338247) (lf 9150395787665754980368) (lf 40133315338247) (lf 40133315338247)) (node (lf 105015105872015) (lf 7822284278442500816950) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330671253) (lf 7231862342004387381256) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 140748628885542) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 7084369466302363254814) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (node (lf 761941) (lf 130851279847436) (lf 761941) (lf 761941)) (node (lf 68727329366109) (lf 1098987168514752568) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 9002758786880050085908) (lf 7449927719) (lf 7449927719)) (lf 3522845)) (node (node (lf 100616656707719) (lf 9298122878036193493036) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044949476249747592) (lf 16375832692) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091621) (lf 1153030366324899862) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 109962840309806) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040648847) (lf 1130517868833275972) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 127554355527716) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 17180983304) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298262528114529304756) (lf 13288128568) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422740499) (lf 9150539910550412492830) (lf 3422740499) (lf 3422740499)) (node (lf 1400987) (lf 9298167936022699835476) (lf 1400987) (lf 1400987)) (node (lf 17248821469) (lf 90169483231246) (lf 17248821469) (lf 17248821469)) (node (lf 141303956250817) (lf 8707800059272789360708) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1288081174635470862) (lf 7896161319033439420456) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027736550504451858438) (lf 1130493676490096662) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807751488355205487820840) (lf 1153035863748902932) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211577))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 7822284277342989189172) (lf 11611234443) (lf 11611234443)) (node (lf 15101206729) (lf 140750777180230) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347153) (lf 9002893903664964468772) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 95117487743109) (lf 131951059927056) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 9298113881832055013440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634376) (lf 9076734907762302648328) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1112522164304265398) (lf 129755660517446) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14295408787) (lf 9150359772062875484200) (lf 14295408787) (lf 14295408787)) (node (lf 16980123837) (lf 1130480481410842632) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 135249460641806) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 1153049061244076102) (lf 3449251) (lf 3449251))) (node (node (lf 24741763391493) (lf 95669054717996) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436416071) (lf 1130538757407031332) (lf 5436416071) (lf 5436416071)) (node (lf 128108474212521) (lf 747680005273993238) (lf 128108474212521) (lf 128108474212521)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 7084324422609508073488) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 138550545711156) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309182611) (lf 1152998479547695112) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 94568603549726) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220161190) (lf 8855392028460266979400) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 7231862344203410636812) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 130857722298476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10671546515) (lf 7896017203845363302440) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 1130534357481406472) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 6125057704176870785044) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 9003074085033454960744) (lf 3522833) (lf 3522833))) (node (node (lf 1026919682362613892) (lf 9298059827641410191404) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 110514274869385) (lf 13154607172) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 936831191234314262) (lf 16040943819) (lf 16040943819)) (lf 3211609))) (node (node (node (lf 79791760605864921497911300) (lf 7896026197850478526480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664260774) (lf 9150449851752004452406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364884) (lf 91268592222216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 1153029267886997542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224988445433233416) (lf 100066161770526) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11511308769138242404392) (lf 136353804124246) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353237) (lf 140746884055052) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719085) (lf 1098992666072973368) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237129) (lf 9298023796645367906344) (lf 1237129) (lf 1237129)) (node (lf 11953940565910847266820) (lf 1130512367651176462) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463)) (lf 3195173)) (node (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 1925323) (lf 2097307) (lf 1925323) (lf 1925323)) (node (lf 1135039063399416036) (lf 8707908120375079010326) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211625))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3244397) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 7379517380278345973806) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027415695) (lf 138001997414456) (lf 14027415695) (lf 14027415695)) (node (lf 1135039063399366828) (lf 7231871364596804927524) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11342520455) (lf 7379562399781945344016) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 5839151127) (lf 9002758780282980319240) (lf 5839151127) (lf 5839151127)) (node (lf 136905641205973) (lf 8707800042780114944038) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956877) (lf 109961766567966) (lf 9731956877) (lf 9731956877)) (node (lf 1548467) (lf 1835104) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 8560226075896518934540) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131228) (lf 140753058463800) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269899) (lf 8855337967672552390696) (lf 1269899) (lf 1269899)) (node (lf 125908377182341) (lf 10403086356) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 891794094777892884) (lf 16040911047) (lf 16040911047)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 9150539919346505515054) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065159822) (lf 1130537660042870852) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657386792662171752) (lf 17181212708) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 7896161305839299887120) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 109964048269376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272597) (lf 7305793433487435923464) (lf 6510272597) (lf 6510272597)) (node (lf 136905775538359) (lf 16375513144) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14161207443) (lf 9150666011339979096094) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 136353669906516) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 9076536752677232869390) (lf 876647) (lf 876647)) (node (lf 1157561459784024256) (lf 1153049061109858372) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8191210140077751713934) (lf 8855401018067335692328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 137998776074262) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 6125057705276382412822) (lf 136905372803303) (lf 136905372803303)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981860438154) (lf 105565196386356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16174948497) (lf 1130537662458789992) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 9002902910864219226148) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 94567463469188) (lf 6641584558137745408030) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424767508503) (lf 9298239982621621616704) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1153051256106614792) (lf 778333) (lf 778333)) (node (lf 8121147497) (lf 127557308317776) (lf 8121147497) (lf 8121147497))) (node (node (lf 117110136283269) (lf 7379481348182792060968) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 10402988040) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 8560226076996030562318) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 8781695128555888640080) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 137999849816102) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063176) (lf 1153012774138593302) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 6641611572038928285712) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 9298122882434240004148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7852433477) (lf 8707529810309797806088) (lf 7852433477) (lf 7852433477)) (node (lf 68727329300533) (lf 135251071254566) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671480971) (lf 7895990176750040891422) (lf 10671480971) (lf 10671480971)) (node (lf 31339772813353) (lf 9298122893429356281928) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 7674593209172499939340) (lf 1663131) (lf 1663131)) (node (lf 140754200477928) (lf 17181884534) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14429708439) (lf 7379517376979811090472) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702584) (lf 738675560435449868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455)) (node (lf 3211543) (lf 1153056760509939822) (lf 3211543) (lf 3211543))) (node (node (lf 10847144912193109426215) (lf 131952938975276) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 114912455598217) (lf 16846028880) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930667) (lf 7674728322658879438870) (lf 68727060930667) (lf 68727060930667)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9297978763947629002798) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966988943) (lf 138004682096696) (lf 14966988943) (lf 14966988943)) (node (lf 132507192090799) (lf 9002758795676143108132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 110510650499205) (lf 7822320286348798918672) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308936883) (lf 9150539923744552026166) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 108860778528776) (lf 7986667543) (lf 7986667543)) (node (lf 139104664461493) (lf 8707908129171172032550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731940489) (lf 116558836432926) (lf 9731940489) (lf 9731940489)) (node (lf 1564851) (lf 138555109113976) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 6051198666989325418510) (lf 1826975) (lf 1826975)) (node (lf 9335178535360133824700) (lf 1108019656671526968) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825651212) (lf 116559507521576) (lf 156136825651212) (lf 156136825651212)) (node (lf 1026937276696404100) (lf 1130511268542185492) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15503777959) (lf 140747420925972) (lf 15503777959) (lf 15503777959)) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 138550143057966) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192777) (lf 1130517868967493702) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 1062939679261130788) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1140957195) (lf 116557896908816) (lf 1140957195) (lf 1140957195)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967255) (lf 1153029265873731592) (lf 8120967255) (lf 8120967255)) (node (lf 135805995245751) (lf 114362363281476) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3556941843) (lf 136350046027806) (lf 3556941843) (lf 3556941843)) (node (lf 499765) (lf 136353804124246) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 9529917454) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8560226107782356140102) (lf 3219847) (lf 3219847))) (node (node (lf 1581201) (lf 131952670539816) (lf 1581201) (lf 1581201)) (node (lf 15503777927) (lf 1130537656955863062) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915945) (lf 7305649325995941199894) (lf 136904835915945) (lf 136904835915945)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 92368640737296) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 9298059832039456702516) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1080987069898621072) (lf 1130537662861443182) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577896691) (lf 9076843009546522525732) (lf 16577896691) (lf 16577896691))) (node (node (lf 17043571204103) (lf 92369580261406) (lf 17043571204103) (lf 17043571204103)) (node (lf 135801968418983) (lf 116561655005256) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 639588116658765836) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 135253889826896) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 47830836371475) (lf 9297942731852075089960) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309023) (lf 1130511267736879112) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 6051207677487115059220) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 9003074071839315427408) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 105564659515436) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 1130517866820010022) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579047833768) (lf 114359276273686) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 6715425569931664982032) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 136351522422836) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 8707538817509052563464) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582258228) (lf 936839987327336486) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11745353871) (lf 9150395795362336374814) (lf 11745353871) (lf 11745353871)) (node (lf 66524279136297) (lf 9298276015816687157320) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 114358605185036) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 936857579513495608) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 8855256902879259574312) (lf 100615985488019) (lf 100615985488019)) (node (lf 17248559295) (lf 85221546852364) (lf 17248559295) (lf 17248559295)) (node (lf 7047274535) (lf 7305658332095684329492) (lf 7047274535) (lf 7047274535)) (lf 3375389)) (node (node (lf 100617059377319) (lf 8855392013067104190508) (lf 100617059377319) (lf 100617059377319)) (node (lf 936859236700815496) (lf 16846258284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091627) (lf 8707754997987748134934) (lf 139104396091627) (lf 139104396091627)) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 109962840309806) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040681615) (lf 17181925432) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 107763145932836) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490069641) (lf 9298059812248247402512) (lf 13490069641) (lf 13490069641)) (node (lf 1089971177462849682) (lf 131953610063926) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804653068487) (lf 130851011411976) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618513076) (lf 1153051258119880742) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 936828446616682632) (lf 138549069316126) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466539) (lf 9150548947436481200212) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 82472901722126) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686305) (lf 8560181070686570725444) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1288063580368977934) (lf 136350717116456) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1468229559387750471) (lf 1130537656821645332) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 66528037642281) (lf 1153030366190682132) (lf 66528037642281) (lf 66528037642281)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 6641539514444890226704) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 9297978767246163886132) (lf 7181033515) (lf 7181033515)) (node (lf 1513271053890756680) (lf 1130534361642156102) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363537) (lf 7305793448880598712356) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3020005381) (lf 9298167898639304491024) (lf 3020005381) (lf 3020005381)) (node (lf 1098981675319574692) (lf 7896161332227578953792) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120868937) (lf 8560226073697495678984) (lf 8120868937) (lf 8120868937)) (node (lf 1117028513516011702) (lf 17181474884) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 5704687637) (lf 7084324435803647606824) (lf 5704687637) (lf 5704687637)) (node (lf 1024061) (lf 136355548954736) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 1153035867104346182) (lf 3293443) (lf 3293443))) (node (node (lf 123158188507280) (lf 6641611587432091074604) (lf 123158188507280) (lf 123158188507280)) (node (lf 4899528773) (lf 891802896575283236) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 9076536757075279380502) (lf 132506789388457) (lf 132506789388457)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 9297915697060171284496) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 123157382692916) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 630578718380752904) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 1153055656032239652) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961448974183116652550) (lf 92369580261406) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802505322647) (lf 138551887888456) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827027) (lf 6125057699778824273932) (lf 1827027) (lf 1827027)) (node (lf 141303956300021) (lf 134155988795496) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10256777044239291965458) (lf 7379508369780556333096) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953575583) (lf 1044920334828765192) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 7231799298206673846292) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 1153055658985029712) (lf 3244303) (lf 3244303))) (node (node (lf 810742502202318980) (lf 105564659515436) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028745) (lf 1130537658029604902) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 135249997512726) (lf 16040960235) (lf 16040960235)) (lf 3211601))) (node (node (node (lf 40134926016521) (lf 9297969740255699828752) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458746023) (lf 7896071254737473241142) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470204565) (lf 8707601867903835865096) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 7674728331454972461094) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44531361898509) (lf 7379517371482252951582) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511056563710617616424) (lf 136353669906516) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1024093) (lf 134149814779916) (lf 1024093) (lf 1024093)) (node (lf 68727329366077) (lf 140750776483896) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7896026205551422750854) (lf 7822284270745919422504) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1459221260487163973) (lf 10403037198) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 7986798663) (lf 9932570644) (lf 7986798663) (lf 7986798663)) (lf 3359007)) (node (node (lf 127005875314855) (lf 9150666019036560490540) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249731208) (lf 16846323828) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823917) (lf 8560226081394077073430) (lf 132507057823917) (lf 132507057823917)) (lf 3539297)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 116559910174766) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040845455) (lf 1044942876092203076) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1006739467) (lf 131951059927056) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 882780298319167496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040562678857908) (lf 13959299128) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5570224147) (lf 9298113863140357341214) (lf 5570224147) (lf 5570224147)) (node (lf 2056363) (lf 9150666041026793046100) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 738668407972724750) (lf 17248821457) (lf 17248821457)) (node (lf 1157563659344281824) (lf 9002947964452679057476) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10671546511) (lf 8855392010868080934952) (lf 10671546511) (lf 10671546511)) (node (lf 1468229559387742214) (lf 1130494776001740822) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 108807456308923179341512744) (lf 8707908119275567382548) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 7822131135164449013776) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 7896071253637961613364) (lf 15772000427) (lf 15772000427)) (node (lf 16174948553) (lf 1044949473161969744) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 9076680879959936892964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 774698310208405636) (lf 9298275985030361579536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319459988) (lf 116561118134336) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549304248956272724) (lf 1153035862943596552) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2039929) (lf 130855172161606) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 9297933724652820332584) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 1130484879457419272) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 17181032462) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 1153051260267364422) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418941878276) (lf 7084360466799689891884) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 44535120453641) (lf 140748495478820) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 7305658333195195957270) (lf 136905372803273) (lf 136905372803273)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 7379472327789397770256) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 1474612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089988771796639890) (lf 78074452492296) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329415221) (lf 114360350015526) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96216999387271) (lf 7822194193255813709854) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107989974220161174) (lf 9298113886230101524552) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 8560027917512914272268) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284712) (lf 135255768875116) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 8264952085320225423400) (lf 12282159251) (lf 12282159251)) (node (lf 864796144030826654) (lf 1130537656016338952) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 9076897090125446414440) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682631049348) (lf 109962706092076) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035271) (lf 16845930564) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1044917583901818902) (lf 16040943787) (lf 16040943787)) (lf 3277145))) (node (node (node (lf 9740205152082650513412) (lf 8855256889685120040976) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 9298023804341949300790) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098995421161226388) (lf 7231871349203642138632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706483601589) (lf 7674737338654227218470) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250851340) (lf 105563719991326) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11511308769138242388008) (lf 138552827412566) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 138553499295956) (lf 7674728317161321299980) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304224719069) (lf 1107999865461932088) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220745) (lf 105564391079976) (lf 1220745) (lf 1220745)) (node (lf 1459221260487139332) (lf 140747891392526) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 127005338427527) (lf 138550008840236) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663115) (lf 2097403) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167084) (lf 9003056025554968707094) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p35314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f3607d804b179a3ae45e680490096345472e5019807e00527e0c2ab05620c8a68acbcd1a2a0b04079804b008a3f04699900f808608242c6819f01e2103c005801302ee126c2298ead0a5a0e427e0cbcd009601147e08d32979f0a745e74fc180962f345f18be11a2a3ab413c827504de067c160807300ea03cc0218407081e03a46968177024a049c745c32309d2146c0db8e8986e23b1273fc1390ec21e72696ce9d02f235ec75f8be317c2010c0b08015007e386414e8bcf1d760f942aa8d2d09d2114c1c44d2d87ca401c31f8ec4979f00042b486d30a863f025e6cd15058203ec039807501e601240228071008639fc7ef900f1cee2f346968bcf033e03c420a841b02f2002c0098d711cde05dc242849909260e8474584e90d963a241c7855f0aaa158c372822d1311403e160900e9cff39fc804c0fb0092402472f50178aaa0e2280ac55b071140362ad83909d1311842398fb505423a22804c049008a403273fcd1501f601cc03a80f3008a01c40bc8e7f1a6a0b04021858f040e3abc6be8e9f20123b1c1ed855504460ec470d848509320a7476786cb1f6a11841c44fb5800a00047da476190461d82804c2791d962f945f38e9f04ea09bc0cf82c10086163c103826b0b26202e3698569046200fc20a841b01d200540928127064613a48048ec90a7a187c2ea85a10c161fec410880aa01300fc2b182590722077c27c8819867206da39cc739103139fe68a80f31cfd400e2018409092613a27e0c5a103863ebe80887fc9cff0b04021858f040e0114038840d1a622de45bb83d90762100c204849309d2146c2278df3046218fc69f4df38ac600fc1c64df18fd61f0a68acfc1058203ec02380490096010c68a8df11bd63f7c6e04df181f601cc03a80490096010c0bc8df11cfe3bbc10485890b063ccc8048f2e9be303ec03a80f3009201140218fdf1a5a35c4737819f01e2004c0bb848509323eec3658e8a9a2b3f04160807300ea011c024804b0086400c68a8dbf041216342c485831be637c46f68faf1bb534561608fc12006011c024804500863f7c2068d14a00701cc03a817920053eee2348fba9f6b04e47da84c0a0271f74808c8230ef93ebe3648faea007012402580450086403c6998e5d1af63a74208820908d23afc2c190031d75403e7ef900d881a34aa805c64f0d713fbe09083229f833f041608feea0131b4c7d750078a36113a055c18701553fbe07d8047009601147f780fb00e601d4025804502f23f6c80380ef1a6634ec8004fdb8092012c0228043000a000469a8eb91cbe35f474f841d0b1e11a4765820720063b1c1118fdb1c35401e0bc807300ea01240258045008600140009007200234cc72e8e9d1af610442348ebf20063aec2c18207044638647edc54f053a3f6c1be5003800215042b486d32005400603a8049008a010c2068d2b1a5e34442c784690762121424c90011a79401e079843d036d34ee000840d08160f7c6978d111a6e34ec36984690a8215a480150058a82400e2d08fad06f940063658fba9fff114c0bb4ffd8ffe3fd640787de9f930a8453247779f921dda7f8c5870b1e09f27e0cfc101f603cc05681ab016a0114025804703660d541ba82c1009201c40218ff5067608ec12f8ffd04760cec12f81b306aa3fc47f6844f1cba0fcc1118ff89feb23747fa89e49ffb2f9c5f28d351d72373c72f832301d2163c09282071ff7072400a4fed881a3fb27fcc2070b06163c1f94ff7802605da7f3cfe70eed3fd60cb84f10a061d1a7f9c2231c353fc61aa833b1f3618f41b947478eee1d1c3f685129fdf373c68bcdcd081a345a7f6c40b05013fae2c682069f830d247e08ab49fd303bc1404fe790661fb27f2c13d028600527e0c34f1f813f8e5f2840d17c13f8611d82809f973f2c2894fdf8b1e08227eec7bd10461e727d7c5691f5d3f6e09c87c10ec7203c3b148079036201a7ecc64f0d293f5e7db84bc9f6b3ed43b04fd58dda1c327e9c001098a3edc1bc4fd190461ef27e7c58f040d3f3639587ee8f2320a43c84fcb904e1fba7e4c83310493f1e000854f06f63f160e18fc38f861fac3c04fc1835624627dfc33b1f353ef62e283f69f7700041bc8fb989823ede3de8fb590461f727d9c1ab15693ec62e286e69f5f00042a0837b0b423eb63de88230ff93eae237845e9057198c19886f88f2f1e5c40f882a9f5308ec13e4fa78afe171a7d2c1cb04c13e8e2a986970a6a171a2e8c52d0d69173e2e7852d0ba13e863a0882e9f3f02b42f28f9a9023161435a473f8e7e20427c8c3331f213e76413878d865e1e327cdc23b04c93e663c188210f753e5e184827c9f0b1bac7c2478d8dd613dc33186f88ee31ebc395c8290ee10d967c4836484731cac3c682389f2b071c19f825e8f2b20a43ca4f93825a197423e4f9189ee17a437d4f8f85163e3611d833f06453e2e27b818c9f13209c3d74f8786960d245034f8589ee1be27c1c55f071d3e063bd87f990421e0a3dbc3650e871d0c3db452b8e561fe42954f7f88a611f2413c829104d3df61a683691ef706747bcc7ad1eef20cc3bb4f75867e09827b9c34b0ee70cac1b480b50eb31ed40c787418e821dca07fc0b5031e03fc1b6c77110521d621b5c9e9016a2282180c36d06020daa7b8c4f1065606327b7c503069a066a7b6c5e3063a13a27b5c3fd0841) (ReplayFast.packedGroup 6 0x203c25147c7a07a42b43e350d38ae60e6a868c0350181433e41187bd212943360258576859f0b3c16a8322a197148c81247c387b6172a335c01f08ce425433587398e721f0a864c58107b615542e6503f800605622bcc049010715e481f40818102000404150c787b6171a862c01f06f9430e84b85fca1831cac3bc50bf84860c8a815d02b0f7942f600f9094a17715ec0f550b98af607ac1ce90b78582121435c45778aee122c1ce50b5807a0602859c55f0719200e401878aa1630b0c36782a10f0641da857c56f05861b4c83b9029214542b6410874900fd42ae3f58788a153416c3dd50a78b0a2044852c5370c35428e29e85a0a143426c2d0509f8b4242761cd909ba0161fea84cc5ff212f14dc34a50958a96119c1be50938ea21eac3e8839a89471f341cc44a18942135c251509188a6127a847c64f0abe14e2846c46906f9422e8408158a113007c03f5087806a4112842c2c920ed200e3d588030b39420e1ce815521030afc3e6507fa0da012c400807f0e9f1fac3a7507d8b160b8e03083b085c30b8418782e2a0f71a541478602a0f30b1410a81eb2052168a3abc81b0ead41de2b7805303d541d608d82c303d60564839c787057f203c3b44147839a051c15dc2bf060e0aea7e7c50b0742126a4dfc06d1f9d1a7e0b3850d093d1a661f285550b8d181e3038a45066a26fa303c32d064e0ca44e246038d3e14c434c452f8c0e14bc301479390261e4a838c6630cca2af2837c429084202a4078506d8ada1682835c56303bd41a623884e8a0cf193c34b50658c9e157c34b506186b60d74104505f86b20b6a82bd05720be4182831c52d0a5e186a830d0571df1417e3688f48a0bb1eac401505b90421f1c1cd5059804609340e050578da61b3477e50558c9e2042829c0a101e1414605080c28d771bb439146b78d6e14d435d504f9d923b2c30f8ec6a09b1634104504b86aa3f8240fc4f907211e6640f8798a0930984134823d0181411e35a86b305b21272822c0a10181410e0c380c09db3115432d481590462052745ce8b1db1410611e8014a04b012c812503f858a07aa81ec57b07353c3e36686d31e1d40ee02b839ca0731dfc40bc80f102d40de1458322a06b162429c50338ff21d22818c509084540be02d8fda90e740bc43b866110e540be3318665115940b603e877d8efa40ae411874aa0531fe43fd5027a0161f52812c39b204701f4810c7c710421d2280fc23b04f54076608829d172d406e29c86ef0caa13a2807c57d0b9120767e181c48e7b1cf440e500b90421f1a804c2c512cd40163779004a00f15041e4837aa00b19442745001853a150c01381c29fe715041e585a09fbb014c16181e90f070bec3c188210f353f6e11d80a701e13f4e348870a8193059c28681a6818b031400580c890170d2c4054fc78d1a19ec29c4fbb8a260da43f987f50f693eae37684fd0d061c3a77fc46b03191c36376870b0e1a193c2ac85388e5f00f41c5472d800e1cbc3964075893201d276ccea10d963b62745c6d30d8e3aa272ec5570446172a1b8c543038101ce03980fb008e0dc46e74d1585be127c145845302910dc668a807381f6012c1b88eb906e2012402580731cb93a26237847309d134ce28881b69a5b1d1c0cc407386e2012c02280731a6501d616c900a80e7012c1b88be317c201cc02180f3033e09bc69682d3059a01d41914d2d881e101c5f18be1008603cc0cf826f02ee004c092812701e209d4745407581e63a2477f81b680e734b435f837100e601d4025804302f205b46bd8e9d0da61b4475d8ec51d82160c31f8553040e171c11183e51c323ab414e8fc684df029c13780f09dff147c7624d2d890a0dc4039807501e6012c0bc816d1af63eec756900f04f2101c20780e91a5939fe00090049a7b0a4c1914d3b8d161b92698c3df179f16041d84bcd85160b721b8c3712011202e19683688f3f1e7c77c86c71dfd1e7e36986cb1e951cd6808879c86e334c42c78bcd01f601cc03a80451a6a34ec757880b05b20b4c1668ecf1d3e2f945f3804302f205b40af8d7d07621b2c20a841d08360f6c7658ec70ae22f3c70d8563007e406405383231a7a0dc430e86430b4609643ff81df0e6a0a643cf82fa86e32f945f38ed106e21c94390851d0dca13a43288faa9a7b0d041a181de901734c407d8d3b1d5e011469a858f179a01cc03a80f300e2010c7ef820704f209bc13a81791afa3a7c40583db04460ec470d848509320a7476786cb15063ed42358ed10dba3b32405ce9f1d9609ac0cf8be517ce202c76347df8e6a1f7c2604d3b81f634c42c78bcd00e601d403880431a7a3f7c10282d91d9e3a7c1ba858f008605e40b68d7d07621b2c1fb8d3b1fe534f607d80451a6234d40cf8be517ce163c5e6807300ea03cc038826f04ea34f416c81ef059a3a7c767832306ea010c0bc816d1afa0ec423486cb07ee34ec70d85571cfe0a640ec833b036e14447e94e7f800a000473f82fa9a7b34c407d807300ea05e47ed4d3b8a9e0004234829d06fa3f7417d4d318b1e2f34039807501e601140388043081a2de45bb8d3b1a620f641d88403081212642498d3d09d2401c6f9816d1a5e259c36582310b822a0a69dc04500ea01cc2c7804320020ec40bc8d3aa0030e840bc90009a2f203c3cf4bcd81f62f340238dcf1a2b011c02580451a2d)) (q (ReplayFast.packedGroup 6 0xafc86c47f3858642ac7218d650da61fcc722915a9b5f36bc6a78db11b4e1b4c10a856f207a44f48058dad0ff6451c8518db29a4f0b0c8554ce180c241a45e7881b005a043c115809a99b702940604cd79c52358471691192279281e503815114312a0670d8a811a4d2b4631985c695032a045684cd5844a017c04d4cd18afe1b648694ad1a2d2386a540c81b005a01848b84967852204aa3abd0b91c291cc63ab8730903742bc0be8e1b1a4e206c6898a8115a2348a40dc17f103645b470d90af1a4e05f47e990f108f605fc8b68cd112ce2b462468ad092cf38dc4b38d6499a336b46a7896788d22b3a40dce1b02fa42bc40d842512ce03dc66c49679a4e259c026817f1c3212344488095010a33442c482070582337a4b3ccd51b6236bc6d6856d00a2009485490069037386c8578d2702fa018483e906902fe0b8440d804d1b6e259c07b8cdd19b6338483f8cd69b6f393c70582c922e5259e4b38e291ac238cc7028541059236da4b3c9671c0e35747088541058e36de24790e492cf0b0c10a90f712cd206e6d88dab1b5a36dc6d38541009e206a83fc5411035349e83f8061179e4582540cd1300c241f48348d271a360b2424782e1150145ce2478a80a26308942e550afa2e600cc0bf8fd321e216961c6838b0abe11f22d1c5a50a46168a66fc48d07321f3415f90d91abd33460bf8cd101ee226404a8cdf1b4e382c70290af2261337e028903d0fa21e2c6d48e1522463872668ccd519be335c6688cdb22ef0854161848d20e545d623b8f8291ef233447b82ef121145ce030803322e30ec4296838ca233446471986c71c5945be5728151150520a63648828a2db01845e7516b82fe11f28b4c3bd1c31459e2aa838c976f2edc5dc84e8a2cb36ac1648e32a2c70b0c1628db6a1f343e41bd516187a20f1c71c4e45a28e39128afc3ff084d45762a0859ea2a3161c1d850aba07a42ac85d514b8dd2193c373513b8ab60e3288cc6cb0da6393a878c4d709be108a870c3ff0029433616086bca1733874857c2151c05420e2c48204a0ff0f1c1de8e369fa713347e950798ec6001a834c58f0761411e369913c9fa713442114f9180ae42e277fc4f11dfd3db62c6904690670f748a8482b80aa420a335c3cd0cd520a62b7907890430f1483f40ff866603fa40dc56f2275204e2c29068901f012440747f580ae43c23f9c215215d1fae3788f6c8fd30f0488c47e780a643823f2c6ed1fa51f863758f908fb31bac41546f98dd61be237dc6eb0df51ee61e5914a8eeb1ee43ba475d8f721d72399c7f50e651eae3fa87f28e771eac39d47a38f561e8a3a8c7ab0ea11cde3f587368fa71fac3f047cf8fd61f3a3b5c7eb0ed51d6e409875a860720a4181474590661d1202cc83300b11e9e40d87d887f720841fd472990421ca2265c7e909951d163f284ca8e671f9c26543fb8fa60fea181c7a7060501663a28058800f1ccc00347318e62001a394c729000d1cde39b80068e771cec00350998dfa156484c50bb80ae42ea82cc3c321993b663778ed88a93152482c503d80ae40f2064c1830191400610d90009cbb160c72e426f80ca09ba095c1850255196e377865a8bc71bc42f1470b8dda1c2a384c6ed0e111c1e3768706834f060c0d3470f8dda1c3a7c2c3371f0944e60349138a20f162c8834fdf80da3f7a8adce091c6e15bc89e50a18ada42841cb515988a6126a8abc15d002944f61e5913ca2ab1c9c3418724a05315bc81481ea84d30ffc274426384c60c24134515389a2109a8a8c0332165453e30a8642a0ef187c2cd47a989960c0c3d487e6a0e7014c86c907320ed44d61e59134a29b15041e590e4a29700a489a51498bae17f28a3c55b21b53e3e1ac8f8e8f531fd43d4478b8f561e2a891c21522454516267849aa287161435951418bae3daa89fc5d70a7144f60148ff31f5a44d2858c215216144ee10a86c9010640a681485a0a2730b647f551378e5a1f223b6c76d02b144d62a0908ca2671dc41b15131891a2612897d00509d244b6093845ea257004c0a45129824613a2834d0a50d6511d623a9068a24f09b40f45125882613a2891c56f21bd44861a08322a23f03d403e511d80d20b64826511b8ada0e6a88cc53f0d9a41b288bc01b00fd44560748014a227029427451118ada4272887c5d909d144362ac85d70dfa17f282ed05d0ea1442e815807ea1ab125c86a5109883613a2883c06b09320ec283ac05320e9441601e838c88531554019838c884b109426c8428901f084c162878301051d5641087548f4b20cc3d283028ed31da4407874ca20716ec29c50c78b02431a880c11b21ff11a40148138a1fb142429050d38c9e1aca3e5c7cb21a543c624690f0a1f7175c3168600a1f3148c1cd47c780361f1a878c2130af643c416190baa1ef025443d44838d5a0b8223fc47f099e120a411c057104543d608d846902b213043b6c76d0f561f8a879c6ad094143c6855839c8f97035c3ab87caa1df15fc2e450ed89be136424d50eb862e09ea874c5530b99439e246839ca1cb00a4234811b06fa05643dd876590421d92871c0350291438629190df858607aa86ec4df0935436e01c838c8c1709ac30548238aee42ac04147bd8f7a11a441187dd0989436608d8158a15742ac3e750d7808e01fa863c555218d435624884e8a15b142c27444a38ed2) (ReplayFast.packedGroup 6 0x9948f4c25f23cf15740ee51e5838e0ada8f1c453093947861d58538a3bf197415c51dd80ca00528edc3ad02d612823cbc5f91fa90a9e3cb82a6a3b30c5c13051d788a611e28eac31104c1474e3308f84a3a315840ec51cf84be473611f85fca39711f48e4c4791b7f00f489d4c818ab21a5c29b85fc98db07bc13d4c6b9b7e31b402b805518d531b66df8c8100a631b26dfc0470092012c6df502180920f0c2bd807f20420e727dcc46900523ee41be51c78aae471601881daa2db0f8c8b647c38aaa1f0a8e1d199053e1cd28dfc553237d470601591991f864252890c69b0d2a0a2c890412182420a5a841c065210501ce039807ea37f15f431986dd0b9144d631a85caa217442c84a502b8036445c815913499c311b46704fc18016029c7e081dc9a47019469151bd8ade1b4c7f951058aaa4412846c01b079a42328ddc03703b546e63d68368837f0a740df51a18ac646823bec77d038546de19191b58ca60a5a8d9c563007e456a8d8c74f00f146be01d8561056607728d6c039071546ae2b1803f072146a600c9024a34f091c19151a58bbe091a88fc019008a447a039c0730101468e1ec8df2a34300fc1c750f5a1ea070a8cfc3d921b5416e82d877aa33b15541f290daa2eb00f48ba5161844645828c4c5552311442620a9108a3330a7c8cc519b8aa61b742e350338aea006407a9032a33315340e1519787760e6a8cac54f06f5464e2b9801901f640928c8c1450571463e2c085caa31b0a2c16f47358e6a0bea87ad0f50271462e2ba804901f240ce136807d206607a28c4c3db0719461e2c78204a30b15cc025801901f6460e1cd8753a04201ea05cc7290ea602e286fc05321bd46062b081dca2ff0a2c1ac82dea2fb133424f517b867e3e6a8bcc1451efd45de0b0812aa2e7155c0ed517188a642b27e2c02b0a9e423414e8fc4a2d312341de839c95a315f456851618b06155c8adc207040a07747c781daa29b158c0ee51438622099289bc03307ce026a891c56303b544663f9848d0fbf1f7c3e650f98236027c01091370fe543de03083e3013543d63b1877ea1cf012410b9116916b163c0728204916322c445a84a71155420e13c85890411348e13c908299bf117432b812a9503382c1cb47f380aa439a0f5cd1d03d6348c112805f0b06081c16087f3076605fc0be8a8100a2337c6d450b986a60dca3eac02508761f5c3ea8fd1201643e2691cd2300a2386c1c987f307660fb40198e1d15c615b41cd87cd20163fd43fd8dab1c3e156c1c8846102fa13042468da8a15f188c71050a985160ad26b0c58d0409348e70c81eb1ac226fc2c782c10fe60f746918e1c9c67090c29c4d239c6605fc3f983b31c3605f4691509f89ae137c2134d239c2e38546d48d5f0a8201343dc914d0f823f442478a190ec61ff471391010542388c6918cd70b3615a47105081a0c238fa719c6d30d9a38ca83fc68b0d120e42813c4dd09ce108a7d6c4770721393e2b68541213d391629985fc9c7f143c0d34e398bbe028c1234e338d7e44648698e3095c71b4c70a482b9f5a166a0f5c1eb1a3910e636d8e2683d7380c3f983b302fa2b8c70d8da902fe07ac1f483e3012e40f470b87c90f9a3fd42468d5f105610e47194ae38fe6386c0be817f03d62a061f18e1883d70ecc3ab81eb1b522b8c70141eb9c061d5c0f58e391c3907ae02783b31c320f7454081eb1c3938f62be85510c5a172221cce1b087212bc25a88a71fa643c423d482b8af6013c08d80290e5a03344154e39a2321afc36986cd1c5638c42c590d29c6711a42604439a07a409c21c4e2f9fa200a423483789c23154c2bf86d90b91382e7fa87cc9ad315dc2458d689c0b3f4c87e4daf8e563dc26d5c53d0c4a166a6b4c7cd1fea130a68fc05322451ef63de87b89503347c71c8e4f1b622a046b382c921e9347e2b78d1f0a8244f48148d4f059235a268fcdad1c7e358c164848f20e507ae2b78d1f0ff61fe40bf856f03d6448c6d6913d1a9d358604c87f29a4b13e423d4d238c4638847128e2319ae389a0a7c14f0e59347e2d085a30a7e15043118e3d1c76390466bc64f0dae450a0f5ce2d0ade38a46b08cd70f7244f42c587bb0d7e1b343fc8e3103d6193c16086b89a3704fc0954d138a7e1b3c2d04d0f804a401a670c54b06f92b8e6938e149503123c7274a19891e3892503c50f06b6069a40dc73101ad1fce6708a81103600b40be87f3140e344c691848d00aa05fc0878d0f19aa347c68d82c30af64364840839c940f1fcc6708a81103600b40be817f021e335470c8da900a212341cc87cd057e38547018d5f058643623f9cce11502206c016817d1c361fcc02f8a071a263494691856d091a01541ce87cd20163fd43fd8a19021e026c4488d1f041610d436985a29433130c3698d1e940f1fcc02f8ce11502206c016817d1c36043c04d820b1c3236a4028848d11220e643e6900b1c3a38547fa87fb0da6168c21a84c28fe73384540881b02fa05fc08787f31a26343c68f8d251a3645dc69147f39c3610943f98dab1c5635847168e05207a15ec246811b0f9222444158fd101a21ee450c8e290c2a451c57186251c5d1fce6d7804d0fe638247058d5d091a15b408d86d3073222443e682bf1fea436426182c1086a2b8c41580d10c2a281a3f9c04d05861fcc10a8e431ace40f42468db78f9a))) (q (q (ReplayFast.packedGroup 6 0x49d67bc8366a4e72fa41e28be0a30f01b48c352718f261eca937c183036d49b60708116a4d70efc8c95079a0f204e23fac3c30fe930c62bd839e941b023c18e84dd0626138c5b58c3116ee03d45a3805d00be01845d0827b17c2127424688f997822e84189831903062f6416d82c311f203445064c3180b6019c0328063168e2f845e08ba107861fd45ec4c1998320f2c6184c1998320f0460f4c31876e30c2933c55b00660f9c1c6526582da498e35682dea49700c400a513f863a0c4c0c3818301e2107413e513181ca045a87dd107030142360b6818096cf007400c8b66a04700ec92549b98096408c82c4073803201ca2e9c04b0739151e2eb9034811f151c5b5808f17d22f644dc8b470032087c1eb80730e961d3c7e8901110021b4c2e98bdd0a8242547f9894b17ea159c2b48bf90ab2193c89f8bf08ba706140c385d3002926e60478be917b2151c4dc925d006600c40178bdd17622e1c10d8fc493730f2c4dc83b3079638be89d8bdc937300cc5ee494b8ad61b1c2d047538a82150c5ee803f1761174e01f803d176240045c3408f830a061c04780148ae3012c10c807e8217084c03f408f8a8e2dac18e8313002e43ec5ee810b0416023c5a383cd0ae2174c2be85830b0215fc5e0827d17c22fe402492630ea641622e9cb4717ba0f3431d855106160c4c0c185cb0b920f7c2e98be10bae012c5f885730cd601ec079843d073606dc3e48fd106e642f436e8bf48cd70f343a587491fa2402c85e905917ea1b645fc4571a1f62f740478b47079a042c10580170a8e15444a585710c5a175c71e85d38a7217f435f864b0de619d45fa854b0cd515c65ee85510632138c5f8908d0b922ff436e86db17ea196c5fc854b212a193429c85710f76174c295494b89ce13742be85810841023e2a390fb0216082c047486b8a661812047cbdd006200bc5c3830b063a097c5b584d509c611a423d886b17ca0f1c9338acf016a023c44d486b8aa21374271863b07d6172c2c0857f17c22fe424d83b709162b6a085c5470aa20c74185810b0c5a175c4358b470062097c300486b8216151c2a885d70c5a43ec435457780960f343a587491fa2402c85e857717ea193c5fc486b80e22f745b584d509c6252c3008b87008211ec0e48469131d042e87d8bdd002e2dac0858b47079a21ac4a5c3cd002e00ec5d891950f8a1d44039486b970e01cc717874a821743ec5ee85470aa22dac18e830b09aa138c018802f04be2e1c23d846924ca18ec1f5810b0b0644c2085cbf1063a0c4c5e0827d02162ddc136894b1372023405a886aa4cb43ec5ee802f170e11a427184d508f600c45b58be5131e2ec45c3831d06160c4c18c818703060234112827d17b20ad4078829d16ee03dc43850fb8a8e2dac18e830b007e00cc12f8bb1168e22d487d5263830e060c07980f501e22dda8d8c2c512a543ee0198b47002e43ec8d885830b0215fc5e08be117f2122c81050fb80662d1c2a883b307ca0f6c5f28be1230a43ec5f851b180662d1c01e803f1762135427191b10c761a6480b852f0d0611f28d8c01717ca03ec1e980810e9640445fe863923362fd48cc8bd8a11b18e45fe4547a4ba2fb45b5854717ba00cc5a3803f1762005c18e8313211a0f0c1e983d717c22f945f4840d0b023fb45bb804501ea46c4105820f040a2f02846c033168e00fc5d88017116a498c2a448b584322f622a3cb6b17da497400b84d509c60dd42a39265049a2ec4018803b168e2e1c23d83cd211a11a43e28751016a01cc03d889b0416012c024804517c22f0445a8b76a4cb4974185831d04ca49ac01d8b8706ea13542719264a4d72dac5f6925d002e0c2c18e826524ce2d1c5d8854717b208642a487811be20f341bd5267976200bc5c39267053a2f62933c30b0632499a934c3b30101499e15a89c0a4cb11ec23489e0a36315248d88780a4c71e043a78072985b0f0c1e98c2c8217061c0c1810aa4c3160c102525f869a0d9a92ec18524b7061c00a410b821603c23f2c4fd06821f923efc48b0fbe15da92cc58f00da46ca92bc1ef045d49560a28180912b12cc25a8894a4a7156c2ac8478a4a314343568175093d1e663cc87b0a49f1bc42ee84e8a49b114c23d524b856648d2924c2410501491e2fa85ef0a71491633e868f0a71490e29a852d0d354906278923c9f9b13c491e8fcd0a251d763ae87f6a47f137c26c849ea47b0ccc05a818ea4773a6c1e68c8aa47303841d68424a46f14b429986050c85484e04a9212a3df0c2418281f123dd383663b8e4b042e383291ac56103bd0a0e0f8822884ff0a0c188827ea467142c918c161093d48be0728615050148b62c68202a45713bc3ec522988b604aa913c33d1fa94896267849ea44701941005221937e109290fd10720d20b7290ec13b2437050400a521987fe02aa90bc55d03b5477e09691dea14b14d485241d98aba076290ac1d90ac2157438742a78cd20a9a909c5c104614846389920f8d0a1c2a906c3ff01ba02aa905c1fb20bd48262fb85f10a71474e41891d290270b6c16e816d1025481e19886690df148160e3828d0569480605e9200a407071c15a5201817600528ffc1c7045147f614582b8a3f73e2437d51f989f61c2a8fbc14508f90a9e19882a70df147d62c48202a3e7115c09551f1841e39828f7c0df04f547b641386f8a3d7) (ReplayFast.packedGroup 6 0x69a7f1c68b08f93f2e1468c049f5b05d45034f97813e008483c4f919f2e0dca636c35918d938be26684d719c31a2c8fb4c2d82ca0d6c16d4c198d0a1c22604c317060e071c1304c0584fa0a0405091dc97fb0cfc8ec82b697eb0cfc0e391d923c92fc627b818e97cb063c5f0c77510621bea5eec4430a412f66032904c97831d1c0ce4ba5806e096c0ef4ba18ab2151a5c3c01f0a8215b403f88210e961d247e8900b06fa12ac2e94b77820e421a5bac541217a1b344154b6f87c24a0a5b5c03d1f5926e629e907691230f8c214466b80be16348d94195830a061c0ca45778ab2430a1eac2a303850dc6161902883d31a0c385408180c605da021c043168e2e9494580812086023a040c08917da13742718371011e2834030805d093a02045f48be1174207a4246889083d3306493383d117c902061b8808f00c22fb4040806103d10dc6945904283eb05f424f41c18056153c0e041e989ce137402d842a829f019c89f40818aa20c7418985d70c5a15f42e5861b010210440f8827a8103139c26e83d50c35010e0f48be517da0dc40408be1029e010c43e81f5011e2dac8c98bf10afa2ff427384dd18020f56076842283eb2fb41b8808117c2053c025887d030e30b406390430492096c0798bb100fa1d2c80890cb038107a65f6837101022f840a7804b0086154443e81870c7607a45ee8b6f003e2f8402584dd09c6023c506807d13721d24335857717f21fe4805857f1f2217245e081f500d2127435c41e987ca44ea0a7c3b3077638ba040c37117da02041e983cd17ca30245ee408187aa019c5bb837124fe01ac5d08bc1009201c443e818303d228345b580810032027c819874b17e2102c08b83ad074a22440a7883a83d30f54189837124fe0c74033827b17820124021858117da21f4616807f0e921fe40f48bf10bae2d9e316861a87ab49741b8c009011e00e45ee83cd0012023c01a8b87006e2ec401c8bdd10fa3f145ec404397da0f5402183b3228e3012021c04317d1065601b801480870f540ca837100862fb45ee8be50ab6467a021c3d510fa2fb40c38b670012010c5b7d043018e03cc124825b16dd2d9e5b383d510fa2f04024925d006a40ac5c34b6fa05a2ec25b3c19507aa0dc45b3840b17c92d9e93f803700e20c741898b67050208c48c34b6787263f8a1b8c3d5032a2d9c1b88039006a21f45ee8b8716de2ddc022902a96df041c43e841d17e215a4311915d0ffa404481280c486e3065493f8b6707aa21f40c380c7208609240798b6f06e21e043a7807d009201140838b7496df2fb40c38b6e96cf0f546168bec832b0f545f68b670bae06523a9d09d1a25065643e8bed030e2f84025856d1f9630b403e874b0e9e3f448088801204a031c01c80350ea62f745c3859f20da0df4670861d0d7e11845fa90990329409643e8bed0492096c1b88bb0985b061c6164fcb8096061c0798fcb002e03027e5c0f3030e03040798fca96cf0f545b380f317c2012c82180171f9715b443e803717620314124905b06e12d9e1ea887d17da061c5b38c2d802e00745b7cbb104b6031a1eac3d517c2023c0218a0d10fa2fa41e2856d235215b41e2909324f62dba600c5d70c5e186a5b3d27317c22fa45f8856920490f561ea808f00da3004033800910fa2fb42058c0916ce2f02604c3d922752d9e5f88b67011e010c50681e90f121d3c03e8c0597d20f3c5ee41e98aea07a41368b769803023c033806d008621f41ea840b23462fc45ee8bc116ee2fa45b583cf20650f56189808f00ce0c74036827b00d621f45f68bc116ee2fa45b58ba117ca15bc00c83d52316447c5f8874b0e921d3c2eb85871fa21fe44008d0f210a2f745fc908f17ea14fc2cf861d0c3522d67e586fa90fb2fb445a887d168d22d645a8b8b97d2087c5ec48b584160c2c26a8551180222d42eb862d1c7a1b6c36c8b8a916b2fc443e820b116a23e45a3808f180a01b45f08c090766397431d8c2c981315cc43e820b116a23e45a38b6b0032023c0218a0d23053006600887d041622d447c8b47011e01a46024c01980221f45a38583180930061058551116a23e4047800903ba21f45a3831d06260c6427182df1802301403282030502175c29c86790cb530165e0821317b1300618c84e3116a082c47c808f001245cc2a8887d0b9217c429c865b235e060247cc03711f122d643e8b47116a2ec25e2c5330c012e2e38585fc95b7139c26e8d31084d23e62ae825b03b521f60be817f25124a2c5c5820b25162b6c5d28cd50136016c0308bc117421374271849d06320c4c16d831d058609ec5f08b77091a23e443e4adb97162b6c66a805f021e023a56dcbc515b62e960878085011d2e2e0c2818716f7022400a4adb974a014c5c584dd09c6026c02d806116f61274602848d0af62b6c933914718122dbc1de90f895b72e2c26a84e308f6300423483b715b54a26944928b801200b4047528997d24a245e0821517b14a2602f808f021e410a3d4c3ed0135065618584d50a5e18042ac870a8327064c0ca87a88fbf1b2c3ef528782264a1a87ac54d054643d2943c03920854a1618e830b030e0304062803704c14a0e0889281805a026a93fc185030e01b400a527d84c20312816c54f005640b40e0527b843e0202925c185030e492a03dc3b300f549e629e82170b3d49de27b83370df5)) (q (ReplayFast.packedGroup 6 0x158415c41a3834644ba9f6d2190029477e14591dea7d70adc2ae92b4a7d308ac118805f04114c860a09320a7cf02642e1822ea7cb04fc15c53e38b7e1ba29f0cf891f094f7e344867923254f762c586b4a7b7163435a52dba5b646a29ecc5c10c914f5e0bc82b4a7ab086c73040fd816a03f28d3c4e501520ff48d353d3887e4cba9e8c4cd08f54f3e27084d308f5318607d8c6086db0db4081531b86564c6a9e6d053001241129e1c9bf085547c69e18e1d23e2324a9e1d3c3042e087470153cb87564ec29bcc1b926f1482e02d805f04f505a60b4920aa79303d464553c78502151c13d51d5a3aa0dca9e2cc9d1cd2083c71353c398e6084463e53c1872246ac01c825ea77f0cfc0e89366a77b0cfc34785fb0e114eee2c185c8a7731c642fc8640a6df15fc9b786b49fd7128402f8feaa76f0cdc7c553b5874610929d9c4590d4a19e495b53b1a4124ebe9568538a75b1b7438f53ab82fa37629d4c17d09414e9e37786f10a714e9638f8372a747060415986e4a60f0cdc98353a185160b6a9cfcfdb06452f9619b84f717c94cf699e8c9c999b4b1471f4c5f98be333407d8d34a73b1334268842aa737438421553998c7e4e5e3198424a71b317c9c68d2e97172e2c5a3539596924e4e5ed821f17d54e4662f8c5501ee32429c7c4e508554e3610f8d36a71716ac29c538997b62f0c1098b48a70f3f6c8298264a70b052c9b55383980212829c0c3a126ff142c210537d862e097a9a4d34919112dfe285932696e72dfc5b180f516e54dee2c6806504094de609682b4a6ef15fc35a51d3866e3e2c3ba91d2a6eb016c04d800b01e14dce22f84e881fb2fc41b680fca6e311ac7cb536f8a6217229b6c2a906454dae0968180a6d339d464482191c254be619b92f8a6cf00b412f536580c63f6a9b1d2a30b0609f29b0c05f1ac14d7e02f8206a6bb1cac0c5535b876616829acc2310456017c826535788ce3bb29aac23b1fd14d4e1ae8f8ca2bb17dc8ae4fe986ba3fa29a8c6ad02ea0b7a9a7c31705694d36878849ca69748b47ef820100d212829a4cc7b0422330a9a3d0390ce10af618b82bca68b0cb437c4fe98c2a3fa29a1c22103014d062fc871118314cfe0bc9024a67b33e407a8d3ea67702b40c453398a1641a299bc68b25994cd63459333828a0aea8cac33f232a0ad2998c1c704c54cbe2df83f4a65b0e8c1f7532b8e1e4914994c24325594c9e952849ca64b0e841f753238a0a3df2990c1cd05754c7e0568266a63b050415a531b89ea063a98cc2bd262f37cc23f5315807211ea989c17703014c4698481b6a61f1714374525782fa495a986c3a108490ea60b583a909413f2e18783171f954c2e2e08640a613059c8125307904e1cac27b8bf10df602b42f2917aa5f3209c395833f09ee40cc5f886fb062e4be2982c6f1047e0c8a981c33f03a61a2415b5301865a4b3a97fc5bf0dc9455e0b19156a5fb016c04d52fb8bd208d412752f9815a179413252f782fe0aea97ac6890b661ba2979c1d325e31a2415d52c581d64b12977c1510a0a4bb61b192eb9ef2066a974c1c704554b9e1a8819ca22b03b488a52e5830a0a347c652e389ee0cdc96d818ca5c3107420883eca5bf07440a082baa5bb3a346fd82c31e01481e0688351240d4b6e7d08f84a3bb13648ee52d983a2411296bd0530012414296ac47505714b4e34a82b8a5a3059481252cf9ef20da293dc5c324f54b3615d908708fd4b2e0218a0d0bca4a12964c167036d4b1e19f83170552097a962c0e700294b0e2e286e4a5830c5c81952bf862e0c2415b52bd839e4aee04c8230a57304ec00a52b7851e196a95ac2b705724ace01d81daa5631cfc3d952af8df647968f28830a55b0ff42f152ab851a0052954d2a90edd2f8619a84f717c246a2954cf7703394a9e3958bf0a54b137c21052a384fa4a7414052a180720fda94fce3306454a760328206846708cc133529b87220fda94cc28f06454a5e14782bca52b465415e5293864608fc29c529180720e42947c6550a714a360568102a51703dc67c5289814e091a941c1d104c549ee0f78099045d49e622a8478a4e704b432e847ea467170c32152078a0a06728f2c74306d1477e1ad83229813071c60482b4a3bb08fc2f151858b8646128ecc151238f14140cd51bd828a11fa8d9c1cf046146a627b923ca3470a2c0b282dea33f1f8427b8fa12479465e27b86faa32b0c5c13346ab8d4e1aac29c51938c1a184429c518b887e191a8c2c0992307071c11851698a16109a8aec33f03a63f0611d82608c270e84250460f8c1e184c29c47d5830e3f021dac3b50fa93e461aa8f90970f0ee45c34b7587ae2dd2335c2210cd544fe2b79278821701240854571878615c23e5c0510f951ef61e587bc9c9f0ee472749b98ad226e21eac54d07a9448e0259196a23f116c91950f9842a46f2873c3d721cd06fe01381be877f0efc8c250cb806a336a861c05522d130661a08c1897e30cdc5f84b6f80c22dba85ec02b232930062c28c00a13b13cc90347c38b021f0a849c3cd21793c3e3638f0ea04b143c8124ba58aba2e925b5c55f16d5421e01f9122a10b089c8e3442987d210a2834c06d20d141ae01f906aa0ef37cc8a3825ea0b7147c2275033866e13dc3958827031a477c7c2502d8682051434882b8a05707bc82f502989ea48f2812c35d01de) (q (ReplayFast.packedGroup 6 0x550623d82b308f154fe1fb83810c093e1e005800901e12b9e1958f872a7e3eec2808ae6aa7f3e1c8f2553d828a11ea9f2c67f27c94a4e19f9292aa770514a9053f3a7e60adaa9cc4b909662bdaa9bc32b0eb31d641b45535a99247fc0635533a1ba1082a98c55d0ab254b400a813b05754a462ad9290aa5f181429b845e91f716045e791090b9a116c2ab952d002923d647a88fb11a60bb4464552d82820102998c33f2662071c7e093ccaa5751b48688180aa5303fc49c552780c200c404d4fe79fce066aa92d1ab057522c662f88b0aa4700c497e5521833e0602a8ec1412a39547e218884eaa3b04ec962551b8abe1a5294ac33f007200f494a551983a6154c5fe54e38656063a730d4e31cb2398410f8c7ca9c7538c64982151915538e10b82131d412b0ea718ac3096a2adaa8bc13b02824452a8ad1ab210a0fba15ed04904c6098401a82bcaa27059c24e551187de06040a08390aa1f018c03293a0aa1b170ca77d4ef0461542e2778916aa1313bc9a2550788622b5aa82d2ab0645540e7c48300aa0322c41d0888f912a22ac25c888e9163144445884af096a229aa7fd4e10a06144aa7ec8a1096a226aa7dc66f27fe41ec2ac85530c8553e629a852d0d2953de2688420a9eb018c02d8180a9e724b425a891ea3cb0cb48f29344a9e33b3c6488e5f1d8e3a7c364880ea9df46ac1fb54eda01a0fdaa75c503069a2f02551c5031ef92a865508abb09662a8a47dc2f505d623ea481d275033923d6465890305de23d250bc431142d2a8625c84b5154153a63a18300927324e449d84b71279539e27784ed15f1539649684b91215214e42984af10a9538e25784a71575538648794df896a2452a6ec4df085550ce15c864f25a74fbc96946778cee50caa6dc42709d21154a0354d98ee24fdaa2fc4fd28bd524e0dd8e26a32f13f47e3870a963b0cdc395882717e2465c056949294d707bc072827a94c3298458e8a6a94c3198c53054d784de0b3a6a5cd430da2352aa6ac06904114eae16193aa946b0c9c7be4979889e1092040c0110101257e51a896d12be0b944bc54d38c4a3b42092c2d1024953460169044a95f01dca57401180260044078528fa51e13a2a67c29706451a062fd86810e11533611582290132171aa65c29f053a360a092c125298d53260e680910451531e32b8296a98b156434e51a582be4692a61c68b232144ae89590d094c3198453041d9a3a2076438454c1867a07a2a5fc26d1cd152f609291b4a9771eb49fb54b98076097aa5bd4b10d3901be1d6806ea96b0c9c1b454b3865a1beaa58c6a508b2126aa57cc930782323aa56c6a50d524822a55c45b02560c6c27454a98b16406aa53c52d0aba4fa2a18c50b286245a23ccc3f3089d0b2e144834928321e6416554a5868619d438554a386860c8aa50c12709d1527e2af869aa93b072c115538b8b6e4e2aa4dc5c1045d52662ae85fca92f157c8904233837208caa4ac33b06e52c763328b1ca927179413154918ca61a5aa47cf9f0f5d523632c845b052d522e3398708a9130a4c16e5153899a454aa43c1ef06b23ea2a42c45d0cb5520e2b48b74a9030a5c32b86e482b71bbc14a832282af056c0028156a8ff0e841fa547d8c921044320547b8e5650ea7d0d43b1f424272a3cc1651c7d51de0e4809104611ede7c587b6a8eb104471f54738d5a1b9a0f4c4fd03d151c638a8372a8df1c741b9546d805a0302a35c52d0c3551a614882dea8cf02640c0424b84961e92a2cc22b28b208baa32c64f0d69518e19e9424a8c3160429c545f8d061c1aa2ec02d006a0602921c64f24861ad292bc5c5045d40ae92b902a9f170cdc7c551a5852240aa139c2732349516e0658c6ca8b300c491a473b825e04cc39d545783f609eaa2ac2cd04f5514e1488322a8a300dca27c55703b9513633b8ed8a89705fc09554498d5a05b424191870941511e01b81dca88b155c131544382da51062859090a87f143c848543d8d0e1ba2a1dc32f09ea04dc0c642a789ee04dc1535439a04a44e4a094f9f866e13dc39588271f3d47661a791d8a86f14b434b4f9f97e23e7c37d5403801e002406053e186ba500a8a6c03f22993e2e39588271f160a847c24a79837638d2520c5530d2d0d8e19693e106c528d65208a3505e229e2520c2e705d62902a1ac2f11d5550ce34385388ce709941308037230119be01b80350569149633985250cdd350667d8ca101ea3502194c329049d4f2667593c91a5d50c621583a1089d50be2ec842aa85b0d049f5870ea85700f415a542986824914a13c2b900760ada98ec1cd263950961aa8372a8470d0434884fd0e1d50860bf941fa81200c415a53c3a7860a12a0ec2151911506e94c8538a8330d241b154178aae154c15d541587424d36285934ca82703bc30a827ea443488413f54118ab217faa07c2412431500688a9400a81b0ff48b8540b843a322aa04c2b527de076a85fc6f1217d501e30b86190a7150169ed827e82df05cc0b78014a80703bc812939100d209eaa00c27f249207ec00a52998dde4a629ffc035006e0aea9c8c28104f6162410351a5814e469262fd39118be03d407c8ceea317170c8c553fd8e5648f29fdc64f0ba21a529fcc45b09d14fde1948368a7eb0ae49f793f3a00a1a529f8c427084a47861fe91e0a6a30d6c9a851bba7de46ec15a53ef856a) (ReplayFast.packedGroup 6 0x14e4155849b0b1a08c48f89587918a4b6c41a5585828a55ee98b82ba8f3f1e7caa9c71d2a7634ca83dc22f00ca41ea919c28b2a1e03c40c380a706451e7ea9d80730a2248cc3cf81b706721c641b7814501d203b4aa98642aaaf55c40bb55538bca010c43595532b0208c40e692aaaaa742fc9f786048f3f144403992332a7606dc19c871906de0514a7a80f1014e06040a586430bca010caa98f87019621ac278913b2af64f3c23f910707620c8c0b682ab20f6488c8f8951f0f3e34b44695553828a0fd40c0953f07421bc42ed9037010148ce28880730c72508c391836f067254ecaa980ed265248cc062808f2b0a0514ac3826f2532555aac3c27d062e0ae433f9556ab0b0514a0b95710b9a16042c1857f29ee09f45e68317056a55047ff8180a46716a42da92332b024ad4ac1c67f0a71560618b828b2545554e039953b1f0e0514a0b95810b860e342d5814508fe53d433f80f1014e554aac0c0732a7614440a294170c72508c7c387230672502418b828f255a14e42d48581071a55eea7b94f508f6135c83749d5866e2752ab9cfdf045d55c6006828d027e5022a9dd53b00e555160d58722a69f03040e8934eaa530fd403383a31fb6506a68dc4571a3553ee22b8176a6630a3caa252d387ee54fc1c186f10bb654128efc18323bd42562fc942286af13c407f4073a12a01cc19f94fb06ae18f431f948326624e1c03292d2a79726cc993c4b913194b4e730899a86af5584039833f0e320dbc1ab80ed01d208eca78825f011e074494c951725564b4a1abd56129f601cc1b783572a52190c2f285f700862cbc28593cb00c6019c9935529867e18e4a8c9331270e173403180670afe128459753cb8a160cfc7ed906f25324f2aa7dc1ab2ac153c6a7d80c0a9070cfc074823b22f6098401b80c0a7f71ad42525363a9e23984a8f51778aba1812039c073212b1c74ab0507b845e190c43582089d9f169c2d986dd0c724ad418b93ae99eb073498e93212a5a157c83d476988b645da17bc34b27ed01ceab8807281d71da40aa407381d60d5c039842d0c7e1444391822f00ca08c40e69051011e073c19c81ab04de55f430e836f29fa4a6434a885105ee31561b592410972276217bccf119ea33b462a948319ed01ce07585110e460ce4ab9836104160d5ca7e957d05322b3c6488e9f19de3abc00c83cd00e61d2c3a68fd11a2e425417f82f71d9a1b2c16093fb1d9d2146a73957a81d70d5c9b1840d0c7e10b428895290e3213c40db80ef01d606940cf80cb1ac22142427ce61109d35869118d61231954a6288872329ce0ce40d588952a5253f2abfc939247a55ee39587ef29fd54a60658851019654a406594af2a2e06040a591391a5a3a2c4844895a9ce032c44a88519cc224e407f8850912b0194abd4851912a21429b1d3632ae31c64ab053f582da4e829b1c3570a221c8c19c836f03564d8c32185e510d6425c9f5831705160a3c94e92a30d6a3e1c90b91f112722164567879f17c226c2952d2a509494d8e288872306ae06ac1b783392ae20c5c14593632ae20a2cabe8f87244645cc9fa812d055a5604abf888eab03386cabb9580a7eb505c9fa4acf88622b3c25a8ad4ab033abc74f8c911d9a0f348e0557f88622b5c56791d315a9547ea8f8980aaf7081429a957aaafb37cc1c4872f0abe0aeaabdc065040a488c296828b0d2a4ad2abcd0150c8555de74f8c910426397aabac5ab0411425e2ac90970c0955cea7d9050aae355bc2e692b50a6a1a52ab7c5530aae0adaab6c555071d53be01e82ba9ef32a441a4892113e606747bc93f6a6e70d048d582b686af0d5c2e1843f29dd4a561a983551fbd0d5e9b993d306ad248e01f92949237248c25784b51235248e48e84a7124555ae032938686af10fc9b983f506ae10fc9b985b507220fbaab4c28d02ed2cbe59784af096a2c62597cb2f2acf129c5934357a6e610fc1fa835703a20cfc31c8263269f098401a934e86af4dcc21f83f50a224dcc21f94f70c7216a42da8357265214e4aaf828f0e460ce4ab3803d007e0ad2ab3c43f26e60fba1abd4f71f0e060c28784211ed614e4147955f0e460ce41ab91a6aabf0d04aaed2450e1d53de26694f6a7e70034aaf53738836105421f851126e616fc1fb86430ab61794021952f07214dce21f851127e655849b9863929d94fd60ed955ca6e74fd438c83a100ce106c20a843f0c8616d49b953f5a4fe053a9b9c33906de06ac27f937327ea04eca8b8015270e029c95a92990d2955862889521836e5474a9053f38742019c20d8415087e14440a0956706721c64a7d808f27e6558415a803f07ed4fce2da93f2aacf05042889521036d4dce1469372aa5f0e8421f952eaacb133c95b5561801a13fc9b9552f801a16fc38883f70ab613fcab0830d067e54bc27455618e225582ab1c5f507215586006803d007e13fc9b982b4a7e7003427f937327ea00ec9f9537386360a3c9b9555f807e42a40bb555da81241ec15d555b8656497aaacd11d0935555e31c85ab0b6e4ca429c5555839a08c2696c5031a5901060e68040aaa718e42db93aeaaa319bc063516f895a12bc8b74d1b851a346a8e2c55d238945de146917690d714b4435554f88de4422aa6cab1095e2aaaaa5c32b2a930d341b4554784c6098482483170cdd55066f99540aa8b19fc76c5543a10e))))) (q (q (q (ReplayFast.packedGroup 6 0x325c64a8c9b191e26e4028848b21360e7a50dc219043e38740e88a1a9d4b3a847518c8b1d4a3a6c74e89b92136448a9e4ce6127614b5e9d9849b0d5236ba815c081019201cc287929703f255f48c18ecb0c7a48cc9aa902b1cc24b5c9d8d3b11306129c4c253b1896612b44ce5363931a12cc4d252d7a7660eac6d752338d1248ca765d355084a40ac730951f1a6a3b1c6488e5f1d960f5c1368946a52f18fc2d385b30db61b7421384df251f4adc6d7492392460e2a919c1d30ac936be29c823f276107e6287843f276a16fc21383f707fa07e43458dae9fff0cfcaa340c9835601cc2878081067e144439185f9019210ac1ff8fff269e098a7ffc1d11ffd0326039850f01021444391879f0192460c91691f7937e472673093ca8f3f17e431f8581084e13441fe955e819301cc28780810a2210fc9da842709a20ff40d587230bf2557a040c0c9010201cc3cf868b239218cc31b8d3b22ba3f4c87891f6a39302043cf868b0192143c0398e3f0c7e34ec8ae8daf085545768839254a10314b41d84e3f8a1e1a2c2138daf828a222a3cfc0730a1e0204064879f0a2255123cfd4230d2213f431e862f084e137c8e4888a8193020428780730a2210fc064868b0b7e0fdc1c081451116109c31782bb210e1e7c117488b89be134423e40c9835610fc287872328461a4427e862f084e137c8fb408180e60204445862f0a1e18f421383fd084a18e406487110c0a1a242ae86e521ba441c71f40c9835614440398081111618bc287863d084e137c21287230dfa03242c7806d2102491c88392b6819301cc040888b0c7208bc064488b8c5e143c31e842707fa18e49da83f70ab6181437e888a912b0fdc445c3412ac646ac01e9297248d221e56c843111490ace199818c848f2b6425984ad163107e68d592330cf21a2429c41a186821c3a040c081112a170411881cd236608bc38e850f030601cc3cf88870c6e4574815842b09be13941fe83ff048e222c33c82b305560ac429c832303f200540d0812a9117143c815842b07fa1b942c6911d0a7238fc1478305068e0ae40968ae71569221e04088950b8208bc8d9879f0e3a01cc321914f0c1a4f7c81a86e5051e447471f8305068e0ae409680c518be2b9c44384b311152b9e195895186d236bc3d7479f887e0fd4321914f27be183481a879f1fbd22560408711251e10fc31f8637085a1c7403992d712a250e49688895137e2b6425984ad114e26724a8d187140e1b9444a865d245a539c4a894e7114e2b9c54f522d86b651e2453d4af096612b44534a07a272281c91652d7a9ce09fc730895192a22162947c08100e64a3c96b8643229e18440b98e6126c525464bf89511ee625029b1c0c525b3317c42c52d78a1e1b6c31992d7084e109418284df1c7e01ac34f8bcea5af16cc36e8633256a0a3c767528f810201cc2df86430b7e0fdc84393df24670aec86e81791c7d43761878305056d05ce8fa820506b605cc71f484f851e464a040c1ab109e020431f8231039a18dc21f80730a221c8c86e915da04a0d749249156a1bb08c40e6822f0a1e40ac7ff842aa0573f7c7d690689fff0d0426883ff0e1e286e8ab82b30301213e0d5884e912b143c7d689bf111f4374215484f810218fc21f80c980e6213c1ae80c9165d213e06284f11542223c9e493cb1cc20bd48c394af14363dcc4ed408180e6144442780810c661854308860d045e46cc0d58723248a557c2678fd300da40d4840911d256d213e0d580810c1a184430a863300e6144439183412aba3f4c062918718be213a040c50f00e6109c212864309a20ff40d585810a22557c391407380e618bc308860d01020cfc44a883517fa074c29c828f23212256039862f0c2a184430680812ac21c6438e841f083a105c0d5833f270e018c2888f87112a13fc824831d063e074c597928f094135868d58bfc912b0cfc13092d904c90af619f82bc81030204039860d0c2218dc319841d106a0fd4ac248358d26560a3cfc6a70dc9020628880810e3a5482040c0730c1a184420e86150c6e18cc04083390e320dbc3cf92d704e60fd4a7e8835141a46cca0d48359a463984a8f88948f3f06ac040c511036e144439183410d7601cc139841d0c6e18cc0c181a523be4a648418811045e0a641fa936280e70204039863d29060204039863d0f3d1f5698b8bfc80e7554c039953b0a22020484a87230faa03b41aa8145047609f48ae833f290618e42f89183106a097c15a904505160a3401c89bf29ee06047ff847a906b1794021814503a20cfca94838d08fe4f3c1558f8c8fab02042888073212a1c8c41a86390bca010c2fb85f12a760dbc9e687d4918b01946b047d5828a460c7c3833f030253d4a94936501e20e3412f847f279e1f5241ac0810f3f01cca9d833f270e0514a7a440f89b613942104081aa7601cc288879f085a10fc207863d0c7e103404080a78e3a06da040d4230a221c8c19c808101da0d540a280c5011e13c4ac2867f0d2619740658181029634b405394e5106a08bc118826f055637cc9e78322906b55c40bb845309363db47309586814f0514145902b056a421c9e7929f03fa398441a88d525b62312040c51128461c8c19c836f2b0a3e1c349838d0cfe19740a2942325ae13c4065818129ea4f3c0a580f1011e48cc69680a701025394956832308a6) (ReplayFast.packedGroup 6 0x1c8c8ee91e106be0d0435d844702460ab41d093810b5216d40c584e70faa469a156d239068255f494480dd020e023c15681a129ee16042e694172ade050495542ad8a16154c37f85cd11f615fca994123a3ee18e48ee807309e2448c0d485110e4647841af83410d76111c48d85a90b6a2a840708107011e048c3ea92b482470d0433e86ff02460a3415693128247469c091951527ae5442091c41b221244bc22f812303012a862128117074a1f5456d955101460c8a48dd09b2afa4a24065922315424ec448d94eb21c23de41e384b5094e2b92944c42522a6160487481a0a3ef448c03981a90a221c8c8ee91e106be0d0435d84470c8617942f786fd0bf2010c8fb822f26423f7c21280e101ba4a24a8251f78a221c8c1a08073088e190c37e85f50bf217bc35d92b5051e47dc9a58e610a720eac1fa93caa3ef0d0403984470c8617d437e85f9256a0a3c14685e500861c0422f91f707ea44240fc51f7a3ee488c9e451f7884a3f7c9e451e18682111c072827f084a454c08b92210b1e4cac31c86fd0bf207e49909069018e004c45351dd80e614448918723088e051434884fd08fe11f422b909f01c2037480c82baa39332441078e5ea2bb15fc9525123835e01ca870cc8d1cb6084c74d509b8a061404492502b87fa028c2f14fff89b6108a765c55f07213586281884699371cac5f880ad067e4b041324c5581a24b9a453d169075a438215ec63f2732427c2c088a7057a1c8a453c5b30db61b74947479f89b6139421342bd8c7e18cc8a985810c721e7c8ee955e831710fc040d39707e901ce0c58073010210fc31b863d057a1c747ff8c55273a2144aa088a702f2080c59748a79ffe4e74428954103a20604597850b0ed2229a62ac081087e062c15e863700e6412c38e863f1ac1080e285849c810302040c58073057a1c741b78c550c5e1854308860d19363b2c8788fd31ffe55047ff81d3230614e4147902b040a080c03482df0d5e2cba815d18323913b2e0c586151ac3460c8c391c89937062c62a862f01020fdc30686111ffe074c8d58539028a19fc0644c558102062c15e918306de1c7403984250c86412c8c385e51cc2010c9e5833f276a0fdc904828f2532094c15a8b6b257d22c69ef80c88103062c04080730a2218cc31c84250b0206dc38e88b12a3217340e38ffe91631444040818b00e618cc8a984250b0206dc1b7871d0e320cfc84f83a1074a16d41ed8adb1b5e4a64a9e823d067e53c445848a782d64e6a41ad1ab114d062e04080730a22062c41a843f0c6e18f431f9423014e05140c085110e460ce41b780c518aa142c229876902d605b464d939d093611f4aa0867f04623db48e44c9ba3ee08c411781cd1fbe503c00a4c5599364e74428847d08f61a4c1c6800927e5214626b94dc906b020428880a703161444039808110a218bca11860d0c221854319814503021c8c19c8c55106a05ac0b682091cc208bc9e5483584023f4c878883508f931560a2818107ea0fdc1d083a507020e0c62a822f232619fc84d4c55aae25024145817690a305140c0842522a6427c035847d08f61a2c34886930cfe1c8c19c836f10a2315464d91e122d133d61fe85389937441c0359069045e2f34aab4c55884a2f3c49cc50b27e1214621283db070603143218c9b011e004c969418b81021444053818a840301ac1d8418b831618dc0398200817f003c00480be8403031462f94fc8317020428880a71d9640ac2168d61010201cc28881b709e20ce438c836f165e0804096818b29f9080606284f103021da40b5816d040253f442894f9127233d41178015281e082249cc939040e398249cd23d12710806062808f09e20aec15c831706364864a8281cd04023984abf94fc8317214462a818a9fcf3f9c289509b83020ae4034828b2ad108060c082b900d20c5c1459391040140ae7658d61010201cc288902b036e1c6406284252afa426c8b483ad07fa0ffca988604a13741a4730822f2761425e2c78538a05735843214ecb9ac20204288843f07ee06dc38c871d0c86156c8d58391212e53ba752c34d27ed38fe8d592f10721358604080730a2218fc3198d61036e1c6438e84f1084a55f40629501159e214462a8bf1247a062c67f846913e1358631980730c7e10942df83a1018a22c264dd53f0bb64fb250dc5c10db61b7495b8ece914f0e445b585310dca0adc14586bc912b45a41d8484f87fe45a23eac317051e4eba1cfd13909350af60408d3283f34ed444a4173848a178a064c33f17fa0ae40e9884e81030324040862f0c6e18cc03981f9057a05cc3458d3b17fa45747e990f12a8105ce064863300e618543088081230605cc73081f9057a18bc9ef8bfd03a6464c9d993b0857b0cfc31786370c66143c0c193d307ee104c9ef8bfd03a6464c377828f057211d48d582bc83f3032431980730c2a1844040918302e639840fc81ab0c1a184431b86330a221c8c922951f20ae26ca0fcc0c901020cfc31b86330a1e060c1fb83f5082607e41c091930dde0a3c33f92d483f303243198511010218bc308860d0c6e0fdc0d58723248a3582064c073010203240fc839f1c7e1a2c31e81450fa90e7e04080730a1e032494b918326aa07e435f957d1d9618f4919902b0856137c1ff92d72792281c37286791b5e159c8c193b1114e4e347528a1b1926)) (q (ReplayFast.packedGroup 6 0x119c14f881ca3c3390410c8eeca34f15542d985570b7214ec36c86db234e17a40d981af089e2c1c8a291dd9c363c8c7ab91d50056119c40ec81d06fd475670d8f57053e3c028d3c5b30b7206bc8d381b3089d469e36d85b90aa206bc0d98b071ea2451621a842f111944ce02f82049d2f3c2c729820d1d2d44be83491238d5a26fa887c5bb133541ee19d91d4a0ab0c441b94fc39f860dfa81cd0390a4940ae72483b71c813f2e19e87089ef313e47bf4ecf8e3a4f8a71fd2530bfa1bc48874e3985164642717c28f280e3f2a68dc32d0bd247ec9fb4b878e2a489a56dc71529812a86388945e943716b41f64a1180ca498244ac8950849281e9bd8a069237012c5c34571803a15c20c5c32b03151a061a1868091f71b5c82a43d5804e0f5245ac0e9281d22c630b9328914f0c7402185e50616099237fc4ef1169107e035921e857b0e0c68d801482470cac091415b830a056a139c34b06922842123c2b703f345d415a40e3866a1be2064c333031d028e051862f00e6032407080dd01c607e490e88b083f3028c06480e30c5e01cc06e80e10a2206bc391921d0579038e03980a30c66032406e80e101c608bc1189083039a1bfc00a41d582da43ca071c073088e028c31980c9083a0fd406e80e11a46038c730841b27624ecc15686330c5e55f4306861127be14e400a81d50ac9038e03980c9020e028c31980c91a4639841398073088e107420f80dd01c2038c30686110c2a18bc288808f035e1c8c0fc828b0dfe50a400a41f98a221c8ca11834107ea0d7c9d8929910224514aaf40c98146183430886150c6601cc2238511022e06bc064822f230646cc0fc8769123608220fcc6330462073430a91831c7246cc117860d0c2218bc39186bb03f2031c1a081872abe14e492282cf2ac907e630886150ed20822064c0a30c1a18cc317824703f24f7c06486e517fa074c35540c9814601cc2238633048e07e43178a1b1cc2045c06488a70c224f7c47d86e48193051434580c89437183430a91f505164c0c48dd3df0d561b920fcc24700e6028c223841b022e229c30886150c661da41028e6127be1b9447d944927620fd41fb81f91c7d23ee47d86bd276214c494d48a7a7be4ffa20dc145266d091e03984470146045c0d481af0c1a184430a86330c5e144439186bb2846229c730841b017602f4123828b0dfe4914aaf801526e63f4c1fb83ad2761091e1a0835f248a557c5fe84d51fa6074c1288246857b183430882bc883701cc22380a3022e185471c81a90c6618bc308860d0a2206bc39188a71cc2508c20d800f0026061c922955f099e133448d828b26e60fdc9b149d58a06235a48dce390a221c8c1a0835f2532204448d8179093e2cba48dc18102ee23eea3f936288370d04aa880c7061e106a453d1871fa6557a41ac30505bd106e1a080392abe00dc92284d50aca506a15ed245019107e60a0817905c24e842c58305076220d41fb418b86662752051c0a303f2062c2e091828317028c03981f90e3a14440c58639057a1b7496f80dd01c20cfc0838265062e4ae415c418b80e6111c051871d03f2190c2f885f70316037407080e501c6041c20d828b0dfe005419f81410f3f074415a46ff8276057c0c0441b8bca010c9118e6108361bfc1af879f266a0e44453479f867e094c94c879f2356229e1fb93b08f3f1a2c47d8d3b0b161af220dd2df03a2246ca96868b28fe40520c5c5e500860cfc212879f022e06a447c80bd017609540c59187048e0c3c1af90dd056a1b5c0bc82e0848f541494c83af0a71062e3cf8425031648820fcc0a30e2201cc22381f90b82526c8d992130c8618140e683fd048e01b420d80e501ba41ec00a8a1b055a5434834441ba2a6427c08b916919c24a441fb9068848f111c32191b30c0a10947b580e501c2037426b907b002a4aac09d815f025507e60fc85e50086028c388886b0c7201cc2238511048e038406e81070836142c156947f002a05040c088a709fe4054a96855d0c0a1bc47b584932211229e34588fb093234ea20dc0a30e2201cc0d4844703f218e4435824701ca03841028e6101ba17940218511114e286c550841b082a0ec4a9794ec95430fd49d84a1b828a1a2c92a933508fe057c80c48a79cc2246c90b933529da4ec2123c42522a6427c08b8ce12522091c1fb83b10ed3003c00480c6848f109428593b3055a4fc4453868927fd07e60518073088e190c2d3876901c21b742d985bf048e4ecc0fc8ece848f2f3c47d8246923700340a0931291f70514717884f911610823b4c4470c861b7436d85b30b4e427c50d92b703f30c249d74123a266063a051c51122461c8c03991dd02460a2c05180e101ba07e40b682ad243606020fcd1dd165d028e1a08447022e19bc0fc80c7109e028a0fcc2bd0bf2190a051c3410cde10948a980c7014607e431c8581255a557a0fcc4250682190c37e93eb03f241a4117418b851609fc1ac927f1f1a4924063412380e61444891872323ba478422391f70c72048c2d5818b01c2037410494c9165e1bfe00a82ad82761da20c5c42522a6045c7ef955f205654d2091d1f70c724774039851122461c8c1a0844702460af4a8c80e1020e098c13291ab03a20c5c11f818b0b520fbc1d090410a72491435b94848317144435d8723055a2cba091d1f70c72448c03981a90a22) (q (ReplayFast.packedGroup 6 0x27c61e68f189387270c65783c7197d270e1e983cd1e4522f636d8c9c91670edc1e18cae892f1b6c37b84970e730edc75b41bd87260ef40de44978db63b1487b802522da1a94084857f0766172c223916d092e464c9f846f7804a0ecc1c646f5841a470a336c8911d89179e16087f92175152636d8eaa8a4b3f441bb42398af640ea0decf23076e3cda012c0250aaa15442ab86d90db606f43ce901104723c2c7298f2901b23d9211cc5bb017e1b6c36c853b0aae15544cf8025037a1e7480885251d6e0f1c11c4525a0563adc1db802b1dee46647a041bd837a00944cf85550aae14ec36c86db20563adc1db802b1dee3d046f8919883273bb47958e411bd2064c73e42399c4e00ac2a481c319f22dbc8ea41bd8afe16ec05f916d0d5a4d7c2dc9107004a155c36c86db0d7e39a46ec8eab1c4e3b940c9c2c3053e0bea08ec6710a52437a06cc02b233102fe012899f116616ec2aa85510aae16e429d86d90db61afc05f80d9023a332463d8ca5023f00ac233829f2072466208ec6db0db214ec2dc85570aaa16ec459899f004a154405f8caf01b30f0c1e68e411e563bb435f801d053e070c8e1877b0efe0b043fc88170cda14a478c9107137e39f486f8de8817f02fc66383cd1e5102fe35f80bf07860f347768f191e563904883801d1bd2470c16082c3137e39f205fc5e918f633246578467038200ac7e14025933e16ec2aa85570b7215fc36d80d9004a320c1e683b7244631ec356820d26d232d40368206804b155436d8eb7017e22cc08e85e901b2267c2dd85550aae16e429d86d90afe1b6c1e383b723ba047c356935f23f6485c709910716de10342058a4f19c634a46dc80531caa0094161826d0aea0dfc7cc81ec823f0edc29d916d117a47d47a0411d933e16ec2aa85510aae15fc36d8f291d2e0edc02f82071e7e1ab48b640d9817e267c2aa86db1dda0f34652899f0db61b642a885551dda0edc1e386eb116616ec2ab85b90a76327c7808ef71c6a3c2c788840d220e45b45b7802b0bce17a437b86f51a86379420586ad19fa0dfc026809f1e1a26fc3dd87291cea1d541fd811f023a09b406c8239032502fe4e181bd017e2aca0dec9c3133e155c36d81bd0a4a3aac17882eb138a273499a86ad13e212a44fa4525933e16ec2aa85510aae1b6c1318a790a4a48ec74d8b6f076e3a72292c5510db2155c5fe81bd1386267c2aa853b0db61afc17882eb146e1ab45338e271dca3adc10c8467076e1ce42568c9d0a4a1dfa53cceb7078e3b4252bce1b1dfa27961518d888e7300ac0e245259fea205c25f8525090a45b47a041bd8aae1b6c4f28e27133e16ec2aa85510aae16e429d86d90db61afc0de8eb31d46486c1db820d192a3af4731912322d906f60de81bb049a29e452b8739078e3ada39ccecd0e723aba53cd23b0432323464c873986fe1ce42924a5794ae3a6c676820d022200b466a8e5a94af0edc1bf87c1102e14947608b6f19ed293e72084671cad27962aa86d90db63b942338eb693bb3a9c2338e9a9387267c05f85550aa2155c36c86db1832517c340870709f6293c4e189e50966295c17889dc93cb294c1788a7893872794a1a89c293cb12cc4f24a4f955212cc55649dd8376269e71884671c51267e2dc8ad8916716cc2dc8aed0db61b642ab85b30aaa16ec2dc89dd149e22cc97b8c831572269c254899e95731ab44b78caf07863c6488389bf151b37a41618e7c916722cc36c855713ba0aec36d83cd08ce47da459c9dd0b7616cc2ab83b71166267e99a899e9167155c2d980bf13ba293c55c82eb11664cd454648b38db61b642dc855713ba1ab414582b711663b1255cd3351571293e36d86d90aaa293c64fd3571e21293e2d98af50aae4cd44eec5b314b216e42d98aed0b6602fc55786db0db215442dc85570b6615542dd89dd05e23bb471a8ca1076e0f340dd91d51dee32945b7826313cd27762dd85b3132922f62aa85571c8240ac1e6916d18f522de2338af491670c14183910720d20b6a456cc9f08ce328a05fc8ad017e1b642a886db1f9616cc58548ad915a293c36d86d90b72155c2d98551221e02fc45e81af1f9606cc45b842f13b922b652786db0db216e42ab8551221e02fc45e81af1f9622b40d988b6915b12cc25688ad11664cd4356887705ce220a527c1b3149d2cc674183b71cf9293e36d85b90aae16cc2a880bf0db2443c0d788bd08662c1c4ee8fcb096612b45948b31266a1ab453882e7153927762278f00917b3f2c83d921f13ba524c52740bf817e22f42598a62917b16e42d991a715a502fe8d3910f0b7615542d985570b721b6436d80bf035e22f2650c3c715a5320e8f08cae917b2c8c57681b3160e320c03b88bc990732849118c7b0d5a114c23c84cd093a113c94089bf1905328688391391c6e31ec22792811907320c1068ca09c6f0f341e18ee9043238da911d22318f608346525223a6d232bc83483b71969298e0d98b06817f06bc05f49ef89be134423c40bfa34e443c2dd85510b66155c2dc86d90db64bdc9118a6320f622a44f780bf037602d467152898a0e478a26bc4d70a414a0644f843115a5488e2aa86d902fe11fa05fc0bf2501487e19c90dd06e5486e10c8e1ea42f00ac10692171d3237c63c084671be20dfa90bc1c5041a0a7c74c51fba0563a0c1068ef6a3ef05fc66451f58056) (ReplayFast.packedGroup 6 0xdec01883b3013604541d98a931be630741e383b7185d307660d83bd18392a4e1d98a931be62f7a549c3cb0e972fac2f5c5571cc50dee5498df104460dec803858f14f217ac1e583cd16b117ae5a783d718410dee3a58be30bd60dec74b8df10446082c293855d0ac22fac81c8bef189e2f9a81cc01f1ecb2f6c5fb86cf0b46433c3fe4c4f8c3e20862058bf2900f102c62745eb97be1d2c4108df086f71d2c6f8837b0ac217aa1bdce971be2088c105837b100e401c2c7852714f214ec5f586250b3e1ff47e88f6517bd401e3a58be29ecb007c80348218ac617aa403c8070aba2fba403c74b1be217ae5f185278de21bbc84b437b9d2e37c41118a930de21bbc2b38a7906f6149c621855d0a71149e6f882231d2e159c53c8a9306f615ac3a586f109ca0c8426d84d317c62fec5f7855d29510dee1bd862517d50dee2b3820b0de21bbc5ef837b236614e21bdc5230a4e007c1bd87bf1fa2201c3fe85eb17d6168c4108e578da63042410c6610cc6134c270847914a51d2e549874b16911d4e24583968e9737c41118beb041615b41e2874b0ac62f6c72b86d32146168c30e86f10dda17f45f7474b8ea62f7c5fb8541003e012c10586ef0dda158471b88210e961afc7e8869508c23d92815c6ef0b1a394e16c86bc8ea70f142b6804b0416394c3a98c029f971bbc2c686b29f871bbc9ee4b5587a22d527ccc6cd184d3d962a083cf21893c2e2058c249d3b1d243a7900b100208e42d184850d7e1ada6f8ca931be208ba3e3c0490f8e2e4a6f8ce9717b60c5418d8df10b5e16ac2bf85b105ba3a7418683151e160dcc5788a8505da2a9a785c6ed1dff1c7c751c1b30e413a762ab8e6307862f8a74bca931691398e37886ef28c1395e1e2804b222139562c0822e9ca7082c48d4e418d96203a651c58714f2328a5aec40b16b938de1e790889c531fec80587f28b3b14f430f859c9be3155c9d34da59b4a2d3c1e18c1a9b4b0edc1e68b5097fb1bc43778ab98afe14e2549cab917fa2a4c6d2858b14f237a61e58bde9b4b0f045f14d138782301a549c17d17fa2ae411082270416344c26d84e1094a293c18d831505b60ecc64f83c12342301c5e58bab18763284161848f20ea2a4c5c884770dc9344e110817d17fa2ae4018820b1a260f445f34d2987960f4460e4d138766018426d84e1093e0ec42968567063e139418d840d02fe04ac00a80ab21b60f2c6148ba91792300c5c7848f20e9328e2058c1c99431b1c3698c12993f0f041e58c1a9907499c6264bfd844e2faa55cc22715722faa598c17d17592ae6598822104161fe45e18bdb0ade347c5d18ab917f60b1485d8be317b62fec364803117fa2f7c2b18c3587ba0e325fed13d02f62e2255ccbdb15721ff47e8900b0de2139419084db09a640f45f1858b295229e42ae856117be2fbc5338bf696630884113820b0ff62fac5e18bdb15732ae45fd856f1a262fdc37890f90da62f7c2d190a3211e2fbc2c2926717e6188c5f34ab98ade1b242d185a1214615045f78bdf14f2499c5f388230c462f8c556c58717e529e637886ef0ac614e2533c54506ef119c1bb4a4f8ada15bc5e54a37986a499c61749f18a8214fc61349c380be00c4110809a933f157c7bc48bd8e3a5092459c57d0c66172a40ec6d920cd205e834840322e1205618b94548fcf0d343cdc5031f751e0619a85e90dfd1dfe2e7899f0afe172a39cc34109f6484237bc7af0ce31cac4138eff1f09125e1769418838b153c40e41bd804e15340e241938ce220543ee40238a921b6436d86bf0766125c10585c10046064c0de86f7044e08947468e7d1d32384c2338b31005646648b6877f090a3fd425f8511022a113a37bc6db004628da336c8b313e232d20dec6db00463adc36d8023076606f48838738837b1b6c24b83cd0cda06f41138c9c8cdb1b6c36c8ee4823b0a7c08e41bd8d7e1b6c2a4849708ce082c21c829f023a37620c9c20b076610b44e181bd044e08948b69107090a19b41e38f2b1c82064c6f4879b0586014c3b2903f238519b61e38e7c8047125c36d80230cda3b441d983bd0f02441c37b478194ce0894741466d8046125c10583b30a92009436c86db0f02299c0198227071e19b48ea8f5708c21afc08e817d1bf519b601186db0f02299c1de866c8f031b6c011878107a63b423c0c8911179047616182fb0f3604743fc87e6823b1e743cd88150ff2047237bd1890deb00f4325c0330301008e1d9864b004622441d991072169192e012838c8047467436d8cf9092e1b6c53c8e690c96125c11386db0dea008c71346f58c96125c36d86d90a92082c37a8ee50d7e4eac8e146f5892e089c21c464b917a1b6c35f86d9004a152424b820b0b8229e455c86f5076615fc80b838d1be6118400b803d0dee470c8cc8a4f0a9a0b043bf8781102e1d3c338864b15592ae61e18e82955b005c024807901e6113c7bc86bc8f071e0c85d4a79844a29e237accc907863d0224bc6db092e1bd401e8033076643ec53ccc9d07863b12533ca6707860f4c79b4a67997e0ef465a46f798f60f0c72441bd837a3cdc1e38f188deb0ecc36d86f5225e1ce237ac4970dee0ecc01880170db61bd439c4a4f853a0a7c6d247398e723b1237ac5490db21b6c35f91071dca39a47138dd905861bd237bc6db146d125e36d84970dee28de45e83cd1d6d)))) (q (q (ReplayFast.packedGroup 6 0x119c1bd91870c2a2bd23a9c10b11921bc43778bf30b0e14e42b08bc30ade2fdc53386cd1fa21ff46d5460ba72a0fdc4c045d58216182c2b086210c12179421684d309c22f7c32185d517ed182e08586210c12179421688c90de21bbc29c864307462b4a2eac479116d042e08589828a4b301c18a831b0afe160c61d8ab91795042e2f58beb0472042c2928c1b19463092292c10b17ce14944c1875316b914964c1810b17ce149446486f10dde17542b385390ac2182a3d4c6cd1cad182e2c98071272a007c6278f648bab164c03893950a4a14f446485d51fa21ff4627859e8bab1bc43778bf30b0e424c29c856117ed042e5f385250a7a164c464861f0ad21eec4c18bdf16922f6c9ca801f0baa167c7e888010e9e2dd43dc810b17ee0dec2b091af0f5117562b4861f0baa14f4464837b0ffa20342cf913f043e2f1c3059186930708e45f147bb8a4a14f411c88c906f61d4c60d8c070da626e43fe8fd10f722e448d7837718711d4e1bd87528f53149c5c2475387c20454a93452597de255c31e8bfe88db0c7c18a8fed230d0ed637886ed22ed08e611c852517cd08e637886ef0ea608e42ab857d0a7108e65f58525076a255c3a98bdf072623241bd846d1a4608e468787bb0f7e402c3d387a900e2260c81e843b0c4a2f4a3d4cbef07e2189456943b597d61d4c1da85250726139426d842304730dec6918b6d178600dc11c852507260dec10b8b4900b604143d443b58ea62f7c11c861d076a0dec5f58b791a4626165d58bc2930714941c9837b01e62d241f69522876b014407b83b492af1bc437694988ea70e4c292840e88db13947ff439b8afa103a11ccbdf047204b4292839311920dec37886ef279e11b42b08b1708d20e6c4c1446d847204b49e78525072623241bd846d0b260fb4234898288db08e409693cf06f6263c2368753188d168681a840e84730dec26984e1047246bc23c85a08fd30dec62688f916e116861bd85a1131d1d4e608837b0de21bbc18a831b0aae14e42c1857f05ba2f5c62982c512d116861bd8525119226041c986f10dde136c27083ed0aae14e42d6857f132e126c25589908a972e5447c8b6484732e34292839311920dec18686ed06364f3c11c85610aae4fbc5cb83ed12ad08e61c986f10dde136c270823909362e6424586cb130a26a41cdca1b0a7108e611c848d07362e042bd9139170908e61c986f10dde136c270854b093a44e45c28bfd04722e4c3e7880121f1152e4c285390afe0fb21cdc6ef090a12345c09139170a015c1cd90ab0f9e0b0440086bd21f215fc5c9452591920dec2a58a930ada14948d78b170d7e16847f9913d0ff6402c3f98b810ea62e6489c903d17091d4e2b687528b4314942b086ef06f646bc549856d0a9623243788b8f180616845d48055091a1fcc69387cd179214e415f858d21b20b1c61445a18a4a15841bd91af1192152c5c7817d169e012c88b87492016262c82c8c288a4b2a4c2b6854b149e0e4c464837b0dde134c37684e108f227c42928f99184e16843fd87ff2016345c3f98ba90fd211ac5c7817b07e62d3c4ab90590ba60a6461484851806262c17d852d21991fa661384e109a611e4464837b061a0c6c4c183f302f62e3c5988c028a4b2a4c2a5891b0ada2324292846708d230445af8b970da605ec7f98e29175d149654989f109c2134c23c856d0a96293c1c988c906f6260c1f9899d02f614946089047172d14963f485250ff926762b6839309b6138424e899d091a2e9c3698e7f1c9d2a4e2a58a4f072623241bd84db09a613846108a9308f2311c233898307e62df40bd849d175a12344ce4b7d9816311c186831b17262cc615c82a112b52a4e5278c210a960e4c464837b235e2c5c9e78b9308d2260c54983f2962f158458b454b949e4e541bd854b235e2f7c5c488c906f6293c018854b235e158458b918105322a4c3dc87bb20161f043b190ff000a446a549c6bf18422e4c234817d175a123488c85231f711f7e2458fb50fbd152e52788c9152630846238b3118161b442a5848d1f7205fc5c94a9397ee2a4c5be88c90ada1b345cf8bab842a2f6a5cfcbc908ce44625beca9302fa2c665cf8215174d2a4e27084d308f22c6452786e515262fea58cc37b09c20e4c26d9139093a2df45ef846716312df61bd913917452c662468b189317402c37886ef0a72163481e8bc892af262c4c1866912ad2ae616e8213201125be5e886a1062a0c6c60582dd04260b144b74a4f949e155c55c8b7d162e2a4e27084d308f2136c1c986a109362f7c5498bf696fb155c37886ef0b5a14e255cc5570de21bbc55c8bfa8af3084c2bc4b1786f61bbc37691af279e1a52527ca4f06f601c44648b171cba4e244c64b178c7e2ffa527cb49022a0dec5a483eb2a46136c1c9837b0aae293c9c74945863e0c344a24a9388ce1b0c2458b1691930ecc54988c91be63692527c57d22692326549837b00622324a27914d185e327c619494582220992464cc1d00b6136c54986f109ca1bbc61788c91866155c6f885389193307402e8a931756017c5e5805b16fa021414c837b09ca136c18a831b149e3a5c0d3821505860b6c42588c901a23f744a2842b0b2a18544b74c2f878230ba74bca931a2530be60e805b09b62a4c2728c2f17d637c62be842a985f1bc43778a790a72155c1db8c20983b) (ReplayFast.packedGroup 6 0xc3415a8bdb062a0c6c16d8ba317f60b1c2478a328bff01f41868bff0de20c7c376825f0bfe31225c1c07d171a2ed45dd82a117052e3680e829f05462e322ffc5510bfd312626984e1063e0c3403e825f06360ad43768c47085227ac4e0847b1f422782623c07d17662db41268bee988b2bcc5288fa115c130ce2c1822526bd17fe31c85fe985f16bc8814b9980fa2ef414e8b98983b1b6c60e4c2980960f0c6b446bb8a3e1aea5aac3d716a9169626984e10b49103e2e786330c7e103a612c55f0a4d308608980c4983b1bbc9bb4c1792a6255417689608d6714b43594c0f869a0cac2788758981b10d47dd4c0b84ca09840508ffa97fb0d6411d828b1f1e4b940c388a70cde0054a87945697e70c5c18482b4817f173c2bf80bf0b952f5e2ae854697ab06540474bd38c9e52225e8c44107ed15063f290950e4d0f262a083c8979734fca5f8ee29793450c1b94bc7867650925e2c12d03192eb638a8c1897574d24107821d1d292e7e70e8c9304323a823abc21f043631ea362c7570d8a08349ea4b958e3a16fc3734b9381ca09fa5c2c24d1d912e0638c942496e30c7c5b84b7da392386a362ce5904223a821dcccaf077232d2360cb7d0d823d8c3628f068d831b043678f1296fb3c447b486c91ec10ee61dc8cc296f30cac5bac34b06d12dc603e826096d30d049074b6586720dca5aec4f106561f9a5acd14525012cc61768300963301f48ad4b1786b6468a55cc3430bf21c223cbc3430f2d2ab60cd90c128752a4e27e8a838e3217e49134a798bf23f02533c7190fc9293e7c4925e94371a141a082b893e31434a8949b989fa11ea4d4c5bf0c91267621a85129317052c7b749898d1646f24c1c22703b925be1958f7c92af10f41f649458d3a1ba2153c289054d23e6283849c91ef0d5480f48c986aa3ea245bc4fb1057141c2904829822a026a411c3c307ae0f3478b480f876e0f0465541c580560712406c17908fd1fa6281834f1fcd1f7e1e383b719611f2e145833f24051f1e0d787248f770ce445e47538b8a02641f9474b805a4a822f5c64f1ca50f2668783c91055179e2eb85db050117562968bc480f303d403c45a1813e03d43e545919ff20d64930452588a64f448f145158d2238e2239c3350bd213bc37d43b588f642cc23e437b8d9e470a1b2cec704363a7a0d3c559071211cc237863d0dfa38fc2fe852f0a2a176c8aa833b20ed05462eb946b0bf9042e2c5908e820b00fc03e927f24b101f603e8be7021637cc085810502a20dec8d78a7911920f9c1f283d9034e0d9460b863d12ad069e08583e502a21b4c5f5415182160ed41ec81510a4a2f6c1bd810b229a04148d78a790ac600fc46481a70721152e354849a834f0a64230868b1366087c10a8b3f16a22d143ef858d16c105462928bdb06f6042c8a69087007e232426d831509a60c6c27083e724ce2514a9189c32a4e026c8d08ce100ba26248f182db1632069c5728a8302a223da292c37b0216158c843831f061a14941f3926721b60992292cbdb06f6042c8a6829914f2158c46486f109ca0c8426d84d30a9614942f5852729522d645e8880f189114965a88c3307ca14922a5c10b23562f6c1bd810b229a04148d78a790532232423083b507ca2e4c5ac87df189216345e882130f8d0efe88c8ba6873711848d54365971a30346058b4b180e32842c2858d181e2f1c30f90e7042e179a082c10b23560dec085914d061a0c6c8c8407d821629e403e858b085a1614207407d821601f421681051be60f742074239866e0d9493b4105820a042c53c88c90b0e162411c437797c6122c5fd423997c62f6c5e1854b17f5041603e810b076a0fa45f5407d80fa17543a58be280fb0e4c21686f102161bbc2b185a100fa1874082895717dd01f6082810b14f20dec03e823917de2fac47c857d16da0efc5f94239872610b41cd8b5880fb08e45a485930726042c53c8591020a0dec464804b27260ddc2f387bb00fa00643a947bb820a0dec07d875397de23e45b645e78e92179c74e4377820a0dec5e98bd511f249ac5b4423996922f0c085804b14f216144648bfb10522f6a082c37716920dec08590870bca0c7c1868265085a08e43a9810b14f20dec8a6803f09ca136c18d84e10846186402d8105014203c480c951d22ae04aa11cc2390ea7042c1ee8df28c17127435b454b842a208a1bbc42d021629e403883771be616a42a5437780e210b41bd810b229a0a6453c8df30c1618843a983f50b0e0dda3a9c57d0afe160c6288c0f1c822f52305c10b085a0dec6f9860b14f2158c3a985eb0afa08e23a9c0710de2139419084db09a60fd429394a912de3122305c0710bab10b40858a790b260ed42a5c3a307e90ed66f9810a86ef18943108c44847310b4207410b93060dec2f5823900e2042c21688c90c1508e611c83770bd62f8a1bbc9830baa2fac1bb8bef0de21bbc2ae8aad0a710dde5ef85690216188c464837b0a820ed42cd87fd1fa2343c3dc83770fd246bc2a54377919215a408586230a820ed42cd87fd1fa20dda1dac6ef0d7e2c5c36686c7189a314c4ab83b50b1648222eac8c90de21bbc2ea8b490ea6308462285870a7215846238a670f821d8c0be817f175a2e4c60582a122011d4e5ef87530a4e15845fb87530a4e158427084d308f2042c31285e5085a1eec32188b68f77)) (q (ReplayFast.packedGroup 6 0x174e6eb82c51b75161e0498b7a8acf43c47e745278d223dfa26dc343294a1a047ea84d38be614e2260c5851faa175c38644bb9742175c33d860488db175c2c3853880f3011400c8078881f0cb4aa443bfa76e3e5c5f8437d8e361704323437786361bb4186807d056a1a72190c50722b10be601b8257056248d2133c55f0e1d03ae023811b01d60be20fcc033186906d60188982834f00cc1c5410b86ee1bc40d381b503f232843d4810b064107e60fc820b036a099c0d383770b260df41df86e5225e082c27284db08da348c211939500be103a236c20b09ca136c215842100ca4dec072913727290efe105859300fa1bc427286ef061a136c376831b0abe45d429390350a720ad42b3869d08c20efc0348421272a103e0198828877f01f427284db09a613841df821b176e44645ce43bf877e301a1bec26715e107e60da81a703f2149c2af807d06360c3415b82671492149c2af8a3285f3007486b41f9836a099c0d383770b2601f437884e50dde136c26984e106420be45db856d06fa07e414c840f0b1a14e4847853b170641b43fd900b0fe6174c5ce817b1685103e27084e500fa136c2698bb706fa1bbc376849b15ca1b942af869d08c22a0426041f9834e0be427084e500fa136c2698bb706fa0ddc19081b504ce164c186831b081e1a8424d8ae5149a07e4372440f834e0be427084e500fa136c2698bb706fa0ddc19082670de21bbc5de858d0a7214ec850437d80fa1214245848d177a40ac5ce42f9836a099c03e830d06360be48ba82b514a20ddc2a181a70642099c37786f1036a0be42af853922ea16341be840f09164282207cc07053a2e421becb9918250be61bb8543034e0c8413382f90bfe2e0c2b6906d0ff62004805874f0fe60df40bc8ba686fb0a7c2b88baf02f62d7a17cc07d06360c3415b826714a106d613381a706ee2ffc0da82dd0a860c8417c8c031836086c2b6906d0ffa1fec400901120161d3c80087f30ae22e3c5d4817b169d0be617c8bda86431bbc26d84e10d7e3db465042f98a861bbc26d84e10da6086c8e082f9081e246c61c837d0641103e2a18b5120da1ff41becfd121790c863fe894b18761b5c7b642f984363f140bf8b8885bb01f45d941b580fa2ecc5ed826706ee164c03e821b036a08c44c641b586ee086c36981a70a4e14ec834826717fe01f418f830d0dda0b745ef802b0642070c80887fd0b4618745fb855905f2098434489db0e421c7c62381b501890c861bb821b04ce069c29382dd17be3f148348bff05320be40bf8b9685f300ac10d86d3090a14ec37682f90c0611841be87c11fa23fd43fe84bb0b46144430e871e85f31b5c27084db03e90b7603e830d09a60c6c270865d053e470415b8479149611ac0bf8b8e84cf0ddc6f48bff06ee069c1e08be307a2099c4108be684cf149c2ad8bef07a20f5c5a48bdb04ce19743d482dd17cd099e1338d1318220f2c293855f1805099e1eb826707820f441e5832105f2103c2368527146e327a236c55f0ab2308a207cc411906309a190c3cb07a20f041908527081e157c4038c40881f3c2c69443218de21bbc64f8c39186e157c81a42f98da60f0403e856905f2327c61c8bb922ea086c5c8859d1f5e400217cc6d307a20f5c133852705ba31042af8d2885bb01f418f90690b1e15a42c9831508da3fb410593e90b3a1ffc68b817f05ba0c54376831b0a3e499438f42dd80fa0c6c18682b50582082c18a82dd06c251bc17c8b6117050b7618a831b24ca1aea133cb5f07820f2c5a88c25169d069e1bb859317fe01f418f8321061a0c6c4c2840f045a182c5aa87c712ba0b741eb8b4316be0f2c5a7855f22ea069c86d82b5167e2d6c59e8267053a0934499495d87ae2d2a3e3c3d716890b7603e831b061a197415b8593045a261418a83d716860a7c1e082dd16a2441c16d8b410586254a305c3770b2601f4207822d130a2602207c17d00fa0ddc2c9822b130a26342078bff06ee1f1c305871b062a0c6c16d807d0b2608ac4c2830d02fe0ad45ed8bc317122e8c4af84ad0ade41d23e3c377081e2ffc38e817d0c1701f42c9822b130a0c5418d82db0c1632844d9460b89b61384305440f86ee2ffc5da8033062a0c6c0be82db00fa164c115898509b61bb4270895d171a103c24e8061013606c43e3440f863600cc18a82db0dde134c27086bd0a5a103a4aec59300fa0c3418d8ca112ba0adc3728a3312c12ed61bb807d0b2608ac4c28de913192e3626d84e10dae182e7e1860a96c31bbc26986ed09c21a5c301855f08f5290636b860320ca11ea4aec03322ea16922ffcc39053e301a207d16b071d0b765b0807d16862d2c18a831b168a0b7410691b086ef2fac2ff86ed0dde2ffc5c68a4109a6138420783770aaa11e45fb8a3316922f7c23383cd14950dde37786f1185e1b6c3768b8d1482136c2708e630a72126c2c18a3306ee4e244ae440f8dda2ffc2078bb50b6e3bfa5dac4e10dda1bbc5c68a4109a6103c2aa84790b9e18fc5fb8be714662f7c5a4846707a6292a207c07d0de21bbc2074b8d80fa1bc4377830d06360adcab786dd081f398c29c8583081e08a42e7440f8b56103a519c07d17b62ecc14f8bf68bff2fac5ff807d0dde0c3418a86ed063605f40bf82b50bfe00b40878cd505b630745198b8314831b745204a3389c2136c24f807d0636) (q (ReplayFast.packedGroup 6 0xe7c8f1431f8d5a0d648488281102a0c2418e831f10f5101e229850b04eb0eac2a5414f868a029c98486150a16053c3568275036e1c747c8414f868a029c984861508a6142c848849b28860e7c0a784070be24a8c18b830910f7090ca26929f0cee16cc37245f1862a0c7c951434589f2203a13ac453137e152c94e40a78c2a17049848275229e19042218447014d09d62e082750c2a1a941a2887b0c7a1ba422186a9261217c243dc45322a6494c49c45f18c2a1b5c2ac86471c664f1c223840786aa06da1a2c5c104ea1ab435486a526121854229850b019603941a2947d0dd22ee432385e5248e482432e8a37085a10fc221840d080e010c2748e8923c613ac0a5817d0be119b61a78a9c8be319b42f8887b1a5a2baa43dc8db10774b6c48545f190f6224c3f4883a868b1c6c38e80e5262109d62e086150a1642445dd8be30de222c42f883fd0486179402186e70dca34ec38e863d28b20d1421381ef04ea52f41914be388a6142c24d83ab0b8219dc372439f937e0e7a5efc6470bae19225eec05f0062158458c42cd85a60b34191481b809a027c40d4bdb85322e925ebc6fd0aed2f361489228978706d4842855722da16041f185cb0b9a4ecc5ce477d80da2eba2b8c54d003a15c414f82190ef92efe08d90f4977b1a9c14982de977713f43418711154217d42f7870b0dbe0c1c2d38ed90a712ee6012943c97431b8c01186e896e3007c1e6910a9467095c12882ce9307046c1638158914f061490088a68fe708ec636899a86cb0d9470d430d96e21bc41ac8fe1047609ec37790350aa20c343f98983021e4e524c1c3590dde2dc47f0823b04f62e844c18c6d146625925dbc359047609ec0fd86ed06862edc900818528a52ede1a186ed06b208ec4538d3d0fe5260e19f8982976b1ab4a214b85970a33ba165c32705950dc6029837096bf0d64a0044d989b22d7a1bbc6ef06ed094e03e82528a4f13f42934bb383064d4a2f5c58d0bd5205618788148b3b15a42ce4a6b86b229aa335c07d0cd52ebe03e9160905713e44154ba989f21c325d3c35317992e8e27c91d68a2b0d0428a481d8aa620720dec2a3037906d62ab81b496e30c345b84b9f890a45ba165c2e505950dc610a8370924740544914b9da32636ba5cdc30f2b012e662a894a6972f0cd497d4b91851e4f925c7c2930cb5261e2188435130d2e3622987fc97131bb4a514107820e097a5c1c32b069a140c5ae836901ee3dea4a8c32b026e254253cc34314f12dee34d870e96ef0c9c6064b5f89be104c24d4b5581462c1a5a8cb9b177e0a7460a45678742159a5a7c32b26d625425a5c32b069a2d1637b8368968748942904a4f8a0a4bacaa547d989de0cb41798a4f0fb12d0619585ff8a0613c41b381230f5a1ed40568f770f56067428980cb085a045a2e9c4ef23c90b265a082c90ba63722164c2c90bfe39625a0cea90bfe375a59fce25167b1b2c70a4ae5866a17a421786fe9503388c732820f19310b9e1738e3494c738541098e02949b3854645820f1cb126ae1c6847a901f1424407430185ca0c02411c50917b9203e38d8bdc8e6b13e4290466f82da120a26ec29d0e6a400215bc6db0b91074e18282da832b02440e4822882271a448bc407380e6229c15b835525ca08ec19c83190cde30141b9811305720ad40e391bf032a482c4078bfd11f62fe45c581d10632060c19c88d712e626ac8ec86a30ef226cc81987151369074626e84e3093501ce15b835504763e340e881d314c607441aa82b704760ce494c811325ca0dcc12d82bb0ab24f1c0838823180a4efc039835506720dcc08981d104b60aec37e823b056e3e34531851110464b9460293bf0e3e15641aa833906e61bf445e86dd0bfa460c29995809047096c15d85590dfa175c31785fc83a73dd40e980371c5d074615b8f8f06aa3e3411d83391f2a097c0e88823255603a49c84a4b937e232249dc1010ebb1d742894823867208ec12f835522f6157494c940720960194464411384760adc19c835502264b1c4538322901f019c036827a82270d5411d880f1eea0ce415b82a90646071c0c38bfd269e2ddc089827b137e409a407c2b70bca010c7c78355047624ec2968b7704f6292c10381af28051f7e41187df101e329a525c93b0aa205fc8c149db973e261410d940a930b31cc10f8e1492770d5415b85e500863e3401a8e2e856f0ce418d86ed0dde1bc403e82b712762dc42ac89850d2a22f42fe498586720c6c03e82b506aa0c7c49d825f0cde0adc5b8855906e6042c37886ef0dda1a2c23b813f180a261438f851f0a7211b42be83ec927706cc0d780c506360ce403e82b70cba0ad437886ed06aa0dcc49d871f275a50443448c4713b628de03e86f10dde08ac0f9853893b704b437689db02fe4e524edd2e3127d24ee1aa833906e61c7419c831b00fa0ad409682b702161bbc376817f028a1a54ab78559257a4e54623893d127e474c49d498580fa0c7c5b8825f0c5e30124c1c28b17fa1bbc03e8b7117420ada4afc9891be64cd24aec22126bd252e0a28f7892670d349678c549237354c2468d7a9053154c7ec48218a063152403c32d255d1ff61d082028fe708ec7f0827b1f362f5c12f47c79eee3dba3d4c4fb0e1b10f487e46bb8e56209c9db8f930df1094e12982590645182e2bf86570a7117fe16382c31ccd) (ReplayFast.packedGroup 6 0x2d6422781670d3e478c56c80231e9a0f2c1eb8f23197e2ee40fc40eb8a2200ec69981670e4a0d0c1e2403b807603aca7e44db90e622ac43a8fa1117d00ee288803b036d128e43c8fa1118500ee81e83a103aa142ca58903901d61444984816713e23ebc309803b099e137c22d842d09b64e04211888920c6039c34e8587261e0fd4424854882af3eb435a4155830a4fe2075c511207a41b469381b7074205b425086b10ffa116c22c90f305820ecc242819126120d6c7d68ccd01ce024c73e8b7f02aa281c63580eb0d3217242ab85510a76098c86884a302ae3762251cd971bea439478c415581260b041d9820b0392060401e83f30b7a1a6c0aa857102af055c02a84a28ae338046388db90ae237920aac1551ded39f6049835b28ea42d41f74d27a0da40f42888d2720ca06dc6e3c7fd08b2138c27084cf074212841d9819127b6204435a88510afe3f0c073809301d5349e28881b7261241b4832903d0a2200ec3e8c435161900ee7d787fd099e136c01d845b0742142ca589070807706443fe84e309c2133c30983a1076612145bf885117b23f0c0738017012603ac40e854907ca060401d93c51b8e05546938e991c26470473e41559e8239248e08f1881d731ac00b850b090a3c448d5803d146e371c07583990f9a1f4415f875102aa01fc08d8c6881d7365c72480eb1969371e6fa8dc7204231c2838d0630c36054434e823f0dd23b44a3a83eb060a06048718264a0db14443939039a07a144483290390e49419628892c8a0b31444393491d897212cc54787e9123941462889047889e40fe5ac8ed0950b24343f48a84854f0b94153503d95b240ee2598afaa0730d0c1d0850b29621ff425084cf0dae1aa4269870ea06b0c9c6dd4ea987ea21be1f78555072121264378ea9109121be17882eb10dd40ae31f8e609783140c5e05027a1e2129265dccb71976187c65c4f1196fe1274227845b1e213c2e21f83a11e1523be477891ca03f10d45844f75838e3dd2522ca4514862b243348aba948b41c452286611479407614b8535040d4026267917c907f20fc25a8842a00f14b42bf8fff87220fca7fdd44f229a0fca706ce0d079d3fe69458ed09fcf0a2c35892929fbb11644084fd980fa4db27e8c63d04c93f16055923f0802120a7e1d2c508b644241014fb988622b627dac5ad0b7214e27d7c3ab0d5212827cdc459093d3e668da86e4878b50fc7cc8faa87730f141dc4f998bf617cc2414f978d5a531a32dc4590cb53e4e57d8f91896a2c427c6c85104053df60b6917e8507071c04382828ea70e843a94f1382d63c4a7bdc5fb0d353db62fc8f9a9ed348245ce85b324652bb659184b315d93d9611d825e91df19a433088ee9e27058400a4f118b0e0fca785d06f02d62dfa77fc25f04c615448e64ea985ca212a623c43f188d3a760e38f9504c61bf495f4e9783fa4a7a0f4c34303d1307638883430bf22ae4340867518393a561fe8fc6985b19d48c94bb385162ecc916816506b623146164e7f916a0052733c0cb2459001e15f80068cab195489644d38bf6134a72cc43509e21d1a72bc32f031d1dfe3718ba10efe1ba2729c4e90cb2117a727cb6b07ed1d2e3a590449c83202c1a587af10f6179464d4e398cba3b3a71ac4311f99309619f8183051605941ad922d260a54746124e2f98aa38a686092409c1b087ca0e4df1838e08b436e82ba8e8f140c3a388209bd31c6c9ec4d3d8b821b82377c6ef1a7924961a689249b9337241c74c0fa13e115c88a40c38e96030c828915e97071fbc3fb8f8b29d1242e2e08d3a89930cb448542e79706303a152c1bb05cd08ce26487a504660a926e4c00d08bd36ee1a58fba9b5f183c1404dab89e23eea6d2c7af081d02e602680d30e5602e26bdc7ad104a0d9c368950881730cdc27b93b7031e046c01080b883af075c8e8831e9ad302b40914d5388a63102694c1c72425344e0fc81809a1f157c1c44ca38b4e491a650c33d232d327e9d98c190d0a491c35486e297772eec2fa85ef09071aa43528538870f05b424181d526720e1a642c32b25dd320e22c92b698bb48fc8b44c53875a080a628c38d1745313e1c5838900124202626c389202a157c383478d8f1a0bcca814c4985164d42623c3a104062dfc9a6845908b618cc9709193070a4b12620c3a113e125be282896e98770cb492f4c398cc2479261bc7ad2a9530d604b81808a1b14348f14c2f867240da613c1cb0b6e08c2612c28b27de1aac8c643cf9e0e330c1098e94878b0f1479383bb1e790f161e783c51e312c16a838b04983b08ec307930b0ce5306e0e393589667019c5e74b1b89f61c3a534c9e113823e844f54a6194c229a458d8669166530561068e5e810708340414c138a062482608c5f90c89301e01d944e980b10d47e64c038bae50ba088c11129a1070e151934703852ffe2bf86db0b8d2fee2ac85d90a712fe62458ec4977f11ac0138bbe8eb302b43ac4bf79c1a2fdc747820f19812fde10e821119092fbe1a0869a97d713dc4034be38db6159a5d5c20d1d292bae7838e75042238d254ecc5d049a331a51bcbab2692384c10b8e509217140c4994893886a1e0243dc4ef100d20561ae8b888be3072c7e0438788a64244891849c863f421c01d847e829f11d41c3925c814f029c30a84070a160c7c072814e863f114c13f831f137e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x463c9bf4a0b930e22ca4a4ce6116fa1b6c2ab918f09410d96011871d0a22113c011871d056a06ac1b285e70db62d6445994492696109462e858102fa172c2ab8b7c86cb2d644599449269639841b280312a4e026c472c16b2699235e47287e9141522ce27888d70e8e25222f3d06311650ad60858023056a179c090c35500e608ec38a871d06760484a019045001a51dc0ca8c0b0b7607bc2f285fd008614dc14b90be82430d5411d833b1f7e28347b28e7d0bfa0c8c29b85d7290e232414b8121044205840c045e7847631b447b835500e6042c38a871d067637c478885bb1cba179c7e04f11a8ee410c0608323002646d4a404df186aa08ec19d8fbf1cfa179e2f385fc945313c45148df111d128a628187470a261fbc514947b140937c62788c131aa723cc406cfa112611a760c28fee856b008c38a871d06760ad42dd869d044e2034a688bf5a39e098a406c2b50d3a089c2dd80230e3a144422787150676024478890488d3b0ad42dd86db0dba1444011810b0e2a0cec0d5869d279a3e1c2858a0d071a0dbc6a98bf5101a42425facf87002213fc0a48bf50301354e0e392bf1f292fd62858f8702da05e49b28f131aa637c41ff89ab9c0213a234ec2b50db61b7428880230e3a113c62f869d08a626ac0c09009094200d48c4847893571a7428880230e3a113c62f82b50b761b740bc90db08fd1a7628880230e3a113c62f82b50db61b74085871509fe1a740c0923f006a4344009850b084e05240a88bf48d3b008c1b78c5f28060cec0b681791aa637c4114819517aa09440608e01014a42b215ac0230e3a1c54085833b03560ad49e68011141a1a748178f9504be099473e82210bfa19bc29b829706de4c1234eca0d03560044a3b833b230608bc137806506de3e6419142b580461444a3b871d089e3ebc15a817f02fa1a7435686d7262e4d6234ec4530dca402434389aa856b008c1b7851100461c742278faf010e0cec0bf817d0d3a071c97482b505163e8a34ec0230a221c742278faf067605f4a3b808702161c547a8904328da004c11e83231f2e1b9434e85591f493d467a8852d039639f49f4831724c53d4634e8483047e3d4234ec6e5247e1a7429a90a511293ebea3b810b0676460c118822f18be096c942940304a203041b7832300263e667cc818102922ed47d1cfdf209a12827ccc16d223a3e627bdc50b0b7e10fc1d086470c9252c43089208928b452c4a24f539cfa099460185fc9ea339f41328f1182a217f429b89389d331b8c37385530a161b9c24d8fcf0756172a73ec2650aba097a720d3c528a23982700c4e1291a0c8a272c4e52702042a6e3c459291a4c1429c4a21886a28826dcd4b70dc9354e7ef86db0b0653542504c139826144c3f68f77104224824cac4351329349e2db949c9a270f5c1e58ca88047008c55a4c09957e12d4565411389fa044a4f8c6470c8a169c9044923a5ea4ecc49186a91739248e37186e70d12169c5ce486986920d2c434469f89a63062286c3f507e618f48d58263007241221e2c33f181106961c4855f124505d6229849b00d64242011c511036e008c4f883c51a2605d4229833f034a05140b3869f0a1a162c35a9465051e4c621e2c511262214440db89f10046344c28887270fca05d42298167078a1ff45ac43c58a221c9c22981670d3e14343fe858b089e2b6435a84b9078a2c22689c511036e27c401181451312059c9798d130a1927c628889f1036d2ece1a488fc93e32ecc9aa89f082eb3eb4a8e817493e327c47c94175867e0a2c1ad817524521e7c6664bb3a6122eca638c58109412ece4f885110e4e008c5d98a0693e3008c624827306560da401187af0e563dc409689f10d0a0ab40b392df14360c3c66649f1804628947208b12834b10fc1d0930902ce46144f8941516fe12849bd8459034a4fd44084bb38742060c19f816713e2371c26784e105163eb45d9931d1f8531ae537943b164d311e8d0826298830d0c26784590e163dec7ea48158aae171a01dc23b1029008e28881b70046354c01d8a0795b221ce25c8b108f2f089c33aced11a7e03e464e40238a22008c0db4275806e4112011c275004621cc3cb84cf188219d2439c0230cea059c623467580760b2ea9c8ad884eb00ec57d84b5161e3e8452d40e78bf22a8201dc0e7080e008c229803b1a661a7c3528bb91739039e28880e7036d078e28587970d022ae4267867504ea2e72073c03b0046039c2fc8681157219d45ce91930b4e1902073c02315f6059c07383a1087e1ff4a0a93d308b6024c96240e78966311201dcd33004600ec2299251080e029c285816701ce1a7c8f186a10d4a3f7c5ce949d156a297c5128a8b1336078c165403b8a2200ec0db457189662be2251cabf148e3e845664157894622ba073c1671f5e1b6c2d9869f08b22e7201dc0230e22059c623903b1889008e288803b08a6008c82c80e7074227c40db40e788a6142c288810b036e49bc0b391e307560eb407384fd01d613a2073c5110a1606dc0b391e3075a0eac229869f2612113c5ac8ad909722c241e2815701ce10747f28f530ae23d341e583d70c3e3c8c65f8f51109300cc89d4571a18e3e8c23f43c58a6214dc85285c70bfa3d4c7a6861f1ea103ae27e83fd07fe3f1c7f2847c804700ec28880eb0046354c0db40238a2206dc229850b0a22) (ReplayFast.packedGroup 6 0x1a7212ac2750742095213ac50b084a108c87683fd04e9095612a850b00460dbc081833b0a220eac2369153213e109c1ff946d056a1c7c74e84e717ae134c30dc6af171d139e131870f0396270c5e9869a856b427c1d683ab1fbe186c285842707fe139c5cc85c7127208ac15a8253052a005230dc3ad0756142c34f826304ca12640e4831728964102236c3ad07562d6408582550a16008c1b7810306761d4c7d6861b015a00b48d6904309e2030411e8c2f0dde1dfc13085e517ae11b4269855120ae22b45f28b248eff06d40e5912120ae53fc3f7872b18d5186e01181030676186c131826513860c5c409475386de0cec853861b0d3e00b4942817d0182412424f823d038e380234fca0d0d3d186e2eb861a8d3f098c13281c70392072c8208dc72461095612a8567282a4c9488e91ab0451095662f850b0206095421284270756432c34e908d1fbd1a7611788150451095628581030b660954211934d223a43b212ac103004616cc0858c5f06de0cec7ef816d0cb6060412a8c01006a1a7468a465b867605b40c0803521a2412400981c7029116ce11782290aae2b42241c3ff28d909d62c2861a83c7290423e412189fe030482191128207008c19d8121284a040a0a8cfbf04ea0982081c1210206078c090802306760dcc18881030a22142c0a884830efe0e842d694b10d3e134ca45448382a2048428885c5208d0546011810315b60484340833b06e60c449e085110dce1ba48a586a90d0a134c3398753208d040e0908023067642e408181510b824d2c2d385b30b7e0dcc188830f0356142c4918b9d0d4a116432d849f0ce605f431d8aeb18be3b44720951e82a3048401181030dce1ba48a594ad0d5241ec2b08b9c82070484011833b06e60c4418781ab0a162f8c1d0810308a6101ca6191e31f9e44740be8bb90906495c5758f531806511c83d41038a162f8c1d0812100460cec1b98311035642e45d5934b02a210b408183e507d623949e6825f132a27744a448e586760dcc1888f53015a23924eed0e108ce11a45fa91af13ba32641098e6497eb31946bb82131ad523962788a0b132a252428990e10fde11a49ae410397c60484011833b21722eac1d0850b06e60c440d586e90206032c9e68f871cfa099412f8391235e0fcca7a807111c9040e0908be300460cec85c8bab269606ac4ca8103042d0546090802306762f8c1b983110356142c1d094b1134e16e47da93c107fa3dac992842302a202249c349a7934e1ba25d5c5c517552f8e288844f17c52eae3738c1b17552f8e090903e97571b9c37489450ac24d62575d3cd1f0e47aa4d3c3ed0c520fd2241c4830cee1b8a456c8ad08ce11a40bf8d9a915b3c7c0bf846b1b21083e10788ad134e083463f8467190d269e63c846718e922b610c82131c1e119c703420f934e2bac10788ac95d739cc2338e6a94971aa401285ca92770eac2be937e8eff1dfc2a986d90b963a641d5857d09be113c9bf462980663b2a1e7caeb0c52085410d8e12842f0f3c7068ca5042e39d23aece1b0eba086c1068e848ebb3be41088e6e8c532eac72843a980ca016c11742b5839208aa090c023056a04841d4454b84760cec8f48fbe82430484314835500e608ec19d83a101d207542a5904521a200dc01c82610bca010ca36875d07e5152e28594b10476283473e8e01280e152c95141218c521714090809900fa08c2314c7150e3a37c4a0188f7209616241aa823b0a160e8430b94b103aa14e47da939103964aea1d4c2b500461c5438e833b0c52032c50f850b07420ea4038805b270e23962788a0b02a241bc216893a87530ad43148a1f0196239401187150e3a0cec278899514164f34a24934b1cc2164c36d85b907523f3c3098bf5270e114c0a591ab0bca4c9421685131a5a24a63f787f1104e1cfc31592771251231673089db230e23147fd4a1f8356008a3aec6dd0db616e42d682bb1b8e3f3a314c8e5056a008c38a871d067606aca2489952696040c50584f10742142ca58875d1cc210b42c986db1f6a144c7e7823f0fde1fc44288f530e561cfc30480ad0c522fc4585475d87422f8c1fa41038126022403883a109e2282c0818203282a116c21685872082144c3f8875b251a4862081c50b02c23c4c82083ff2432108c056842d0eba040a505c503123126564ca88b2929313c46098a1e91cb0ad42e2809906c9179e2968e4486cb08bc118850b07420fcc8d5845323c644747e742b580461c7419d8511056a0d9411d807306aa23942f38a4b14162524208850b2546152c5bec4e31c01292e11d86ad02da447c0c09115006a52e24a4c023056a0d94288871d06760d5447285e7141625242858b592962292c13c929d26fe137c2a54a4b91922df47308557280d282e20e8a4a92931444011871d02160ad41b2833b06aa23942f389870e2a13c40d589d50a261fbc1aa807304760cec285894911924a8c4df852d0d52101c2c18db8929303a428580cb0476107430c8617296214e473e89490302478c34e90e2929313c40a58f131a5a00dc58e88d491cb08ec905809b00624d9a2f3c44f11ee0d5462f85e70d5a07540b6911f2672060401a8d148bcf23dc1aa823b272226fc4724365856a008c38e851106ca06ac7c3937514162d6422785e68ce319c43bc45e7a8924d2c4a48e6116fa3c4c2f3855707fe)) (q (ReplayFast.packedGroup 6 0x10ac0be846d094a18f431b8f8d16de549c13144a5a0b611b6092842b02fe008c0be81ab02060cec9a6918700c2549c04d802d04c6097c5f9846d0e3218e4362951f090111b62e786c5130e13c423684b90a1912064ea84f1094910ae09281030046144432d871916aa120421686370ae240ac8c3842a8ae313c40d589d5094b11b428987ef104e1294915894f0e8e2352252c9430e8e231a240c5110cb62d540118719021604940818c5f090210c4a8f84a527321604a2891870b9a2c145248ad50aa6198c54044a58a162e2c73089db230e4d2c878816d14661292240c65b024a3a7c24095770d3a461c9cc8ec68903317c288865b16aa008c38c81250206186c31993990b0251448a99169213e43242e690cb0aa612040d585708c3704942788e9f0206186c763465ba0b62d6409281030b9e3b1c74f865b0d3b087c648465b9d3e049408185cf1d8e13c430dca1f0b671b4c236456583564dd2286c9470e8e2332236c94d0e8e234a12acfb909e22a1425c81d1925e1d1c51641258046040c19d851106de0744092805b035602640be8011205e4e1c829810b141a3e5412f822104aa1bbc17086b1115a134c38f42559c0209520fbc6b105c104960e8802306de040c19d851103ee114c0d58125184e2d54286846d02da1592286c5c309cf10fca3f446d80223e1c229810b279a0e34506825502f24d9432d847e824b06ac229833b024a05b4a218c530e3e1abc35884d3270d04960d58f8708a60dbc19d846d0ffa3f3c0318f1326ca4e1c8298a41030e3e54092825288db416c23642b5830212840a48bd923fd08fe22c86b483ef07440118103067614440fb81ab1f0e00449e683a1141a08fc27385c30a1908fe0d5850b279a3e1c1b7833b047e018c9b28a41270e3e5403e869d0e0213fa11fc3a10ffa12845ec9007045e252411441f783a2008c1b78103067614440d593cd141a16cc61382b502da08fc1d4822f1fb64e1c0fb861a856b008c288833b02060dbc0e881ab279a28342d9871916aa13fc2858f8702160ad434ecf1326ca02a44d545b3a79a00447c3844f08da139e0b6818102923a7438f446d8a1611b4273806500c60ea42d9915d0d39139e23684e720de16242d9461b8dde482211fc6390b5608fc1324525838e2fcc7ca42b5984e00445aa82551b8e38042d583a91fb50956285849f18a6531c9cf41d183a2095401182b50a4a026419d817d08a60dbc048817f0c3613341da461b8122424435786b1241222b411090488a4b074404c81d104aa040c2888453012205fc38f84fd0c350ad60e882550206149415a4753a8ca419c2d58c1a8a4b114c04c8091010e05f40bf8fa31a4e0e3423d847f0a4a40242c594648cb72d848db461b88f611f4346838c856b008c288810304aa0ad40e84483a27645d43874365806600bc23d42b58a160ad202ec05d00c2478a15ac09902fa424422790a7056a120ca1842b586de0cec13a806107560e843a982b483a30954081851103a20d94613816d08a615962858203093e0eac3578b9c86cb114c1b2816d0ff90d962278c5f0e3e13f41b2904309fa042c66d917086cb114c01c803508f5074612a81030a2207442b285c306c9159622983a106ca3f3c13a85b107ca429ca1883fd13de3f1c9d641d183a22b3c0e880230c36042c62f85652806030431985ab014a225230dc009039208c4aba822883a3008c0818511089e074462f425584aa008c1b7810306761444575816d0c360264048905b0c7a412411089228c3705b41b7833b0c362c9431f8c270a1a196c7e883a7047d2c960b6836f06760e843fe83650942133c27084e308b221442de8fe70d363004387871e847f0c5c11f82df0d5e14e230dd05b0e3218fc6138b550c0608bc0fb8b9d08b2186a575c25500460dbc19d851115d60264043817d20b6042c7d187190c7e18dc69392e9045613fc9258f8d0a160eac2018dc709d12bae011825502060cec5758b250c7e55cc2864b2586de0cec472816b02c2290403e81c703922f5482083231c0204947e74aeb84aa416c567c63f0c6e08bc7ef842b8a1610ac42890ed223a1272520c231045216c410449498b7a071c6e348e5874212843fe90a710a111b67ef846c8d3f4a9c56b4565a80608bc2b2853504110746a01810b06de139c29a83ab0aca15fc2c181d1032a08a48ff871f018209445c48013052d15961b7833b28ee08c48c190430182094400994ce84ab008c12a871906de040c288869f11ca196c016809928da410c08591ad047a0294617860322d2252431786330396159232dc65b0c72096c11848e58d3e008ca0182550e321444472802d013205f4a36810b1f46029469389498a1645a4090845923252396011869f04aa0dbc52088e512912906a018fa3030206548ff912a9293042c0118719067614440b094030a162d544a49043208238040904949a8ee06547ef939892470b8435888ac91cb170cab988128d3f008c12a836f0676317c0be817f0d3e4d341d588ad0442098c31792090d5e31722b8d4e7159e53fc3f78b1d0ae22b5a456cd2705b60a4c5ce469f98be02440438a0d1f46349c9a683ab0d3e2e74317863918ba4ba41158cdf298e094a40ac3a11fa5204e1f783f500721dfe2de839082e305c45e6469f84c609940e381cb062e41046e3812a89cf082434e446d9caa) (q (ReplayFast.packedGroup 6 0xad2090c4f114162f04494851281a3008c2888065292a0c54188830f0a160cec85c80e9020603440be817f010e026404892291f1a3e8c00a83ab07fe4864a188d27173a436c22c849f28ca2ae423f812081a3008c0329495067642e4074933d280606548ff80d0832b142c94a904d111d0346011851101d2019433a933d09b2309c28581ab1e1610b4a4a8315067642e49658103045e06542d580c1173a0ffc22c84e909d603445498411093e19d4216814b123a2a12068c023035614440329495062a0cec85c8103024209540a590910ea6105c25c8d4b143a034448644d98a1650c422784df07fe100c3fe849b018244740ca44818742142c031d38120de137c0318c52882f07442778b3a88232ae40809242880b191c32284250aa20e8411fc3ab0b99056e11f84a082a314342e440ed9e261ff2074c0ed00ca040c011833b082210740d58f8702a203a42b2805b205e414c9c38e7d1c7a0fb41c8817d171903a6011810300ca03b40a881ab1f0e1074208833b01d20fc41fa93251c7a16d41c8938702d62e32074c023020601940768151035603a42be85cd279a15c2074c023020601940768151067642e484181ab1f0e107420880e90c9244ec73087df130103a6011810300ca03b40a8833b2172420c0d5841116b203a20a8c33b2172420c0d58f87083a0dcc188904504ca0544117817d080905462eb857d16cd03b6076857d2596019408180230676142c1b98311062a054431a862d20f609942ab80372326030422c83ff09d220543cb85cc82a3008c032833b01da15f485c81ab0206418c85285c710220e847e785670942114c216812582960492076c0230676019485c850b00ca040c01180ed02b618440a88417081605f42508fdd0939105e19d8649241211641b9817d06224d34a0a8c532a4e4d9c04d415181da4d2c01181ab02a210b473088b2880b12847ee820282b703b408190a51022056c202840b2751101603280cf005a05f4a0194150135056e08190a51022418c03280230676144433a840b089e3f3c1f9845320aa4f02076c50b00ca008c19d837328ee0c3c188815b0c224fa40e5919308b203b40bf817d010e48a424e80150816104c055825b0c9103b6308822f0412500c076863118bd056e01180650a1606ac0819063214a20440ad92e9045e02640be8b592122127c6208a2882b716242a38209280603b20a8c0650ce903b619d8bc8819f3fe469f40cd819e033439b40e99d1a3d34780821509e216ca040c29f13c90196011808106aa08ec081833b0a224b2c032816d0dde07dc074815109a6482438f40e98102008c032823b18da23dc825816d03ee4b2c19d83550dde01cc08185110c2a1c7c37684d3059e19cc804870e80cb008c04092cb02061444202815102b61c6431785f70c7a2324032815100e60d5411d833b01d21394191949101da134427f93811fca41dc23f415b80460204202815125960d5411d81030a221c7c3768b890e0203b619d807304760d54700850b221213a420b88c901da411400694c7093503b607680e90a1601cc1aa823b0676097c24091150a963c4c0ad81f327f51016011808120961854011808106aa08ec965851102061c7c5c4904b11ee162419d80731c02142c30b840528064e4426c85f10ba214e47f686570935136628586ed0e02134c274865709b11746040802306aa08ec965833b00e6380428881030e3e142c20294032722412c30b8b8911ee16240d582610be200dc5d785390182194c32b83ff0e1e0404275881516b23a7c76394ff0fde1cac63586c90d9e3d52202c6ed209623dc2c4823b06763efc12f870112ba13a42028c5e83ef07f40fb4481801a072480e415184760cec0a8442b8cca247a1b7c45303c63f3a092c4f11159040637684fd22e1020624080810856040c288843f0e3e04042298b8d1f9e05e40be911d0c6e0f947304101804610ac0d58081087e0e84240836f085a0494081833b09e253fc3f8875b0cb6032c7c393cd020201c430d816d0942231435885d08c37008c0d5810309e253fc3f8875b0196040403893cd26961f4430d8e608fa3008c0d593cd09e20cec0a5817d26ca1f4473e825f2782277232dc511087e1c7c37683a10cb605b43fe8f8d0942133c27184591802418c7f38b7a8cb710b432d814b115b074425a87d19826235a34ec34f1781196e21f88e48c6f114c4dc461b8a1a17462e485718aa25112286c3a70afe1282252ce61230e0fd21f8c3f507de155480740818856008c04084a507e2016c28643f181020fc421544a5804610ac04083a10a160cec13a805b03561292286c50b067606ac785862f270d12960be906f27064e1a1f8c17d28290206011842b07420494288848101022d541f886330a1606ac78543f187e245344ed40818902020421583a1024a1f44abb8a1107e91206092899a810310ac1d0808104eb0e8413a442b80461444252842b0e32113a215c42b094a10b401181250aca040c19d85110e3e2d5431e81ab270e1204032902a894b008c286871916b20494215850b143e129401185652aee22ca286c50d08621444011812508561594081871f16aa0cec0d58f87131a15c44ed8e6123ce55aa2b8c639289e4122286c51100460494215856502061c7c5aa850b03561204abb84a5a30e348c032906e88db14c42e8442b824a) (ReplayFast.packedGroup 6 0x30942808733141e0d243a947338a021cca3a9c4f106563032399c435065613c46dd45458a8a28bc4de919f10d91516195834b06d21ebc395888f09de1d4a228ca2514be229450f857d067e092458980b390161ebc39584ef0696140419684a723ca21ec2a287b50f5a1bac573903329c60a1c05980af0f4a08dc2f6880510120fec3b1873308a204e250fca1f1149292e25388ae94830da43d78a338e56223e278888e9453129c57d4a1f86562dd43d78a1d8e5649044f6424b88960fda11cc4f70dd652ec11c824b0245284622583f4941b057ca3440b9869a202c3d687af1eee067405c819a929f0d344a74a0b801a00240bb48cd9416344c4664a0b878e0f441e98caa93e332dc1e08cb093df08f400a48a7817a4a0a39bc5850a7118463768bb71f1e037c453460d810a111c93645b3888e17e4156920101c20eb491c8fd30c1a1844aaf403794f216cc01b84470e6d279627e867b062101be156806f010a4802037c0bb055a3c4c9a5806f240119ce27e867293bb18545c949d58ed2031c7f293148523036c92441d3860e074a09ec291027a47ca4dcc28b2ade17249dd857f174d26ae08d813510350ca611a82f724e20ca240ac7111029265604a949a931b065409d861a930f397486e415182a2173a4c0c5bb039608c20cac23b032901be070806e832b0a0c0ca495d85e6240a3bbc77723b1253e27b8d1a847b08f490647eb8fd614e24a6c3ab22b11fae1fe87ea8c7b0bb431e4949891e1b524a3cb33084d250e27c847c9273523c61d46bb866e1aea0ddc1bb19c524a680a90170c91248e1f89380923f10f4992491d8a3e3be2484c40321a923de3768e951d1123a6a0393b491cb1274250845910225012339c3430e1e508c33948d7868617ec2a9870e91ab104ca6d48cd9e360f3465b48c98dfa49e426948c7881a09fa2a6c0dd00290efe08d83be86c7198c1798362838715340e148c5914222ce57b902913d122b621a883c911f27ac91e88a29053090400a481586821a1460c828b0bea17bc9f586ab1a791bc60f9941286b70904378416f85160d6c0c18b89047a0cfc982816e8fe30c5c18482b88fbf08ec535416f8d0a4c0ca1386ab02de46323e8c6470c8617e4391479786922a2a3bec34d12311d6e58987539a3627b239bc0e50c2a10948a7854704fd1c0638a8b688def02dc40d4407880e19da378c359206d074607281d08d9f144c216868181ca1854910440581ca18542238404898303945db426187420d440ce819b0196052c21288150982098211fcab90d0230b411f41a59ef64ecc0d289f10c223da2364c6ad17291a7e065814b0d2f1104a0a4675974a190a1dcc2311be60ee232dc719067a1a1460c934116ca0c3c9f54657a48a4ada241c03d0905194e0c294aa8c8b407c450463d869e321231dd16322c918de03e8a328c6b292c2e74631855e3f6230dc33f240917de3888c9e8be31c6c9f1435386a630ba110c22117b912ee36984ba8ba30d345d945b386863db22c4d341183915f60088b008acb08ec636454b8db220a22a3d27f0ef914ce07992ca89cb089c5e144dd869a4bb226cc3370ded12ee10d84dc8903156425d4417804e43d21bdc21b06f5104619f8bfc823f1b4408f43a995b210bc5864311868617e438742558cf61a3412a42b595aa10bc584426586960d3447442618a16409a12fced9248d09568c98938847f1c4460841d188824c320dacbbb154106569008f9482e710040b9412582f22e32068cfdf01a2080a090c581093500be018802f17e64efa081d4492695004600888a481d300cc1c840d19fbe5562067c6f128190306a1d8878815350ec41b406580be05f47d140239be641dc130401180ca00445e3802280c705ac629401181d2142c01181ab00c63c2c7dc80a9004606ac032801101d2142c0318f0b0aca4f34768833b21724d2c08184f103a24c9c1b98217062218ec13240a981d2142c01181ab00c63c2c19d80650022040c202842d018202a40be8f8d06e6549c5b7831104bd03065418ab927724e742a9823e81534cf405680a909e212e434f87ef0a26140c48640a989e20742031c0a900c60044011833b00ca42e40d580e9132a120421680c102fa2e3430d40c18182019407480230356004403180a9090210b44ca833b21724d2c10b861b07ca114c0a2847f1c223f3a060c065004606ac0088063015226541d08f87067642e49a58ffb278902a6032905080c7008c19d8065217206ac07481030a2250c426f84d107fe1444031946d0182434433a8039085a113c3fe924d0249018e99e80cf02fa1ff42274011804606ac0329495068e0c44105850b01d20cec24280d101964f3412f8f9504ca00440be817f013206d411080630bf2191c278842d081a2f048f18d531241018e288844f16b23a346fd8f4d25ba41cc6ce401180460cec0d58065292a0c4406893cd1cfa09947ca825f1f0e032c1a3850b217203a40818011045e0ea494a8bd9041203c483785350a6602a421680631e1617e46f984f10d2e0ee45e086c11211018e96590510bfa04047ff4011804606ac032949506220cec06893cd04ca142c07480111e1618ec7dc8ed08023164c01181ab00ca5254188833b01a24f3413280111f0e0d1c28580e9020641441d085b1024210b403141218bca032c19d90b9035604842f98ca1024a)))) (q (q (ReplayFast.packedGroup 6 0x491415c474783e616c4117413f827e00520adc15b09391aee19c94248ce314c429686bc8b67171411841a5954a10bc5634021804226240d28021144a02cc0d7889d04c313c484d891118aa1de49fe89e2831b0ccc11a83510dd61f84412882d105e1e943c98741050e2e5c9bc818c834b00840d78a250b660044452850318aa28743bc418f877e066a042c92b108e467c471406f8656140c1a582f729761ebc26c8f770e56219c7b740219602008451280b304c22ad42fb82ad123219c4436860d088e063c69481a50146022c042806f13dd063e57d8b13031e27b2306c68b12be05142df8097089630d497f849907e909862d9860d144a0d44010826106563e4c35d857d23723ddc7b7814b0ec6281a35dcf93065628941a886bb1eee3dbc0a58b8d140d1aee3d682f713d614966bd89e884c30ab43388525022619c416584470682140c04b80a304c23ddc3d682f713d919c6281832b12662292306cc090b662894558860d09721aea306c5030022222471789ce8b6702cc48c45258bf2229c2d9823d0c1a005219bc3370ce1063e26c82f68143028400a40e191c212d446f4021960228940598021155e244c070857d09e2140c156834b16f21eb43da8f770f5606747b785130196052c216934d075a4804573823d025a1492070c0b3144a008455789131a660cac2788503055a0d2c5bc87e70f5a1ebc2168f770e5606747b780cb02964d341d68ae7031e04b40568181012a022c00a920d062e0c24a0440dd9eee02e64c581808043008451280b3156a246469980b90842257a05cc0dd0e8e038405c474789e20d2c3ad40b9865613c406a850306961f9c1b4842f0172136456b40dd8d0a044c27880d5114a0374399c3a916b909d6456851281c3142c15693b30742110413a809701ba0fd4070932516d63ed490091ab22824652292c0150116060206ec3a1088209d404b83ef01c203748d5921d05750ad6412882f1eee1d040cd9385276d035621a87468043289429282b515560d4428184f106562b9c1b487ad0f5e3ddc395819d1ede538c06980d50236008483c84b515f90ad6512852510120ad43998923136e26ec25c8b089377108456949b786560d4434fc69f166a2d1458f469f8a0612d425c8b2115ba35ec7bb819d0d3e3dba491c3510a0613c41958b5d15ce0da421787ad0f5e3ddc395819d1ede538c06580d301aa052c08d80210d2e41e425a84d915dd02e656f894f01711cce55884b509722aa435dca9f0843114c28583a10882025c1f7838301da0ffc06e8422856b14944048421056a2c2408984b515e90ad651283510a06044c1958b5d06d210bc3d68f77033a3dbc065814b0d2e1ccc15a4525816624440598a25101226dc47f891306962b9c4dd852509722452292c4532a160cac1b487af0e56538c0568ae7025a245c68d86bb11ba241c26885250742110404b89229377542ca7991e508d6243a4dbc0b3122a044c25a890e9357129c2be4989835e15f232cc3390cb2530a462d3351312421c48588b3932a0254447d11d24a921a6278834d0a061fb443487ee90f716fc508486d8d5a05b4a2480950b824e8c90948699eee1cac5738f6f033a26aca714867877e067242dcf77131630d2405c72b1b490efe02683bf031920260598d328ec7025c92a475382da1bfe35882e10b1e128232cc30f28dd181e010881a8a6b14d4a1b42978cb20a5a2a2c4af156110860898c08816706ac0598ab4847f129c55440b3835202ca0b7c2ed1461059e388823e816728940b380b310e1059e0b780b314b6059c37f40b3884202cc0b788a1095e12d458081131135108621080b302de15141a5857d095e15f428086450ec515162be90950a1f12bcab34421816605bc210850f09e23dcc25a89e08a1f181c210c50f06562dd43d7872b118a13c4195834b02261a443f2814528462c042808c0d1f76151421680a30c5e12b4445847f15aa0f742104733896a2b82303c113095e2c022a2cf7313ed02ce05988a488a312bc4504167895e15f2059c16f02ce15f4139834b09de14041968c0d04920cfc0594273895e2c3a0b3c16f04e613bc0b38b01095e3dcc4fe4167869609cc2e9865d09de0cac1b487af0e56059c4598c39235227ca0b3c167028a2e34abd4357a48227ea139c34b065629020b7c8a506ae15f42288545140214049a0816f04e61d4c51545458afa14041a587530afa151452c80e7094e294a2a2d34116190d5e452860708a2151421a84f1137a1dcc1ab8e6704e515161a5854509e21dcc4e345458d0a0d041a5875315ce14040968b0105760ae41568167061e1512303c60708a221c444f87110bee1f945258b008c0f11443038a050e662c0440489bb24821cac3f7850109e2288428948098d0a205438893e3142e09cc2808763865636aa399c4f10bee31244dd82730ee5181e22886070dff13c47b989c08c0f0d2c2788ae71ee604b43038b01095a279c342871127c62762303ca1b051a0c3c34282bb02ce15160c080311999114622885450c0e15f443887331409181e22885450c0e216c43b886708e63e2417b460788a215143038a03233e26da303c34b0c0e13bc68d89c68c0f0d843038b750f5e1cac92089c48a8b151461287630dfe21a4196836925f21eba37fc32d09de15f428084350dfe144c2f28c9b0fdd1d8e2a2857d1146) (ReplayFast.packedGroup 6 0x1bac28184a709660ddc07283370fc2253c3c08825105e10b43a082b308c61d141fc8b010a16108c1d08aa6866f136419b84a708623a94560443181ca2abc7b7814b0d2e2bb220fc1f3048606bc45181af115e0dde28184a70966227415681ff113e1f842f4882d17ca0d3c05682b5116a161c44c435b847e2aaa121d4fd04860c5e58784b51651090e288871f0d760c5c1218ac2862f144438f86bb066630241a6894f0d3d090e4a78243163e129c5954243896a12bc58a41f384862cbc0f982e7048614446048339062e1c7ca12431781e6090c0f982e718120ce4a1282ad0596081c051424383e613c4121831686af2c0418fc4a713e50c5e18b89ff0a06279c21a85130fde1cac41393b71f0a11ac4f9431785ce1eec4eb42ab87ea1554a03424383e6090c3dd85031f9a10d41558b01094e2c8a155c1f304861eec2818fcd086a4ecc1568b390a063f3421a842d01e62f842f288b115da3ed41d0820707e9090e1738ab483e7010446e8041126207cc12187bb0082467c489424381e6058a0ffc6ad1ef907ce02094e080d307bc9fa405d80d20174121814528461a448e282ba80bb017403481ff16020ab40f988bf0972081c44b41f380d2090c0a2805d03fe2c04966865d008207cc41e8503055a13c4071882f0f56144c142c207110d07fe02e845083e7090c02e81f300d221744318339097255c4103885e80bb090c0a280690a2201740ff850302c60ce4ab892cd0cba4b6c1038b051f9907fe02e8243028a01a40208d33067255c4966865d03fe12e4103883a83ff4b6c496405d84860514034828502c60ce41aa81ff2ae24b34a0f865d062e13c43b182ab1602114c103850b018a017445a801506ca13449e180cb13b212e4218869d13950aae25789fb13961ddc7c24285848607cc034804111b2238419c84b92ae2081c46d424380d22cbc15682cb040f1bc42c341ff867201a4145942083e70d840b141a38cba4b3209dc9a5096a26ca07fca91096a2a6a070c9bf040e160c1fa40698a220104034831f0dda20640f98179034604ec07080ff1cc2173c28685c90a621a3c2a886b52012068207fc9bf055607fc250815b27b65194266828f285903860348145165d01a6288804110320c7c09d81a3036e0a141aa8181029601a4089816b06ae3984a0b900f04fe090c27880cb1a5a038407f883e86af26fc103858313b6421c1f982ca850b0d54376828b02d247f485489b927de19f47308bd51d2d068e18f8511008220641ab413b863e1bb428880411032068c0a281f3165e14440db835502f2050409d95170a1623941d687b483470104278831f03460604142835b02260ddc0a5841f135e10d442c4243885a09f418e8bf30486421c9968b58883f1fa44b9437791a212d4469435b8a22010440c8068850b0604376851110320d64145851523fa42a40b693ef237619f484381b713720a1420f83f706b6491494f840d116242645b9885286b707f42c58ba686af2e040db431f82c60d5428880411032068c9d242ab937e1174103406994165024187828d00d10a161f993b083e70a2c0b481f3243901a65058177281253d403490ea84870d045cd9409217e50a210bd56f0b9907ce0c3835a83470104288881902c6028ca1241638a2201040db415d869e29ca020c1a9008103be1ab88be80834b44062815d204a4cfc45a817d22ae4c840e6804101de1a2c11885c52af903be0ae9025018a22d48ab9321267e05f4020855f039a2fcc98480ef06ba144459782430cfe0e0c1428daf20d225e20aed33f02ba1fc49f0415d83560574812817d063e058c99f930901de14440f9841b09fe13c4344867906ee501c0d183fd0a72085c2d685a7179e25e210bcb010a021b9c2f5858b042e0aac212431f8a22028c39242ab885a1d6c28941f3818a4094984933f116a05f48ab81f305760c7c59741f383564c2458085010d6e40940b1933f01de05742888723018a0d741358b2f0ec60aac5f98285137e081c2c18425085a07cc25685a0855706ac9848b2f0ec619fc3498b010a0240940b180ef02ba1444391835d030601f415882ab253e1d5c1d189bf179e085ca8f81f28eaf21449ce95428b4316843ab8f6309163cf20edc2bb0062076c8b987d58ce21b923adc7ef0e562164920894084874c243b18b2e83e713c4121851282bb1bb41a0815d051605940b491df20be09040fe921d0eb505760f9868502ba4c8481291570de3031445a415d83e61a141a0835d01de40940ae81630fcd07ce0f987d506824cfc7f486f1062e1d6a3ead309165e1c160a286912599090e3fb87430fde1cac42c9241126e24d4598893c83e70d0437681ab06ba144439387e52612090c06280ef204a22d48ab9321263a1a3c33e8317280e0a140f987d517f61c140d148899bf6123c7ac47999bb2123c773424386820d7428880ef204a4cfc9f0815d02c605f418b824104862fcc3f3801527de50a4843867d280e09fc91089bf0b061e62436c435085e225a416c5031126221232bc9bf1fd511762c684a0811b08bc11881f117aa02341178015255654140f990bf1c66117432b48299bf6123479b45a1994a350c77b85a119f9023604695548b43168478647e7a7221ed418b94268f6b20a49c8479397f23b9a2d8c5b10b7a14e23b1c6930cfe501a0d1c18303451d6e1ae8183217e)) (q (ReplayFast.packedGroup 6 0x38a4903405d85320104257802080830174020891880bb03fc02085110a060174034868b0836051c0a6817d01b6052c045808d1ede3ddc3f680b102ee004c06384f10a2610b489840b18d1606bc089860d12be1c94987408d85560172045c1450d161fc406f81f123de09ec18794c280d301a4064829901fe1184045406980d2032407f808d03461c1407f408d80d2032419584f1069a017405c850301fe118414c8095011a17fc11181690df21b444fe40698192017414c80ff08c201a4087808b89e20d3428193f70f5a1ebc7bb872b1ede06747b894e3009a046c05b80b120f101a6034808a821f02e402e829901fe0324281834d0226043c7b7814b029a13c423081f30d9d053604a9254821f0cac7bb87ad0a4a0692064c0ff00ba06bc064810f01165532064c05d035e5534278810f00ba02e414c81af0a0603fc089814d02ba03243674169904a20bc7bb8741033103260c5846101921fb20a6c11303a103263f7814d0191043e02e81af021e5532046c0db012a1bb41a087e5284640b431786390bea1adc18782910119043e27880ff00ba06bc04a80db139e02e428181131566057455884b906660ad437c86d10d9a3a842e18a9e8193073c3f640b981fe0a6405c816903ee043c28a81a308c209ac06441a389e20cac1a685030532051423092cd0cba088c37c81a3051e2092111c31713e907ce278832b069a140c3f687ef0fee3ddc39587431ede06741df955b13f60bd449f410f83ee0a6407f846104d603240fb829901fe0174111832b069a02e4079850308c209ac278810f03e63dbc0ce81a3077d088e07f805d035e144411141f782d201740d7954c82d302e414c80ff00ba03cc135811301160a140fb8168856713bc1a6850329760a3e0b187c6834705143ba8831034654220fbc461019105a6195834d09e207cc7b7810f0a060d34230840f0f5a1ebc0a6c72b02c5043e281834d03e606747b784f1139a24fc175814d0246181c573408b855a0514145835902d205b47be81f7259a06043578693021e022c0848e330a72005414085dd01550a1607f805d035e044c23089cf15660cd41598825105e1d0414c81af09e2140c7bb815d0333066c0b1cf7710cd02e607f805d035e0514288809503320a1406d816301720d349fb80dd0f5902e61a681f30171036e14581ef234a05a4a64801501b6090463641638a06058c0c0814b051e0acc4128f7703360d3c53b84af14f90ace2398aae851f2b142578ac8850b06bc111c7270fc9066602e809501fe051408980690302052c0cc834d1ede3ddca5d81f39eee1eb498081a593f62cc44e6419980ba06bc07f81130332140c0a284f10a26273c0d2833503e64ccc23f84211be507ce32e86f9104a073e7bb815d0335069621081a48333140c3f687ef1eee209c7b7819b069e29ec53f87e113910176288804101fe017420d81b7266a073c0a2868b0fe2051c19c835529860a3c14681f281df052ca338b9e80bb010428881b709e20b2c1aa833905660a14580835b13da017428180ff028a144c257842d03321dbc41280ef01c60cd432e86fb26660ae43f885e5039e0a3c3078643044609f20cccf770332476454d4285808214440db84f106b6140c28982cb06725094156828501450d6e4f687ef0e564904452433796020b6e25789e883330a2c1ac81ef234a05a416d94c9002a052c120945b03310c5e25789fa85970acc02085110e3e1aec0db42b381fe010428882b315b606da159c0ff0d22051402e8147205a4ccc3f8830f051e0a340e781f3a80e445414041db869a140c28887ed0fde3ddc395819b1ee2052c0968181036e02540ed40ff81fe27b20b1c9d3095e274207fc041123207cc0b1834101fe1a142fb88150e220cdc38486710bde1ba42e0860b27d503fe18b82b3066607cc173834d05962c9c45780970bfe0bd4176813b24f603fa18bc1f302c63e4434285f70e224f8c25384b315d10ace0b181f3062e0acc554431782c607cc15983170bee0d6a19bc3410e221a1438584cf0e121b8495b8ca2862f058c0f984b515620ace1a08b8083e70acc135829903e6032617384f1069a140c9fb8ae70f5a1ebc7bb872b1ede0674064804d023602dc058813901ae1d543af41f3856609ac0f942b3961a140c60288a5055706bc55a4243896a2282034c35900d107ce173834d09e2140c159416382c607cc02088dc83e7090c0b181f3169627ca0f9c16303e606bc4eb41f383e6058c432424382c627fa0e8c1af1565058e0b18041122e058c0208921008207cc0b184a70966211c0d794e10486074448642439202136449293f683a3025c9d981d108820e84155932482c7090c18b833715f2090c18b8337094e12cc0b18af315fe025c2df8a11049607fc8d58231137e1b144cc41638f76058a19bc50309e20cdc1fc834d29763ddc7b7819d06660a64a6c83be87f31eec554433789b23a943dd8ab4862f0cdc18b4377896a2c3a19bc33303e60cdc1bb816315520b2c1a68503012e17fc15a8f850da22c9a1bbc1af29f90cde0f984b509b20cdc7528ab0866f06bc45042438a0607cc278826b083e090c19b8abd069a3a943d687af15ce3ddc3958f6f033a032408d86f6866f140c1358ab3069a0ace75287ad0f5e2b9c7bb872b026a04c47b7819d10360322121c24305662c8c4a78abe8567) (q (ReplayFast.packedGroup 6 0x4040468041067a1c6427e83730e16489c1a3867b248e16aca2c858f09020ee4323817f085a499c23d8851019613c45e040a9970a386a046c9ed15f6023407f80b9015242744178741248102a6054808d06ed02e602084b514dd02360c680d100d23b3c020865d09da04f404683350df220bc3a0924109da0cd4767865d0df220bc3a080c0811b063406880691d9e02a438e80410b7e25142b0855f0ab214ec09e80b91186129c58086c914e2245c04686150c81023606286bf0766023408180b501d633a4686837119f9034605480d101fe051c2818fa1180a2ce20a3c5030082301453640ff808204f4054815681a3010405c80a911e602e440640a980d202a419e818d09da04f40a380d1096a03fc91e876f1eee20845c08a2c81ff140c07f8069018a1c6476785bf016a04dc7e68cd3085a05fc72740d1896a04f40c680a9094e227445080690e320cf40208b951d9e16fc45e86c90c9e1aa49238b87099e133406893e703b20f3c42c4147827a06340548147096a02e448a84a700d21c6406280b9016a0cf45ca8ecf0b7e22f467e864f1a1a062c36486a9248e2e1c26784cd01a24f9c6748215119d062e05c826111cd051e09e80b9107902a60a380a90172062c0ce84b50a06407c7e6419d896a249a0c5c147031602e405494de828f04f412180a9831a04f405481010a0602c2054c069008202e40548871094e22742818715067a13b40a38513085a06740d180991f6217147de83f50d5a41ac7ef822c83470764a498858833b01a438a94628153210427680a90e561fbc6b08274831b02e409e84b3031a241c2818199910e3f320c6c13d1119062e2818c04828f51ec3f7413d835e01a2075c0eb1f4219b2075c5031559037e7c589b481ab16fc12540d38bd22c4a05bca43095e28fa053ca3d096a290a034cab5065601a40658aa3020101be0af813c80d302e428881b7156a029c0a380df00d2040405c842121360ecc132861d01e62894037833709e20bdc5ae8ae70f5a1ebc21d8f770e561f5c7b7819d29c6013408d80d3016e1cb2037c097088e01042df824b265e41ac1d183a5242608148f8899a80d3051c05380df0202281c512804100de2b642568b01036a2ed45898069151501be27889c1149201bc2568a5d036a2952053c14701be010428880a7012e112c08b861508424ed484f915313aa002c009829116be0c3c34085c32316036c8a787230d6e1bf412f40a7828e037c288844713ba1854212909f22a6163c834806d014e45a41ff80eb13aa1c8c06a8404828f051c55a415d8e761f120a3c9ed02020d347528b5d15ce1eb40968f77028d052627e847c828f3dbc0a58c350751043e26e814b169d040605c891881df036c06a40df956a037c07f80ef15f503fe0208a5e81df0d344a840df81720104475890f28761cac3d788dd0efa4fda06dd2130b8219d206ac095022d03260a481852251031e22980eb020102e64f684f101723ecc7b98773144a4b443cb40b983522292058cb0d180a27b2046c0990b8a08b47ef83f28117373c2468eb8810b37e42468f3480d30b941448349065a08e44f6405d94161da47fb80c6808302c4034829900ba010401080b3010a231404640858532010401080b300d2021404584ad00ba1444392808d0d16106c987890c81170a640208021094e0214045806900ba02cc5128921266a508c0dc85e506522412058c299008202cc6998085835e0212046c4a71241021614c804100d20174059808d01621964042893081630a640208021094e01a405989208117022c034c4f100d202e4058805d053201040108a2501aa036c46284a7019208fa06dc299008201a440440c98656032206ac2990082008451280b1017201a4253805d0a221c940c580c90d16106c987895e819308fc59482f70ee20aca034c0b9053201740208021144a032425381af06720a2ca618068819302e402e82990082008451284a7019219640d7806980d222ba064c299008200842538339017202c402e8a2501924cd4a6181b9050e06bc11a835101aa1bac19a83030f4a1de43c791d9240e2e5c43f40d580d2230a064c339165201a40c681af115102e602e82990082008405985110172032418f841b121622cc0db40c9817202c414c805d008200842888725063e1a2c20d84ad261e277a05cc2990082017401080b90cb20c7a05cc041144a06bc43280d513f102c627880b906660a640208021144a0174253823501620d442808afb266a106ca11814d037217940a5819b0ef21e4412740b9853201040108485017214541ab40b9811a273c058808d00ba1a1414c80410042140424280b303b6144c216831f083640b40a6895f012a0a340bb85c500d60fd2058c29900822024046c29900ba010401084850e02135438a8bad0d0a1bb437186e9004a02342e0865a811b175430085370bb60d4c35e405d811a0a6402080b300ba2452046c4f10532010401084af0162023451280c904e601bc55840b1835e0a640208021144a12bc05c82da811b0a640208a25011a008434894230bca02c40648545065206e499940c98532010416d8020817301a445040b1835e0a6404685150d2201045128351028a008428084af259a03bc0cd8f770fda13c40468a670532010401085010c8a144a046c2990082143c010408b8532010405988dc80d3) (ReplayFast.packedGroup 6 0x13604b84410eb2045a011c08d006e02dc07280bb0a0613c4011804d017a0ea4289404d96162d742178ad6804302b40108b5d069a0cac06b402196ba10b401b808d009a008404b85bf10f6029c06083a1131e129c4c84021809a036c81d8c4515c2129c010404d96ba10b4046803701b602ec1a6804d012e03542df887b16820e0c1c080c107460e945ce8fe5002a452c61a815f0146052c1048f6f132a1de406f8964809b00dc06d895f15b22c4c52f804d0f5e12b41808b01176a2a2a06dc34d065600dc0468b5d085a059c06bc3a915ce0da4096885b0f5902f63f7872b1ee21fb47bb8f6f104e0d34195850309e2035c7c2846b02c5029e4c085b31f7a07241c8402384760d0c053868303d213f47d580231fca040c46483af0c32214205bc0e50476111c917861501dd02b60d48918809b02343958827163a01347b840a786861a0c011847e809b3e146f99272806f13c40468037012e013406e80a70882039408b81af015a02dc07681472a6e2ac205bc1af014e2ac401b809701ba029c0d780b71512051c5a082e514b502de04680bb006e1104026809701ca045c05e823b06b209ec0fd801500de06bc05b80a701ba1fcc53780db15923e8455d40db869a0bc45a040b7835e02dc06d808d009a08ec1a180a7006e025c28887270882039408b80ad01d604049de898d278203fa080ca8914b613c472b872b0f5e0c0456540eb868613f47ea870b0bf617cc33d88e91f8d02de04684c10099029e0d780a7156a0374046804d006e025c1a6816916820bb417a8a39131a25ca053c0a701ba0234026823b006e025c1ac87df01da02dc251806f01d610b409140eb8a0613c428987ef148e3e7456640b7869a05a45a082f512c9029e046804d04760d0c01b80970a22040405b80db0e4e029c07593bd2782263422080e501ff48848078bd081d7037401b8097148e0d340b78b40814f02dc08080dd011a013401b80970fbe1844053834d16820bd409d40b7820202341a180dd009a00dc04b851109fa03ac2a087271faa17cc8cb80ff020e108405b4107869a2d0417682f50e8e254a080c0dd006e025c25a8169155200dc046804d0686144427e80eb0e4e3f5438585fb0be619ec8cb844101ca23a207fc23b012e0d643ef8bb703fa3fc408683f104f903760d781a9122a06a448280dd01fe023402681a911e60404076c33f0476104403e81070619037607f808d009a06a401b809709e2130447980bb01ba23d414180ed032904060808b3111f9040608087ae81ff06a407f88fe81d708ec2258a7913ca03ac0e585c30c1e1f4207fc0ff096a023402681a9047600dc04b8921021e0d6403784410247039408b827b03f64802087c5d106c624c207fc08d009a0bcc0d48037012e13c406ec44101ca130408b85d11ad1036e046804d006e144406d404d835e013455880ff01ba013451140ff809a04f206bc32f0fde1edc3fb404d835e03fc01b80d7009a2894257818301bb0d4401b809706560da457387ad025a037206bc04d035212bc01088ea809b06bc0c58037009a0d4425a810f095e035a087c503065e043a06bcaa908422aaa026c04d035e0632026c503065e13c4079834d05e6055c26e8123013e013457380d7026604bc398418d896a284c21084af142905a61a68168831706a425a890f006e06a425784211221060e51f84210305043e04b82f3021d060e25a8a3c82d30bcc5a041578a060d344ae4147869e0d3453e413d83522452094c2e512e100de0d78129006e2a9c0d48733121904a60d781a9006e13c425c8acb166e24bc195834d085e1e6a081c4fd08fa120c23c4037835e21cc0468103035213c401b8aa7121a2bcc578832b069a140c3ec84b514a205a419f93450da224e201bc08d020617e401b4103835e21cc08181a9154e24345798af10fb204a2081c873011a06a4553890d15e209942238103025303fc52841038a060cac25a82f3095e2b844818ae909fa032c12a8310820324c498388f281b7025c223861501ca3f8408b83590d0246142e180db0fa103be1ac86812426071c07740ff895e0082076d21d0c3503ae2fc867281c7116c076403b830600ea034c24900d1008614c802081a304a414b40bb817608f2060c20b094902e62798c388163009c0e1408d93da01a604681010a0602e403480c124821dbc7bb8b11095e2c045c6814b02da066c1a78a8a80d302e403480b1035e3b3c32e80d125b62292068c069011a2b6c58940b18202140c05880c1827a229205cc101027a140c0cc813d111a040409e80eb01721bcc08084f1027a140c046806901821c745d0865d0d0e038c41787ab0a2610b406885c117be181432440d180d202e409e8101011a0104060871d095a2c042818e3503ae0e1c43c8859054a2212060c50315ca38d444f40b98202140c71a813d01a2030405c88a2818304042818e35027a228c06080d10202140c71a813d00d20234020833d0e3213f490a80c5097221d442a836b0375030606881010a0613c409e808d00d2010456d871d174203fc2e086e728b2163433b8bdf085a030207fc1010a0638d4020813d011a01a456d887701a21c7442b81d7054a220c2568387160103460688101027a03ae25c85031c6a2302068c1010a0638d4046806915b604042788503027a22ec43680c18a2628cc3f740b980d2))))) (q (q (q (ReplayFast.packedGroup 6 0x207c0d682058742106420994a102ed07a641c8843106e21142e88362833f0f643218b0d01e7413c10281e8815b46ac03e803f24fe03cc125856303f2060403e803f24fe03cc002806d0a8e067c056910908a611bc22b817705b21b94072c0b7114102b601f806d015a03947ef40f3800a13e407380e5007e001427c80e700da3f7c056c06f0a99001603e803f24fe37cc1ec856303f2001462f839101e602b4036803f0ac60e4403e927f0b1e07e46f983d9000a317c1278fdf00de410422a84710a7210740c092ad04b20b32127d27f04f2303c079d109016713e402c40ad8ac600fc1c8807d24fe07e46f983d9020a00140598c5f01e60ecc105854720d6495402c881f015a09e4aa78145181e11f2056c19f04de0a64230807d1fbe447416082cd056202dc17d87a10fa603fa052cc911926188c64b407f9bee123c7a54005807e00140799044800b01fc00280f300fa00fc93f856303f246ac0c0952b014a11d203fc03f0ac607e46f983d90a8e04e400280ad00fe1064102d04f0c46189476e41399a6e324c07c8ec6815b2e9492a929080ff10641024005820a00fc2b181f91be60f6405683b30416151c0028c9119261b4c1c8846101fe1f4c40085a30c3a188c3128c97192a175c12d8600800b041401f856303f237cc1ec80ad0766082c2a380051d8e34d402281791afa445c3a68ff5073602ea002c105007e158c0fc8df307b202b41d9820b0a8e03e469b81790da6344400d839108c203fc3ee87e30fa61d843a8880100fe168c002862502722f6c69c40ad9d3e02b4645424b88e244220ecc1d913d908de6a0823718c2333a09bc977026e2552121ce891a1d08fe11490ef05c108f646683f715b108e60308403037a0ec20ffc1ff289108de07c80f718ad068e1fa81a315b1063e1b487ad09ee1e343d7872b1eee063c9914235899e135a116c5071685088e44d80b5816a2782104c38d133e0e2a102c643161907f668f8215100507ee38b88b68023004452d8a45069a2bdca1d872b0f5e52d2008c1b3002106de0d581b683b735fc3128d808147028c0ed89b083ef14c435941f3a15e38720f4ced30c423b520f2c4fb00b1076e37980a3134219a44b041d9816a22920ebc581246d074680b95788393072462841cf8aea449a0e5c33f068614d20e4cba3007a3de20e1c389202a099a0dec4f922e106ee28f8b7e836b296c1728a88825f11a409741af8e5e192c1c541ab835a01620d2c50901a9068e0d183d307a20ef465941a393e20f5c1e18f2e833b39cc10880dc833713ec46b41998dc602fc3744195a34250ac1c541678cc60cb461d84dd02ce1eba0c7c505031d063677094d31db5062e80a8c4683071c5c3d440bb8da603fa04bc0bb012d034e4f680d3161905a60478bd5063a0c2c02185e524f9059e26391ec82cb0c1c9be416390164eda0abc16d0cde07fc9a19448829f0fa4019838e828f1b4c087413d849a071209dc46b037a404c083413388d6105a097c3cb0f723edc086401180222982091c0111851043e00887bc821b004425e4107802212fa080c011098503fe00884c481df00444b640ed802226b2075c011086d039e00888b8817b02f47bf40df8436085470740dd9d2639341068f0281b71b94390400f801e0ffc0a740d78aa2452206ac4fb0e261482068c557044e172a067c0111605030600881b1160d02f60678406817702ec476866111e102ee331842a816f02dc7878f030d963d7a05bc65d0d863c3c3688f048167322c74f80fb19d502b607c8d2e814f3a8474d83cb00223a8474d8d770f7211a47eb40a38146268c331895a814719843328962812f23bc496408d8d9a1b4475040738d4e2e3a034c011132501660088b0680830ecc03f403b869649d490340218a0a24ca008c05900760104046935500e600441a4832b09e201a428080bd181a2c32008c03b0082016411d8021002202341ae8097151501ce01d804100b201cc55a4097867e30948ef8165162e3f2c9d0408d80760084020805900e634ca01dca5f004213c40348501011a025c01d8059162622940518ab506763e7c45e87ef133a2c32051c0690a02023402c82e7014e24649aa8b0c807700ec19e805906aa51c404bc069095e2c4201dc02100d2028c25384af015a13c402c808d1622162448c803b01a2025c27e8683267e11f204bc5011496025c55f8b2306922dda056c0a300b24b4448c40a3956a0b9c4524097894e2a42034c021012d016651280ad016602dc19884ef0dd600840518b0100d2140405d8ab5069602f45ba9035181a1eb43d78743100e174c395865f0cce2b9c5f88133025e0a6c05780fb01ee1e9411b85ed100a1ca429583fb03ca0e54265848700b102de05680b3004213c4046857d0a0202dc1a584af145202f45bb8b131622039c58640bd8042229205dc1ab015902de7d980ad8042246451288a5011a15f405b80ad095a2c4c25788210ef2209c58880bb15b238e47c240bb9626132455a40b7811a02dc056857d1526039c22882e70a8902de57d89ab011902b648c88a5144a396458640a789de10d45c185128147004404640978afa0232026c58305c100de08481ea80470c1c41a4021835e2ad40568021004603941a6832b09e201340468037016e09ac28184f101e62bec1d488690a25008e01080ad01ca0d3419584f10046) (ReplayFast.packedGroup 6 0x386c2058e2104be385c01992671066387c711861f0d9a2c3422381a70136118410581071ffa16720c5c1ad1c36102c71085810b16163c70e8e251c06097c0be86c71c2e36a49338e1f0a7a187c0c58e1484730e340d3852d047106b60a681df1c2e224470e40ed81da06265718e1c81db095407683e31c3204ae246817d1b5103b659f80ed090a3854368812a81db095470e86c71c4a03b470e8ae304de36a42448e1d18e607a470a81b1046206cc0c0821f10aa25ec09681ad0656234c1a68189087a386a0c4c0fb01f24aa40c440ed9c3a2b8c1378da9091a386470e80ed07ba385c08782cb82fe357a137ce1d059609bc57182cd01db31cc70e8e150462087c07642cd813244e436280ec84df387413782cba20e092c70c426f9c3a2b8c0be8c73087a386c70e8e15036208c410f885501f603e466c874b1a39006e00d824e82573344711401b85ce006c10582cd072601c402c812b05a6068a095c01b04160b9c16580590036082c17383930256388c7088b010a0e0aac8f1854a8257012c70a86d105e101762b686cd05f1006e70a805d1c460c2c00d8da9091a1b4408087db20160c3202ec12b1c2e0c2c00d8da900b20b9c025839300e20b745d8855f0c9e017423b83e50afe1b6470a81b10a961a6c0d68e1b0fea09bc1a08e0324d25194a6b80f91a390c2e00d830a85a7147c713401b861e05e40258d5f003601043a68ff50622388c23582d28617012c6af801b00821d24805830a86230b9c03883930346012c137c74920160c44137431782020c462428cd0861f10f402c430d809605e4185cda9091a09ba184c23511f10c1e400874f21ce0c0e0bc8d5e86031b4c2b682f982020bde705827285e304043ed900b04dd04ae09582e79c4a2cf4091412b872601c41ba83f302561afc36c8e2305b7119c8498fb701fd04ae1c9807106ea0fcc2bf83ef00b2112400f804b05ba2ec416d820b0b7a2dc40208e230e921d34327900b1fea14e4173902104e60434701857308c238842a5869b0bae177c27d834102560b3c47d42e7890a123435c8da905b2533216dc39300e20dd41f98e111c46119c84987c11fea0b4e07f86d11c290b362468da9059744e453142bd8ae615ec7108d231c050ae62058e20856f18fc71342b583d2099470e91051c2d0ace3518b3685633d8c7ac86231ecd0aae22481fa819f0e8406742a5853e296a14bc6e90dce0a5c323429b84b2073c31542978c9e1cda14ac65d1ef2028a0c2c187030a161a149c261039e2152148c03304110a3e019838b051b13e41da4287829a3c92142ceb103de3aea141c24b1d59034e29780d303b233ca140c75d04fb077c0a68eb084f73d0c0f78f2c84f30ecc2cd42778766167a086c3b3021904061d9810084eb0ecc1bc40ff876603fa139c3b3073909c61d9839684df0ecc1cc42678766168a075c3b301d509961e68ad884c3166456c425f87962b6203bc07715b1096e25b8ad884b310cc56c425787a62b6212ac4b115b109462548ad8849f0f0c56c424b87822b62102c3bd15b107f61dd8ad883df0edc56c41e987ae2b620efc3d115b1073e2ca8ad8831715bc0fe416785e6059a071d1ad031502ee1eb80ba806f045401b40138026038a027c04f039d035e31680d68353125432a414f8aaa053a0d0c1e50341067e39c8058829b0f1c56c412b9faa2fbc383410583660162079c6a51f350396246848b1bad033e21e8fd30e1902b62bf82b6815737342478ec280bb2dac1f94005807e158c0368df303f20f64056805d1fbe001408b8391015601bc90040ab80ba3f7c835828b0ac600fc1c880ab015a01f493f8df307b207e40028117020a01b42a3806f029a06c400a82d3223a09141918d3b05f202dc06740ab807e49fc6f983d9015a158c2c781f9000a045c02e8fdf0a7200fc2b18391015641ac44793308157158c01f839108aa01f4128863704ae2e3c1668b6b1869001602e8fdf015a001401f927f1be60f642c7806d0a8e158c073850901560e44061842709be176429c829307fe0054072911d05aa0af412981de81cb0a4c2b1803f07222e3c9988b6b03be259c16982528187190c079889e8157001407385090ac600fc40f807d24fe37cc02e8fdf015a04142c7806d0a8e0e4406185df0bba493c7448457002a02ac07286370189039696180e4818714e422a912480bb02b4002807d007e49fc6f983d9020a158c0fc81ef033e0e4406185d700ba039c40f850911a901762b1803f072206a408b8ba504b605340a286050a4e0172061c563007e37cc1ec80ad033e04140fc80c3022e2e9412d83a107b207e408b81a9072207bc02e9254818700fc6f983d9000a067c2a380e70a1204ac12d80c2825702b4a07800501ce14242b1803f103e01f493f8df307b202b40cf8391020a07bc2c781f900da151c00a845709d2176429c947f052a22741028305068e4a548308b9103be3f94095847d029623dc33b81e9238e1de47cf88c2840b3f84140906b06122e420cfc07d0ac600fc2a38df3033e07e41258059103e14241028181049e104c064424fa4fe07e40c08509082611d2102c07d0ac600fc2a3927f1be604140f7819f00b2207c0d6806d0409092e03e8563007e49fc0fc81051be600142a380ad03de067c13b827107b2460c3188181049606a408b83a100b9092e93f806d01ce)) (q (ReplayFast.packedGroup 6 0x5b4804414989f206da095c12b1e46095c657412b829a099465f40a780b206c405341238c66173a053c05909f205b428d81af0036016428e81e509f205b426784cd093e1ab40d7828b02fe50cc18293f513860aec2a58485014e361475b81471db504663569008822f3adc76281fd193904560d1851f0097012c1278cb503d23cf2083c24f03de3232077c28504be0a0a076cdd9091a3b12073c55b0bfa05240744041a0ba010205dce892a350216042848f091637aa03dc29d1b35016e02d81a280f318549ba4077a732381203acc5b03d2341a034ccc304be32ba025ccc3049632d2023cf7929f6250a01ac2b3152d007e3c587e28037006c12b814d1919006e64882651d5d006601b8c7300061afc00c81e904ae093c1328e1d1c36386470b8581056e1a6200cc0191c2a00dc63980491c06012c70c858f008e36a400186bf0da21b2c71180751c4900660018b3f006e31cc0958019003638742bf800301da1afc01b8c7305ba2ec41ed8e17003e2dc40208e230e9a154c3278ff50a720434230854b00b21a6c27d834119a2519424c82ab21aa08fc2f082ce8033006c70e857f000600dc639820b1c2a1b441098e231c4e380c2a9864f1c2218e429c80191162461a00dcae30005006601b812b18e5000e01b8c7300ee36a470a801b0462000c16082c31c0626fc0954003806e31cc70a801b1c3a087c0f4823100ee36a402380030082006421e8068803301dc6d4801b1c3a38543a487f91a3e380c01b8c7303d21d347fa8101091a38641189187137e02ec230821f0e9e200413380351c3608f431281f31c3e107430b855b2522045c3558c5f10a9000e01b8c731c2a006c70e821f03d201dc6d480470006006400f8cd91c2e01b42468e1907b2386c03c80bb08c24a4470f862504ce1fec3ff88010eca345c3a7815305fa0bec934832701f24c8a03cc04703d201b4244821f0fb61f8c3b287510f46054c93482fd05f603e451a406d8eda040201ac03718e6385400d8e1d043e07a403b8da9008e389450c82c702021f6c3f187650ea2056400180408037385401b8c7300ee36a4023801b1c4a286409182c71c3201e408083db07be1f6c3f18e171c361fe43b28751003e15e44c1815900f6380c6af811901f603e40368cd91a3a00d40504079806e31cc03b8da9003638940918e191c2a0b1c12b82651c36385c8ce840d19b2347407a80791c0608a417082130f8603bc226884a80f34ce48349091202d006e70a803718e6006c10582131c0601e412782651c32385c89790c880f300dc6398e150036084c701820b0afe0b745d8843901ce0f6c4df91871c2e0b5400f82db1c46154c3278e332242118407f401b806e31cc03c8d5f056a00dc63980771b52011c00d8e1907b6385c00f82db0082388c3a68ff5062d039e01b8c7300ee36a40238e19091a0bc203cc03726d601de01b8c7300ee385c132801f044603fa03bc1151c3a00dc639855500ee062412b824f1c36386486d840d00d6336468e8d31090a01e480b874d08c23fd40834077822a387401b8c7302f6082c01b8c7304ae093c03b8e1b1c321f0c221844701cd062608a8e1d006e31cc0bdc3db0257006c70c4115806e31cc0f48593022a385c1f9823d025605ec7f988010e9e00dc6398e37008a103468e417b806e2612095c593006e08f463981e907e615a415c4115806e31cc0f48593022a2dac6af801b1c320f6470d817b1c0647c4873812b0e9e14f44008e1f04ce18740c481f282f700dc63981e9022a006c70c83d91c36157c2c98e150462087c89c8e250ad605ec9ad82670a7a18740f98e1f03134434713417b806e31cc10f81e9003638641ec8e1b0ffe20047fa874f017649a423080fb072200e466c4115806e31cc0f485931c4614fc08a8e1907b201ac70a8231043e04ac70180e105b21b944cb412b806e31cc0f4856f060e4d6a08ac037003631ca01bc11502f60f7470c83e91c3a15b401b8e150da604aa0bdc1ad022a05ec1f1818882f706b470c811502f60fb40f585730af6388470182251c2a1b4471191bf1c4d088e234830283d7386411187cd1fea385c01b8115059611a408641ad9c2e00dc08a81ad1c3207ac095c22302561f32111c03704e204520f5c11502f6385c0d683ed1c3215ec701822502fa0af4a0a81ea835b04541f18e1d02fe357c0a38e1482573fd40804037890a00dc09540ff81fe3edc13a40ed8d7e03b2095ce1502f612140f58e1b022a04ac70c83e307ba107470e8e171c4207cc36985690792534466c417b822a0fac1f083e71c3a386470b8e15028e357c0d6811507d6387470a86d307ce385c1f08e190ada051c6af817b1b52040402a82f6835b12340bd8da8822b045470c824b1c3a07bc2148e16822b0b745d881ad1c36102c71081150886103468e818b1c2e097c70e916d0b02121411185c70b961afc10582251c0609fc136804f0f0e3fd4337810708ce11a47118d5f14121b640bd863a844706b470d84031762045416e818b1c2e097c70e916d037a11142a885531c46119c11c802d19b2098c111423997620b740d68e1b022a062c70b825f1c3a154c7118467080645b40de840d1a3a11142058e2100c2026c66a85bb1c0609fc70a826d0da2289a0c5c033047104560d68e1b022a062c70e81ad1c360adc227418b80c2062c1d88485035a) (q (ReplayFast.packedGroup 6 0x16218bcb1b00b10c561a28058862720ac02c431197520162186c37d00b10c2e4a58058860f0c8402c43039746016217ecf7900b10be640f805885ef141c02c42f18a120162173c71b00b10b76389805885a7148402c42cb8a3e0162163c51d00b10af628d80588517146402c42758a2e016211fcab104b62aa20d9c1b300b108660f4825f1919085e64a82571d9107fe7fe935a83e701641d0895683a30c547f641bb8816231a0d9c51f00d106c606c88a4835f1c3402c4115822a01620d2cde5091a3bda0cac5cf00a2171a0bdc5cb004a154c371410782f6041c7564173803205cc526417b820e09946474173841a086463e4171979e00248b34157849e3cfa0a4c0190d8a10a40a4814d182a3a7a0a4ce9b0247083472d411982fa44cc0e940e3887e26a206fce9f053e3b32069c55b01d103268d58263014f156c8a440a386da2fc2047c45b11f1016e4b089b11f422682026c5b50c7218cc0b9901a806305b402c80c1057a1bfc011844320b600c4026805b011e038c76d825f1d6d023e61080d280b7110c28d905b0a16313402d834323f23f54269864f1f35016e0858c2101de0eb4201808f21aa3a2c1b58cf104be33b2018c0590046110c060905b02da1bfc15e866f0d5a51cc0d786e30aa609d42e5402382da016ca2e80c900b2142c0b680a30d5a127c271802300b61bd408c880f034a03cc33786ff057a00c40538e5d1dfd029e372823d0442029a064c16d01461ab40118059045a016c004800b243a055a053c6e5298a098a018c16d00b61bd400d816d00b2028c08c880f034a016c15e80c1012200c40ff852f114a29a406c80a88147032402d80a300660672051c0a300b603240198059005a00c40bf8091057a05b402686390e2e098c0bd823e8147016c064803300b200b4018817f01220af4060850b02da148411684fb014e1ac405185cd0aa2098c11f40a3814644cc16586150c8d028e30182c7079e028a06ec12301be0372064c05b00b206cc060850b02da032429086f50291032602d816d02e20322061cc5f018505c60b682bd023e01340e8801a81931bd411e405b80b205b40b882350192476c1d686ad16fe4d3408f805a819301640b88235057a05b4064828b036206ec33786ad24ca008c0ab819502fe07cc36e89868377016411a81b302da01343908217068205fc0ab41b1819205b40dd805902e2116c00a823508b2133c15e880f0556085c0bf81b102ae3e0c011849101dd085e1458059046a0af40b681a303e612440118194837701640648753051605c411a82bd018205b404d81ff03021cbc11e811f042e06ec2488022858b07a40ef8c90819305c426782bd09c2137c28580c9018205b416281d50cde1ab40c08cd50dca20cc0ce42c582e2116c00a8059046a116426f82bd018206ac0b682c5023e0134ab6916916be0aac9ba801a859f00dc76b8d8309763a9a162c2bd071606720b8c16d18a60b1492e8170859b3d2412f8f1e8597180c16384db01b23c046ce8f23028e3d32163cf6103be3d5a162c2bd07163b440a68eb68293052411e417180b2142c0b6849f11f2314c15e851d021643541c583ff002a05c40bf801a857b01640b6806f08a6314c08582bd002a061c1ff81bc857b016427c816d08a6050c1b28180847f00dc15e82c5029a08fc67742c58c063ad474d82a58da20a9215eceb3029a3b22026c5cf00a2013215ccf4103de3caa034c06903d20994793404d850a01342e342b784ae08140a68ca6856b028c159c71700b1025e2358fc88023004404b42ab823e18e40b9938a852f3bc40a78ee8850b173c0288fa6850742cc11e427f84fe30fc0f48b5284ff095c0ef8b56836306c40bf91fd05760c144e193f482af0a2c085827f032a1d4c0b6908d23fa42a49f781b10a3e055c4e193a105c20c4c35794330a7207ec8cd80a707fa4354077427f814e141c0b6814508a611f48f1908d10663492136cdf5091e3d0a111cbdf052d084e221805883cf501c9c0419d833a053412f8ec6833b3abc0ef8eb082470674718411f8246014456840e596922f9c07d8b6c8157039405541119ffa09e206cc2591619020e222805880a3047c2a88ee104da084c08f85570aaa154c2de85bb0416079c13f81110032036476281170ef6014411287f9201639a404182231dcd0446109811f04da16f42a985550aae079c2ab8555003234fc08b81110ae208fc67c427f823e155475b41e7881a102c0f38275844a09c675b826f84ca32720f3c20b17963adc73482711dc615d4027826f03ce441c1628d4c84e31e1480880d98032036477242238a5a14c485d90b7044509be2ba804f21be3462136c11f1d55084e08f82131da10806801820084cf094457b411f80b206cc13382130aae15542a885530b6e16ec39387210de6147c1058e1b1df63c7408f8f4e84cf016428f85bb0b6e0164751855500b2155c1098e1b04ce154c10586f3033606c4062823f1a12047c67f426780b2084c28f8e9e847f09344f642399d6e07bc762402b80560dfa111c0571861087e10f8ca9049e3c5210fc26503de32c2109c2130b6e2c32109c0590b7a09640d888a483fb126c36d81a283e7147c11e41eb8e26517a0dbc3ef0efe068a0d6c507137e0e7c47c41899e8a092c798417ba82e0aeca7c85cc806b00d459641498292405c09541538d5a) (ReplayFast.packedGroup 6 0x244104803102fa06ac08280a3016a030c04a819c81870b3411f85d1020e3bac6c480c308d20cf457b81fb0251041e08381b4816b05fc04c809104120b3406f80a3006206ac08280c101b207ec11f814d03be174405a812915122bdc58782a714b504a612d8128816b00dc1668095078a0314680836b04b602d2094caf906c6294a083c2f302dd028e0518037063e2c32051c2f701aa2c4c0608099012205fc10482cd0c3a06c401b8031010e01c406088a5035604145458afb12322ad4153894f14be27b405182ad038e0cfc820931e81a70bdc0598453062604140bf81f5001e3f8c0f140c384be3be205dc1ef1e5d02b6125825f1e290256056800f071202540118581015a1734018803701763dd48ff823b1fbd02ee0118581015a17341568031012a030405d81cd1cc606541d68169002a0ffc06981812046041c06190d4820f08b464182aa81a70eb40b482f7092613a4061c2c7025502ee1148fdf03e20314a968e7e812b008c2c080ad0b9a06540fd82ad001e0bdc2728091010e02540b4801507fe05fc0be82bb0a961a548049004815b02b40bf9416815b155400d4023815a505c0568023001e00dc05d80d30afe5194142936f0342030a069c0bb03560304007803705ee128424d90ed02fa08d422c872103420ba49c0856701a646fc7c381b681a7079c17440c38132030c1f740bb83f602b4011800f05ee02ec069857f02b605f4061810681a70bdc24d90ed046a18cc9bf40bb83f600dc17b85a902b64e9c0be83ef0186126c87684e3046a116405d86330a721fc42f140c38a965492056c02305ee05e4250857f02b5008e007802302da080c18484a1099e137c27180ad02fe050443740ad8ea605b415682f7282e4234a338587009a1722007c037062602b40fd800f0c66030c09482fd02c219fc069855508a602cc17b85810fd5058609482fd001e02b40fd80c3062602cc22982f70182078c5b0830702ea07d40b49189221200e40a1cc5f114904a600780ad03f6030c0bc814323120cda061c2f7059a0c0c0bc8145103a4242007c00f059a05fc11e400f801e157c061817d03f1030e007855f08ee114c18680b305ee06040b58161018601f480c803f030e0a3427483a7080214e433f822f03b9030e229830d001e11dc2af80ad006e030c33f8bf30756464c9d740c388a6003c23b818105ee05b4056830d04620e7c8f8814b03f602cc0d580c116c221640618383007209fc884823711ea305c172897f02ce04a2061c47701660c4c05681fb08a60dbc146400f85fa05e417e830308a60bdc03187fd1fca042c00781c8815b114c17b80ad02fe050c061810b02420a0c11e81c900c604960078fe481870494056c45305fa0cd4056838301864624069c307066e15fc0b694648187114c05683a1061902b6229833505fa0bdc06080b3006e042c0908291051a0c3413f80391d12442420980c2806f02b40d68037020a030414380d305d206c482b8ab0815b030405688a485d304840ca84df1275034e14382e9035a00dc0d580c105ee0e8406983492282018c24e849b0aa20d1c300817d03ca0d0c99282d323564a441a840ad850e0ba401b81ab01820bdc1a581e505a61c0c1a780d90742034c1a4914100c6127424d85510c0205f40569325102646ac1a8cf65180241ba1a7c34f0b26052401b85e5161a552c958862a869f0a1c0d6905716210d2e1438149069a06b401b85e5068e0d2406c905717d62c3a1a4c3a101a60c321a3c5e70aa2035c0ca85fd0bb24e02186c20302fa068a090c2f7032a0a1409040d388b2137c14382e9035a00dc17b83a127024504186817d01a602641a381f2861b0e84a3f85b107e10ba6059845305fa04948e54287835a00dc17b82870166114c18980630dfa14bc6408e3f067e051492e83190f3d0a1e5eb857703ca0b4a0d6c2f701aa2c4c0a481050bca2ad41a68bea829306ac48c40df8182229201bc1ad02fe0d24166817d03f604142f282f7050e18e431682d3045a0c24275854b09ca0f8c15d803102920c341a580df006d0b961728a9905e629fa172c2e905ca2b221a5ca5d147628c4a59832d10621d0c24b8a5a829330cc0fd82cd0c7208b42a5830909ca0f8c0a482bb006e256406fd4cb01be053474d4287869207cc14342cd88a60cd2143c34903390a0616681df050d016ea9382810576016a1a4c1ad02fa00cc2ad839103f307e419b41ad81820d241a58031228e0d3c0d1827f202a02cc229810b045e06b46f991f122124b621a7c639062624a21a5c34905ee51fc31c862d07b653dc169422f845e00141184349847a18e4194812a868f15440a843459a8e07a4631434199ee3b3407d8c98867b06541428c7086770cec102814d1d590cee75c81ef1d5d0ce619c81df04963cca19ccf39040a3d1a177c58b29f202da047cabb12ee2adc177803114e9016604780588337066c02c41ad835a01620f5c1eb00b10a461488058866f4a2402c4309861201620c5c18b00b10a361468058851f0a3c02c43359a4a0162067c0cf00b1011e023805880ef01dc02c41838306016214ac29500b10cce4a18058846b08d402c4209841201620fdc1fb00b107260e48058866340c402c41bd837a0162116c22d00b10cbe39a805881ab035402c4329923e0162193c91d00b10c864118058863f37a402c431d8be2)))) (q (q (ReplayFast.packedGroup 6 0x1b4c800901302010006015817f052212140bf817d00560304028808f066e053c00f8027000200b4003820308b2016425083e70b0e00dc184809d00ba3a146e180550a4614a42b98e91102223ec35f8e9302020a84235819280ab046c02a90c30f921f347fa810d026a1cb202ec6d30ada04043ed87d32016200413980551b823714312853d04f100b66a88d7300aa0c0412540078002009c00f817d01820144015808f040611642678337029e01640bf8105090a00c433781d307ce161c01b8309013a46ac854949f0e1e001c3908d731aba35d410d82b4800f074c16090a9293e001c2b684bb005a369a000c02702fa0304028802b011e080c22c84e309c2128419b814f00b200cc0bf84850cd6017c32b936105aa026c89b8015058207541208037013a525c15d805d0da615b408087db201609cc000805500da12ec70d8db51b66189429f809480db353c1bd8d5a80bb12140038da1054a359a003c0071b62393402a811b0da201b2003c29d000e37fc02bc6d108d62992003c0550236001a016c0550059009e0be80c100a200ac047805900ae161c04e801f0406138c19b814f09420dd40bf848500ba0a5c7388d8b1bbe19ac32b811b00aa38b41608007a1b2009c003405d82fa0304028802b011e016402b8587003e080c22c84e309c2128419b817f00ba39b46c3866b0cae4d8416a8e2b03aa0904a4b82bb1dea1b3423582a314c901760be80c100a200ac047805707ce00dc00f833702fe12142b680870cae0b0431480e90a76017477e8de31b1a430c02a8db680bb15b402e80551bba37846aa86250129021e2428dbd00aa01743148e7280af007c015817d018201440478337029e00c432b8e6d049639c200fc17d01820144015808f066e053c00f809100ae081412583271e0d015e048801f0af6015c0be80c100a200ac047833702fe12141f38273006e1f347fa810d013e12142bd805704e61f347fa81010f9e20041f381e1029e017431480e923563c2482b80dd0a76021a04fc14f1b1611ac3148f028123007c2bd805702fa0304028802b011e0cdc0a7817f090a014c13987cd057e3fd408086d10da6024416190d90c523682048c08f066e053c3148dfe80a700ac0bf8290803f00ac0bf8291012200ac0be80c100a2023c19b814f02fe12141f38037003e37b46f786d30ade085429e81ff0201007e19b814f090a014c161801f1b26046c03686d10c523cea00fc6d31a3e007c080409182fa0304028802b011e0cdc019837502fe12146c38ddb052e15bc04883e7006e3bbc779853d0c4a02543148ef4812b11ac3668111021902468d08f831c563bd41088bbe811f00cc03083dd0135021e312827680e30b2c374404d857a2422016c11b211609ca015c02b1d3600ac060804d00c20144043809b005a005c01889bf2a4e05fc0be81ab090a02440388e071b5a3374029811b058605643b3876b0e5a1e2404f8d2126ea10741358e3b0aea07b2038c0c1020a06ac0bf817d00a20b340438031009a549c4df802b01221214038808f04b611ac4cb821b041a39e473d858121d101c61669527137e0244091829d2a4e01c44ad89770576067c32e89a309ee0252038c0610136005c4b986bf053a01c423584650146213409b88cb05fe067c098879d0f4225f480880cd01fa06fa051c9bf012a0b7454640958ba247944da40919aae358c0518d6c80570304026806100a2021c04d802d006226fca93817f04be00ac04a80910596368c043804d018205fc0289527006226fc030809b005a00ac04a8091059a014401882cb018202b2047c08f015e0bd41758a8e815f25ac17689a0815b11a44df9527079e263a048c25f029a0b3401b8e1b0122366204ac02b010e0534060804d00c2014404d802d006226fca93817f059a05f42c08095006e386c0488d591ae2028e161820d12d102460a68469053a0244673813d1d0d0246106898e8057021c0a680c1009a0184028809b005a00c44df952702fe05f40488581012a00dc70d8e6f19f636246ee8efb0a9e014c4528469049a00ac0e280af02b90256165821302f6173a048c08704be05340bf8485064e0242043c3a1009b021c02681f281233c1c6c7812f1dd901360be8059010e161c10184e309be133c2508051020a030417b857f07d600dc16986db009a054470880910e420c5c0cd82070231024604383eb02fa128410184cf05ee0b4c36d84df08b220449c0408782fa080c26784a100a200c40778635064212842bf82f70db6056a03ec07d03be02b203ec07d040a053478b407d81763c6a032c0b503de097c79e405181320244028817f0412019407780870122025403e801504820b2c05180510dce0744083407d82fa030c02c4065813200c403280950596028c02886e7013202440bf8209045603bc03e810680a305f417b80a301e61afc04a82bd05960264048817f041200c4043820b035604140288227044a16bc9d3853907fa49740aa84e9002a091411c840d0816041c0dd8fc50bc60d7c610825d04922df414c82c900323aac17d879d202207040df8d78820f0af404380910186100c92d90d481870af40be817f05ee100c32940b59e32092c79340a3812202540bf809904122c44109817f059a00c40be833d161a028c12d8a868147073c165817f059a041412d8aa905da3c1a04ac17f0132) (ReplayFast.packedGroup 6 0xa4242916d02fe009c0be891b0156022c2bf8285004a1b64068820b003200b46e681ef0852372a014c48522da0fac014817d011500a60be83e901120264242916d015600a42dc81f6805302bc0148469015615fc01385c90d7e03fa057cead091a372a007c42d020a009c1f4814f0aaa014c0078fa700ee02b6580817d015502a60008b00814710b419d809d800245b2044c17f1af205341f1817f00022c040be891a8007009c105823d07da0614044809302fe027c04e8d771afe1b4c10a821b000635ac2c78b190aba076c586409d847a05fc04f80a31d363a8404e87b90b2e1efc3d380ea814708f4044817f013e0fb40008093030a028c758802908d203fc35f8e8b011a162c8698ed68147082c0bf8027028e085410d8e5b1c2e163c58c82210aba11fc75a8eb308d6189457a409f9d5e3b1c74f81471af9027674d8ea1021e35da04bc06b035605da04ac88104b22a52048c30f20d1021e23a872e81071df41b44035804e00d40e78b1080f30bc41c58125071900961f5857f004a172a03bc5810329017617884e8805b123408d81331d81009e013802d05ce0c7402e855901c5017601682e7004e10fc2df8222805b00b402dc105156900b6013818306562c44016814916260d3405c818e805b016c58040278426016c02e82e7004e014c016807d20fa1b9a016c02700ba0b9c0d580c100b617048b6807700f200b2013c05d00b6021c0418027062a405a041c2e70106006a043c05d05ce016c0d1823d01070c840598c4e81030204682824f18b5020612b820518b101ee060814280bb016c58082551621016e02d808100f60e24687901701060174018846d016d020e02e8b108103084c02d8001003501ee02e821300db0414007405d8002016c109831505ce017411e805f9a1e1ba202ec05b0426000418a90170035016e21f8001264a016c2da843f020a16fc00785c3000203040fd83db072246ac0118009007200f437a860302da03840b982950682216202dc00109cd016622a864f0665014e0608033034e21248b38df3071a257c05981eb0a5a1a1c06982e3160205fc0be847d11161ba422b82e70362386c0038a5900a6418c88a833080a7062419c861f1e5e12346fb4007800e295a027c04f03d2099460f404f96ae097c5a64045808a014c1658156808b013c02280538596331a022c2650089013e022814d04ca32e2022c053008a310c61185551cc5011602c805317da016c0418403081a017402b804f075606f402291ad0e5e405c02682011a16367c6a48f5d1dbe0a2c07a846b0d861b7c455404f97da015c6f9840d081641a4627817117ee0154027404597da015c6f9840d080606f48d6872f202e342c6cf8e4b1a923d746fe811b008a0a8c9b8405d80b60b2c794405b80b2016c12b8f1c80b701640298bed00b6017c0de901700b9017e0b8805c809f392c6a48f5b1d1e3d746cf804f1f020f5202dc41500b2014c02d805d84ae3d1202dc0c11be6459c01c826318be218412b80a880b3014c5f68cad19822d6c2aa8389071a02cc0048bcf22e2100c10b405397da07a46568b5b03be32e40298cc500af343c17884031d11014e0ef8cb916b6164c5f680531dbe10248838c6f1be631dc201804d20d2313c5fb8475177e319a029c64d0d9a077c65c8b5b0b262fb46f98c7700a61184059881717ee02c4633805585e2100c23a40539be631dc36681df19721cbc633846b0162084c1308b0c80a3014465a8205197d014612b824f1e6d010e0de9016804b14b40128194806f0bc4169402f84323ac41328c9280230b2c01b82cb002209d40298043023e00bc0138dbf202a18e40ca85e70dfa213a021c0110596014c2a8863904ea0b748a085fc805f0044029855100a218e416580c103622c040be80848023010c017804300221bf42ac805504ea0b1c165810b04fe08f46f990152276451c2378e89001238fc884841307620b9c02b853502ca072c1234043859600da017d06900221bf402a8275058e0b2c2f2810b00c221241d891510bce21ac17394f90a6a010c02c909f005e042497492fc80b313a41b2833507fe04fa008c05505960044296855b047a018401583b080230304008405790d618142ec88948023015c31782b305ce015416382cb00ba0184424828100b60164a9381ab005605fc1d8847f03ae0bbc0e3801080b70174424802b20d1016616582c700aa015c159862f00ba212400082cb00c20acc17382c70762075c02c909f08f205fc177822b00b5016602f94d100b1017e0d5822b26e9017611e8df3202a44ec8a391cb0392002c004909f20d20ec40eb8059035603c202ccf65060a3ea202bc05504ea0b2c02b823d1be640546df913b228e072444580090762454406085e70baa109c38181ab1eca3e1a02bc0c10362015c000907c80af212402a86e50596415c015817f160211fc133405584ea0b2c2c085510c72065416e85fd01ae176401b894680a70b2c03e88490229014631c8bfe805b53dc1904027856e087a00fc2f71e2612540c38268800f020403d400180a200ac0be80c1011e0cdc02980590b0e46ac0008027003e080c22c84e309c2053c250817f090a001c32b936105aa0b040ea8241292e0aec0168e431aca391c3698096805b00b46c98f3b053a015a016c6d30976086c6ca829f12c1001e7408d6f1c12)) (q (ReplayFast.packedGroup 6 0x1240068a0b07060e1403083a31602024c03940618352117c328806080e74e9c0398cf500b901ce0248073007f197419580830efa1ebc52788271f0a245a01ec0090092016c0018181025a24640b18b12804b3bac6f38f1b1b2239dc24790b11e421b5c78f4019801200fc0128019007a000c1fb403d80b6002401f8019004a00dc11a803d1e4601f45808001065101f60018889197e1b6403e8f56807b13ac3be832b0ffa0da458087af0e562464991803d29c500660128037003216e437a82f88033006437a8ecb0dd100fe0048037046a006402d817d007e02dc8d580b102a602e42e28091278a266a05cc019134e126437340b1829602c205bc00900b605f401f814b016b0ca4058cb010efa0cac1b487ad1eee02be8e38918810f0bc404340ad85e2090a019c2f10065009e01382e88157009c09040a981821d2a053c0270191029601380d901bd028e07280de81430bc40fe409d8536037a04dc0c103b1026612c80de812b04e406f40218042037a01dc03b01bd024e29980de81230bc41cf408f8182500a045c2f11d1101de0608f8680bf0bc4a58405581824e1a022cb7301bd010606090d0807b03dc06f40298182031200ec0f501bd005e013872080130b2c187802502fa05e400e8009007a06cc08b806b1a610026165830f004a042c15e8009002e06cc0208116802f0b2c1878009160200940858df3008a00a48b380171416015436c879280ab0b0401286e300be152416c820b00aa093c6448c6918f63324151878280ab39248e18f40808b441c02b86e28013138c5b1828d049e01140048d3118790076165830f004a05f40bc82bd00aa00f46f9895f003a2d4452f4055861e0094085811720062d8c1328c2a80a30bc40f281af05a601dc012817d022e01440d9404f804e1a3486d82cd08a601540bf8121009e031a02ac2f1129a009c1428054805300a408a408985e20c6c7294061820a0182011c1050045001e0dc800680af0f6402b407d85b6099203bc1e5038501c6187856680df0f6c0b84013801a004a034c30f27690196187938080c3009c06d405f804e066202cc0c1018a076467c40558b1603ba028c21307be01da026c0c1114a031457d8a8b00de161c62f404b82961a8424794411601012617880d480870c3ca3f403da02e017a01ac039014100ae1888025804a3b6c012804b009200f4032802b012241f417086e7006a097c7964025807a02740258213009200f40158b01009a00941128049009600f40158b01009a084c14286d905720094113820b00850136024827b091609b2025c049007a3764025807d00c2009c015817f046a0cd4580907d22a21b9c1288255091e0ac458f404b809200f4025802b22d9012e0608049007a009c0158b01036220a2024c03d009205fc11a828e809300f42168088808737641288255091a0694741811d1c9100f601e803f80a204ac01f80431e9a095c661404383d2077c65f403f82e20c4c80b403d807a376401f804b008a01a4085804d0086015c6f9906900aa28dc02481e918f633245df8c6880933d847288bbf1b4501165b181e91895010e0268c4e807f00f40348dd90086123c58082f7212246ac80a91ad008a343c021848f00d21b04397803e8087332c0f48f62807f00fc0f48cc918f631a454e813a807f3d847288d0d1b46093409d403d807a0e4c08b8dd9091a2c0419b86f52ad900f61098dd90092010c08b803d007e365c7248071160209b41428059017d01c66ec833d094218d402cc6d904162efc7a04043809200242018d31081a030413780430dea351445280c1001603d4a958d028087042c5b18043195d01268b38270808316041004033a00a157c2748e891b9100be65e848b196100b60558b00803b02cc05e401985e20cba007c97502c6233a002c6bf0b260304001800f005e00b4020823d000a016400c91f10a8600744528033009101668a6803f210e158c8d5907f067e0be40a2830b19c2115c8fe8097030100160018593008208f4016800f000a006410e899a8093397c07c80fb1a561d2c672402d805e000c2c98027001e027c016859307b232440528625193a325416e80a680830c3c017c00f0006164c16281e900062d1c0178b4900ae01c2019c56f009201049ad402d861e08f2007c0030b26045418781a28007003c04c8002801f00b4216800f0182009c0008b0104fa014c102825503be3aec83e906902fa0b241708094800700b406080270066000c04981b08067009c58680c1011e00cc016842d001e022c02c818517d2014c12c8292811702cc163900d03190166007802d02fa000458080ab02fe03b413a808b0c4a188c04d848d1baa374c2c2855b0bae14e402c80e8813705fc0138ebd1d7e156c2eb858519ae406c26f80e6800700b4216800f0136000c4cd409b801e030404d806101dd027e0138b0c811b552c3b8931a805b003c0bf8089013e0c3c016408b9d7612346e84089805a0f9c1ee817d0002022c580402d801e05fc00080291d8e027c1258033071a3ae429682e2805300b4014817f0066169414784e303160e2c22a846f071a37cc000817d02fe0aec29680191602003c48d82cb17721ae416082cf011a0a8c52d402d805205fc01985a5051e138c0c58001015900a60008b01001e03bc83e817d05961e62007c0a9005200b400780a2805b) (q (ReplayFast.packedGroup 5 0x1b2000c00b000600141b0800f002e2bec006800109562c02000c30f046a033c00083a100260ca40318035000d00160058361001e30dc7bb8017069a064405983110056042c0a58197238e032c58080370062114c000816b000a05e40558115008e00240228056801f000c007801506860cac1a68c3706ce3ddc04f87b30f621cfc39e801914be006c545801d160200ec8e3896f144a052c065823b06b200ac2b2899b0b2e252432e83170bca0044313887d0c121bbc03484d2803b002c018830f00d9006e005800306560d341b387b10e7a1ecc39f87af0f2a027c61b83430c7a0a24580845300da018c18781cf013a040c2f2865d009e1b54119804b09b9006600181130a2a2c0431e8a8a802b000c17682f31516145452f400f8006003c17682f305ea0cacaa587af0e562bec5458a5f133613d45e287ca801f002c00183430dda0cac1a6836700a21ebc39582cb001a2beca1d8a5f001e2c0401d863d144a1044545400f801600041d0802300850036001825b15f5002e35f80028013002420181bd030e4a1c02082cc8013114c0598307040603bc01c801e800f0c440d7830f014e53da002c14b02f2471c1668b00800706ac5888019000a1b6c004805b000e000c005814b06561df404187ad1eee02d41ed80af1602028402f845321da01c40328fb51d52185c03b400b86c21b6c36e8003030204b42e282c700920cac041800d0f5e1cac007933b074a0f6c0c085b90b8a012400a89bf0036002c0c388b506be05cc03d92b3289e0aa412982af00a9006e0968fe5243a301c10793b715f100561d283db0c2606042e282e10b22461c5de82df141a22d47da83191fca0ff4044400f8c2600b2003c019000a1b6c004809f0132001c000817d22da0214580400780b6027c0048019000e0012006c361001e2662003c6db0dba006c04c80491be6155480b91051c36436c17e895f000e2c040378a5d005e0204196801d264623aa002c019058e002404f8005021602640088015022a09fc11e800d0dca441c0c086f500f2021c033808f0049003611e827f0132157c00680ad21b64424012c41300ea0d1400e8cba802b0264000817d02fe014c58080ef20d241f4012825f00fd003626f91750066124c0c040058032002402d803d02fa0fd41fb800d015208bc0028094801b0b1c0be8179001a010c58083f507ee052c00a8097024e00fc1c88ecb0fa90056163817d001a010c58083f500d60fdc024815f002a061c02e84df09c2018404583810dca0b5c16886ab048a0c8c90c832501964c8c48c405d87ea01ac0af8015030e0ffc051805c807f012401f8332801b010c1fa83f70296) (ReplayFast.packedGroup 2 0xd589190002001402c8003014a00a404d809f039e0b2c0038d06800b00041878009000a026c57d808d00b50026001800100520c3c580800908c2016c195863d00424c8c51280cb116a0132004c00309562bea003c00b004e000c12a8b008003000402d40058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35314 : (runProg 6 (evenMask 217) (s35314,get4 s35314 0) p35314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h63 h64 h76 h80 h88 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4617 u38 38) u63 63) u102 102) u127 127)
  have u81 := (R (R (R (R Z4618 u38 38) u63 63) u102 102) u127 127)
  have u33 := (R (R (R (R Z4619 u38 38) u63 63) u102 102) u127 127)
  have u97 := (R (R (R (R Z4620 u38 38) u63 63) u102 102) u127 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z983 u81 81),(R (R Z5512 u38 38) u102 102),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u109 Z1917 109),(R Z6494 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2783 u102 102),(R Z7396 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z166 u12 12),Z4846,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1198 u88 88),Z5666,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2187,Z6809,Z2187,Z2187⟩,⟨Z2983,Z7599,Z2983,Z2983⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5262,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R (R (R (R Z5806 u38 38) u63 63) u102 102) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6995,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3198,(R (R Z7711 u64 64) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5373 u38 38) u102 102),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1752,Z6172,Z1752,Z1752⟩,⟨(R u113 Z2604 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R (R Z5555 u38 38) u102 102),Z1018,Z1018⟩,⟨(R u103 Z2024 103),Z6548,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2843,(R (R Z7508 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4873 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,Z5710,Z1323,Z1323⟩,⟨(R Z2239 u108 108),(R Z6831 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2999,(R (R (R Z7637 u24 24) u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5297 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z5848,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u108 108),Z7085,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3312 u127 127),Z7746,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R u80 Z756 80),Z5400,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u103 Z1796 103),(R (R Z6246 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2652,Z7280,Z2652,Z2652⟩,Z3586⟩⟩,⟨⟨⟨Z87,Z4780,Z87,Z87⟩,⟨(R u93 Z1082 93),Z5603,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2063 103),Z6620,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2888 u88 88),(R Z7530 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4902 u63 63) u127 127),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1360,Z5739,Z1360,Z1360⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6869,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3054,(R (R Z7657 u24 24) u88 88),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5326 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1533 93),Z5968,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),(R Z7120 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,(R Z7795 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5434 u38 38) u102 102),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u44 Z1826 44),(R (R Z6402 u24 24) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2672,Z7324,Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4804 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),Z5633,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,(R Z6737 u92 92),Z2136,Z2136⟩,⟨Z2958,(R (R Z7572 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u103 Z333 103),Z5219,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1410 u92 92),(R (R Z5773 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),Z6957,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u92 92),(R (R (R Z7681 u24 24) u64 64) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u76 Z542 76),Z5349,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1606,Z6024,Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R Z7204 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,(R Z7841 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z936,(R (R Z5474 u38 38) u102 102),Z936,Z936⟩,⟨Z1851,(R (R Z6458 u24 24) u88 88),Z1851,Z1851⟩,⟨(R u113 Z2726 113),(R Z7348 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),(R (R Z5523 u38 38) u102 102),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 Z2008 103),(R Z6502 u92 92),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2787,Z7492,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4850 u38 38) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1255 29),(R (R Z5677 u38 38) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2196 44),(R Z6817 u64 64),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2987,Z7609,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z384 80),Z5274,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1486 93),(R (R Z5811 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7013,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3206,(R Z7724 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5379,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z6188 u24 24) u88 88),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2614 113),(R Z7240 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5571 u63 63) u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2028 103),Z6564,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7512 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R (R Z5718 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u44 Z2244 44),Z6840,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3033,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u65 Z452 65),Z5308,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1502 29),(R (R Z5852 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),(R Z7094 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,(R Z7762 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5405,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1800,Z6256,Z1800,Z1800⟩,⟨Z2660,(R (R Z7308 u24 24) u88 88),Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4786,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5608 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2073,Z6668,Z2073,Z2073⟩,⟨(R Z2892 u88 88),(R Z7538 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z5196,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1380,Z5750,Z1380,Z1380⟩,⟨(R u45 Z2304 45),(R Z6882 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3061,(R (R Z7662 u24 24) u88 88),Z3061,Z3061⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5331 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1554 29),(R (R Z5984 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z7158,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,Z7805,Z3351,Z3351⟩⟩,⟨⟨Z921,Z5443,Z921,Z921⟩,⟨Z1830,Z6412,Z1830,Z1830⟩,⟨Z2676,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2676,Z2676⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4814,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z5644,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2151 44),(R Z6763 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2965,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z5234 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1417,(R (R Z5778 u63 63) u127 127),Z1417,Z1417⟩,⟨(R u109 Z2328 109),(R Z6970 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7688 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5354 u38 38) u102 102),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6052,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),Z7213,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3427,(R Z7852 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z959 u17 17),(R (R Z5478 u38 38) u102 102),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1860,(R (R Z6470 u24 24) u88 88),Z1860,Z1860⟩,⟨Z2749,(R Z7361 u64 64),Z2749,Z2749⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R (R Z5531 u63 63) u127 127),Z993,Z993⟩,⟨(R u103 Z2013 103),(R Z6524 u92 92),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2819 103),Z7499,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z181 76),Z4862,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1292 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,(R (R Z6821 u24 24) u88 88),Z2229,Z2229⟩,⟨Z2991,Z7619,Z2991,Z2991⟩⟩,⟨⟨Z392,(R (R Z5279 u38 38) u102 102),Z392,Z392⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5815 u38 38) u63 63) u102 102) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z7041 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3301,(R (R Z7731 u64 64) u92 92),Z3301,Z3301⟩⟩,⟨⟨Z724,(R (R Z5384 u38 38) u102 102),Z724,Z724⟩,⟨(R (R Z1763 u97 97) u102 102),Z6200,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2626,Z7249,Z2626,Z2626⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5589 u38 38) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2048,Z6578,Z2048,Z2048⟩,⟨Z2869,(R Z7519 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z255 14),Z4891,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1351,(R (R Z5722 u38 38) u102 102),Z1351,Z1351⟩,⟨(R u44 Z2250 44),Z6848,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3045,(R (R Z7646 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z5312 u63 63) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1507 29),(R (R Z5862 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,Z7771,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5415,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1815 u97 97),(R (R Z6354 u24 24) u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2664,Z7314,Z2664,Z2664⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4792,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1127,(R (R Z5616 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u45 Z2096 45),Z6696,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2927 113),(R Z7556 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z308,Z5201,Z308,Z308⟩,⟨Z1402,(R (R Z5755 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z6903,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3068 44),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z531,(R (R Z5339 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1567 29),Z5996,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z7175,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R Z7811 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z926,Z5458,Z926,Z926⟩,⟨(R u44 Z1835 44),Z6428,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2680,(R (R Z7337 u24 24) u88 88),Z2680,Z2680⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4829 u38 38) u102 102),Z141,Z141⟩,⟨Z1187,(R (R Z5652 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2171,(R Z6778 u64 64),Z2171,Z2171⟩,⟨Z2970,(R Z7582 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z347,Z5245,Z347,Z347⟩,⟨Z1424,(R (R Z5787 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6976 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7699 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,Z5360,Z554,Z554⟩,⟨(R u80 Z1648 80),Z6092,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2586 49),Z7219,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩,⟨⟨Z968,Z5492,Z968,Z968⟩,⟨Z1867,(R (R Z6478 u24 24) u88 88),Z1867,Z1867⟩,⟨Z2764,Z7366,Z2764,Z2764⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z5545,Z1003,Z1003⟩,⟨(R u103 Z2020 103),Z6534,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2832 103),(R (R Z7503 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4867 u63 63) u127 127),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1307,Z5705,Z1307,Z1307⟩,⟨Z2235,(R (R Z6826 u24 24) u88 88),Z2235,Z2235⟩,⟨Z2995,(R Z7631 u64 64),Z2995,Z2995⟩⟩,⟨⟨Z406,(R (R (R (R Z5284 u38 38) u63 63) u102 102) u127 127),Z406,Z406⟩,⟨(R u93 Z1494 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2475,(R Z7067 u64 64),Z2475,Z2475⟩,⟨Z3305,(R Z7740 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5388 u38 38) u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6228,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2647,Z7266,Z2647,Z2647⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u17 17),(R (R Z5597 u63 63) u127 127),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R (R Z2052 u38 38) u39 39),Z6592,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2877,Z7525,Z2877,Z2877⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4897 u63 63) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1356 u92 92),Z5734,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2259 44),Z6858,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3049,(R (R Z7652 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R Z483 u12 12),Z5317,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z5871 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7113 u24 24) u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3326,Z7783,Z3326,Z3326⟩⟩,⟨⟨Z883,Z5424,Z883,Z883⟩,⟨Z1821,Z6368,Z1821,Z1821⟩,⟨Z2668,(R Z7319 u64 64),Z2668,Z2668⟩,Z3620⟩⟩,⟨⟨⟨Z113,(R (R Z4798 u63 63) u127 127),Z113,Z113⟩,⟨Z1139,(R (R Z5621 u38 38) u102 102),Z1139,Z1139⟩,⟨(R u109 Z2121 109),Z6722,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z326 u39 39),Z5211,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1406,(R (R (R (R Z5760 u38 38) u63 63) u102 102) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,(R (R Z7676 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5343 u38 38) u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z7180,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,(R Z7817 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5464 u38 38) u102 102),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1845,(R (R (R Z6450 u24 24) u88 88) u92 92),Z1845,Z1845⟩,⟨(R u113 Z2713 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3691⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4837 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1193,Z5658,Z1193,Z1193⟩,⟨(R Z2183 u108 108),Z6803,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2976,Z7591,Z2976,Z2976⟩⟩,⟨⟨Z360,Z5252,Z360,Z360⟩,⟨Z1435,(R (R Z5800 u38 38) u102 102),Z1435,Z1435⟩,⟨(R u109 Z2356 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3181 u64 64),(R Z7706 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5368,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z6124 u24 24) u88 88),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u49 Z2590 49),(R (R Z7228 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3462⟩,⟨⟨Z972,(R (R Z5505 u63 63) u127 127),Z972,Z972⟩,⟨Z1871,(R (R Z6486 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2775,Z7375,Z2775,Z2775⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z984 u81 81),Z5519,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u103 Z2004 103),(R Z6496 u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2784 u102 102),(R (R Z7489 u24 24) u88 88),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z167 u12 12),Z4847,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1199 u88 88),Z5669,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2188 u108 108),Z6810,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2984,(R Z7604 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5265,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5808 u38 38) u102 102),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2386 45),(R Z7000 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3199,(R Z7720 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5375,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1753,Z6180,Z1753,Z1753⟩,⟨(R u113 Z2605 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,(R (R Z5556 u38 38) u102 102),Z1019,Z1019⟩,⟨(R u103 Z2025 103),Z6552,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2846,(R (R Z7509 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4874 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,Z5714,Z1327,Z1327⟩,⟨(R Z2240 u108 108),(R Z6836 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3009,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),Z5300,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R (R Z5849 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z7086,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3313 u127 127),(R Z7747 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u80 Z757 80),Z5401,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u103 Z1797 103),(R (R Z6248 u24 24) u88 88),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2653,(R Z7282 u64 64),Z2653,Z2653⟩,Z3587⟩⟩,⟨⟨⟨Z88,Z4781,Z88,Z88⟩,⟨(R u93 Z1083 93),Z5605,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2064 103),Z6656,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2889 u88 88),Z7533,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4903 u63 63) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1368,Z5740,Z1368,Z1368⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6873 u64 64),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3055 44),(R (R Z7658 u24 24) u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z500 76),Z5327,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1535 93),Z5976,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),(R (R Z7127 u64 64) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R Z7796 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z907 u17 17),Z5436,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u44 Z1827 44),(R (R Z6404 u24 24) u88 88),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2673,Z7326,Z2673,Z2673⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z5634,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2140 44),Z6740,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2959,(R (R Z7573 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z5221 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1411 u92 92),Z5775,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6958 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z543 76),Z5350,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6026 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2558 113),Z7205,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z7842 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z941,(R (R Z5475 u38 38) u102 102),Z941,Z941⟩,⟨Z1854,(R (R Z6460 u24 24) u88 88),Z1854,Z1854⟩,⟨Z2731,(R Z7350 u92 92),Z2731,Z2731⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z5525,Z989,Z989⟩,⟨(R u103 Z2009 103),(R Z6512 u92 92),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2810 u39 39),Z7495,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z178 76),Z4852,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5679 u38 38) u63 63) u102 102) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2197 44),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2988,Z7610,Z2988,Z2988⟩⟩,⟨⟨Z386,Z5275,Z386,Z386⟩,⟨(R u93 Z1487 93),(R (R Z5812 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7022,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3207,(R (R Z7726 u64 64) u92 92),Z3207,Z3207⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5380,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z6190 u92 92),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2615 113),(R Z7242 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5583 u63 63) u127 127),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2029 103),(R Z6566 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7513 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z244,Z4886,Z244,Z244⟩,⟨Z1342,(R (R Z5719 u38 38) u102 102),Z1342,Z1342⟩,⟨(R u44 Z2245 44),Z6842,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3034,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3034,Z3034⟩⟩,⟨⟨Z455,(R (R Z5309 u63 63) u127 127),Z455,Z455⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5857,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7095 u24 24) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3318,(R Z7767 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5407 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u103 Z1808 103),Z6260,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2661,(R Z7309 u92 92),Z2661,Z2661⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4787,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1105,Z5610,Z1105,Z1105⟩,⟨Z2075,(R Z6670 u64 64),Z2075,Z2075⟩,⟨Z2893,Z7552,Z2893,Z2893⟩⟩,⟨⟨Z300,Z5197,Z300,Z300⟩,⟨Z1382,(R (R Z5751 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6883 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u44 Z3062 44),(R (R Z7663 u24 24) u88 88),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z512,Z5333,Z512,Z512⟩,⟨(R u29 Z1555 29),(R Z5988 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R Z7171 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,Z7806,Z3352,Z3352⟩⟩,⟨⟨Z922,Z5451,Z922,Z922⟩,⟨(R u44 Z1832 44),Z6416,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2677,(R (R Z7333 u24 24) u88 88),Z2677,Z2677⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4819,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5645,Z1148,Z1148⟩,⟨(R u44 Z2152 44),Z6766,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2967,(R Z7578 u92 92),Z2967,Z2967⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z5238 u38 38) u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1418,(R (R Z5782 u63 63) u127 127),Z1418,Z1418⟩,⟨Z2329,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7689 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z547 76),Z5356,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6054 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z7215 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3428⟩,⟨⟨(R Z960 u17 17),(R (R Z5479 u38 38) u102 102),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1863,(R (R Z6472 u24 24) u88 88),Z1863,Z1863⟩,⟨(R Z2755 u38 38),Z7362,(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,Z5535,Z997,Z997⟩,⟨(R u103 Z2015 103),(R Z6528 u92 92),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2820,(R Z7500 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u76 Z182 76),Z4863,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1293 93),Z5695,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2230,(R (R Z6823 u24 24) u88 88),Z2230,Z2230⟩,⟨Z2992,Z7620,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z5281 u38 38) u102 102),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5816 u38 38) u63 63) u102 102) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7054,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3302,(R (R Z7732 u64 64) u92 92),Z3302,Z3302⟩⟩,⟨⟨Z741,(R (R Z5385 u38 38) u102 102),Z741,Z741⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨Z2628,Z7259,Z2628,Z2628⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z5592,Z1042,Z1042⟩,⟨Z2049,Z6580,Z2049,Z2049⟩,⟨Z2871,(R Z7520 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u14 Z258 14),Z4892,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1353,(R (R Z5723 u38 38) u102 102),Z1353,Z1353⟩,⟨(R u44 Z2253 44),Z6850,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3046 u127 127),(R (R Z7647 u24 24) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u14 Z476 14),Z5314,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5866,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2511 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,Z7772,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5416 u63 63) u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1818,(R (R Z6356 u24 24) u88 88),Z1818,Z1818⟩,⟨Z2665,Z7315,Z2665,Z2665⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,(R (R Z5618 u38 38) u102 102),Z1128,Z1128⟩,⟨(R u109 Z2110 109),Z6704,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z7560 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z314,Z5205,Z314,Z314⟩,⟨Z1403,(R (R Z5757 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R Z6916 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3072 44),(R (R Z7673 u24 24) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z533 u12 12),Z5340,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1580 93),Z5998,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,(R Z7814 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z927,Z5461,Z927,Z927⟩,⟨(R u44 Z1836 44),Z6432,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2681,(R (R Z7338 u24 24) u88 88),Z2681,Z2681⟩,Z3661⟩⟩,⟨⟨⟨Z147,Z4831,Z147,Z147⟩,⟨Z1190,(R (R Z5654 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2179,(R (R Z6794 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2972,(R Z7585 u92 92),Z2972,Z2972⟩⟩,⟨⟨Z353,(R (R Z5246 u63 63) u127 127),Z353,Z353⟩,⟨Z1426,(R (R Z5788 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u45 Z2335 45),(R (R Z6977 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z7700 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z555,(R (R Z5362 u63 63) u127 127),Z555,Z555⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6098 u64 64),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2587 49),Z7221,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3456⟩,⟨⟨Z969,(R (R Z5493 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1868 u108 108),(R (R Z6480 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,Z7368,Z2769,Z2769⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z5548,Z1004,Z1004⟩,⟨(R u103 Z2021 103),Z6536,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2835 u127 127),(R (R Z7504 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z190,(R (R Z4869 u38 38) u102 102),Z190,Z190⟩,⟨Z1317,(R (R Z5706 u63 63) u127 127),Z1317,Z1317⟩,⟨(R Z2236 u108 108),(R (R Z6827 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2996,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u1 Z408 1),Z5292,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5844,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2476 80),Z7082,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3307,Z7742,Z3307,Z3307⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R (R Z5389 u38 38) u63 63) u102 102) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6230 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2649,Z7269,Z2649,Z2649⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z5599 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6596,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2878,Z7527,Z2878,Z2878⟩⟩,⟨⟨Z276,Z4899,Z276,Z276⟩,⟨(R Z1357 u92 92),Z5735,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2263 44),Z6859,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3050 u127 127),(R (R Z7654 u24 24) u88 88),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u76 Z488 76),Z5320,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1528 93),(R (R Z5872 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R (R Z7114 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3327,Z7784,Z3327,Z3327⟩⟩,⟨⟨Z894,Z5427,Z894,Z894⟩,⟨Z1822,Z6392,Z1822,Z1822⟩,⟨Z2669,(R (R Z7320 u24 24) u88 88),Z2669,Z2669⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z5622 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u109 Z2122 109),Z6723,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z7568 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z329,Z5212,Z329,Z329⟩,⟨(R Z1407 u92 92),Z5768,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6948 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3083,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R Z537 u12 12),Z5345,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1591 93),Z6012,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),Z7185,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z7833,Z3395,Z3395⟩⟩,⟨⟨(R Z932 u81 81),Z5470,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1847,(R (R (R Z6452 u24 24) u88 88) u92 92),Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R Z7344 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3725⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4839,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1195 u88 88),Z5659,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2184 u108 108),(R Z6805 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,Z7594,Z2978,Z2978⟩⟩,⟨⟨Z366,Z5255,Z366,Z366⟩,⟨(R Z1437 u12 12),(R (R (R (R Z5801 u38 38) u63 63) u102 102) u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2358 109),(R Z6984 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R Z7707 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z5370,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6126 u92 92),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2591 49),(R (R Z7229 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3488⟩,⟨⟨Z979,Z5506,Z979,Z979⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R Z6488 u24 24) u88 88),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨Z2778,(R Z7376 u64 64),Z2778,Z2778⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z985 u81 81),(R (R Z5520 u63 63) u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u103 Z2006 103),(R Z6498 u92 92),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2785 u102 102),(R Z7490 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4848 u63 63) u127 127),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1200,(R (R Z5671 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2189,Z6813,Z2189,Z2189⟩,⟨Z2985,Z7606,Z2985,Z2985⟩⟩,⟨⟨Z380,(R (R Z5267 u63 63) u127 127),Z380,Z380⟩,⟨(R u93 Z1484 93),(R (R Z5809 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z7001,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3201,(R Z7721 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5376,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,Z6184,Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R (R (R Z5558 u38 38) u63 63) u102 102) u127 127),Z1025,Z1025⟩,⟨(R u103 Z2026 103),Z6556,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2852,(R (R Z7510 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4875 u38 38) u63 63) u102 102) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1329,Z5715,Z1329,Z1329⟩,⟨Z2241,(R (R Z6838 u64 64) u92 92),Z2241,Z2241⟩,⟨Z3028,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5302 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z5850,Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z7089,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3314 u127 127),Z7756,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5402 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u103 Z1798 103),(R Z6250 u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2654,(R Z7291 u64 64),Z2654,Z2654⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4782,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),Z5606,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2065 103),Z6660,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2890 u88 88),Z7534,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z5193,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1369,Z5741,Z1369,Z1369⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6875,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3056,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3056,Z3056⟩⟩,⟨⟨(R u76 Z501 76),Z5328,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1552 u78 78),Z5980,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2527 49),(R Z7136 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3340,Z7803,Z3340,Z3340⟩⟩,⟨⟨(R Z908 u17 17),Z5441,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1828,(R Z6406 u92 92),Z1828,Z1828⟩,⟨Z2674,Z7327,Z2674,Z2674⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4812 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z5635,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2149 44),(R (R Z6752 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2962,(R (R Z7575 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u103 Z336 103),Z5228,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1414,Z5776,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5351 u63 63) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6036,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2574,Z7206,Z2574,Z2574⟩,⟨Z3422,(R Z7847 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z955,(R (R Z5476 u38 38) u102 102),Z955,Z955⟩,⟨Z1856,(R (R Z6462 u24 24) u88 88),Z1856,Z1856⟩,⟨Z2734,(R (R Z7352 u64 64) u92 92),Z2734,Z2734⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z5526,Z991,Z991⟩,⟨(R u103 Z2010 103),(R Z6516 u92 92),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2816 103),Z7496,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z179,(R (R Z4859 u38 38) u102 102),Z179,Z179⟩,⟨(R u93 Z1286 93),Z5689,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2198 44),(R (R Z6819 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2989,(R Z7611 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z5276 u63 63) u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5813 u38 38) u63 63) u102 102) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z7026 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3208,(R (R Z7729 u64 64) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5381 u63 63) u127 127),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6192 u92 92),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2616 113),(R Z7245 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u92 92),(R (R Z5585 u63 63) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2030,Z6570,Z2030,Z2030⟩,⟨Z2867,(R Z7516 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z247,Z4887,Z247,Z247⟩,⟨Z1343,(R (R Z5720 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u44 Z2247 44),Z6843,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3035,(R (R Z7643 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨Z459,Z5310,Z459,Z459⟩,⟨(R u29 Z1504 29),(R (R Z5859 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z7099,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,(R Z7768 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5409,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u103 Z1809 103),Z6272,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2662,Z7310,Z2662,Z2662⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4788,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5611,Z1114,Z1114⟩,⟨Z2076,Z6680,Z2076,Z2076⟩,⟨(R u49 Z2895 49),Z7554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z302,Z5198,Z302,Z302⟩,⟨Z1400,(R (R Z5752 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3066 44),(R (R Z7664 u24 24) u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z524,Z5337,Z524,Z524⟩,⟨(R u29 Z1556 29),Z5990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R Z7172 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3355,(R Z7807 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z923,Z5452,Z923,Z923⟩,⟨(R u44 Z1833 44),Z6418,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2678,(R (R Z7334 u24 24) u88 88),Z2678,Z2678⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4825 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z5649 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2156,Z6770,Z2156,Z2156⟩,⟨Z2968,(R Z7579 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u103 Z345 103),Z5240,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1420,(R (R Z5785 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2330 45),(R (R Z6972 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7696 u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),Z5358,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6056 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),Z7217,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3430⟩,⟨⟨(R Z962 u17 17),(R (R (R (R Z5480 u38 38) u63 63) u102 102) u127 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1865 u108 108),(R (R Z6474 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2757 u38 38),Z7364,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3843,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z998,Z5536,Z998,Z998⟩,⟨(R u103 Z2016 103),(R (R Z6530 u64 64) u92 92),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z184 76),Z4865,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1299 93),Z5702,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,(R (R Z6824 u24 24) u88 88),Z2231,Z2231⟩,⟨Z2993,(R Z7622 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z5282 u38 38) u102 102),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1492 93),Z5839,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,Z7055,Z2469,Z2469⟩,⟨Z3303,Z7733,Z3303,Z3303⟩⟩,⟨⟨Z742,(R (R Z5386 u38 38) u102 102),Z742,Z742⟩,⟨Z1785,Z6216,Z1785,Z1785⟩,⟨Z2645,Z7262,Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4768,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z5593,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2050,Z6584,Z2050,Z2050⟩,⟨Z2872,(R (R Z7521 u64 64) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u14 Z261 14),Z4895,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1354 u92 92),(R (R (R (R Z5724 u38 38) u63 63) u102 102) u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2254 44),(R Z6855 u64 64),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3047 u127 127),(R (R Z7649 u24 24) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u14 Z477 14),Z5315,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1509 29),Z5869,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,Z7774,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z5417 u63 63) u127 127),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1819,(R Z6360 u92 92),Z1819,Z1819⟩,⟨Z2666,Z7317,Z2666,Z2666⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4796,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1131,(R (R Z5619 u38 38) u102 102),Z1131,Z1131⟩,⟨(R u109 Z2115 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z7563 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z317,Z5206,Z317,Z317⟩,⟨Z1404,(R (R Z5758 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u109 Z2317 109),Z6918,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3074 u64 64),(R (R Z7674 u24 24) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z5341,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1581 93),Z6000,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R Z7177 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3382,Z7815,Z3382,Z3382⟩⟩,⟨⟨Z929,Z5462,Z929,Z929⟩,⟨Z1837,Z6436,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R Z7339 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3689⟩⟩,⟨⟨⟨Z148,Z4835,Z148,Z148⟩,⟨Z1191,Z5656,Z1191,Z1191⟩,⟨Z2180,Z6796,Z2180,Z2180⟩,⟨Z2973,(R (R Z7587 u64 64) u92 92),Z2973,Z2973⟩⟩,⟨⟨Z354,Z5247,Z354,Z354⟩,⟨Z1431,(R (R Z5798 u38 38) u102 102),Z1431,Z1431⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6978 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3175,(R Z7702 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z557,(R (R Z5364 u38 38) u102 102),Z557,Z557⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7224,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3458⟩,⟨⟨Z970,Z5497,Z970,Z970⟩,⟨(R Z1869 u108 108),(R (R Z6482 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2771,(R Z7369 u64 64),Z2771,Z2771⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R (R Z5550 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u103 Z2022 103),Z6540,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R (R Z7506 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z194,(R (R Z4870 u38 38) u102 102),Z194,Z194⟩,⟨Z1321,(R (R Z5707 u63 63) u127 127),Z1321,Z1321⟩,⟨(R Z2237 u108 108),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,(R (R (R Z7634 u24 24) u88 88) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z420 1),Z5295,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1496 93),Z5845,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2477 80),(R (R Z7083 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3308,Z7743,Z3308,Z3308⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5397,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1789 u33 33),Z6240,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2650,(R Z7271 u64 64),Z2650,Z2650⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4775 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z5601,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2061 103),(R Z6598 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2880,Z7528,Z2880,Z2880⟩⟩,⟨⟨Z285,(R (R Z4900 u63 63) u127 127),Z285,Z285⟩,⟨Z1358,Z5736,Z1358,Z1358⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6861,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3051 u127 127),(R (R Z7655 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z489 76),Z5324,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1530 93),Z5956,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,(R Z7786 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z895,(R (R Z5430 u63 63) u127 127),Z895,Z895⟩,⟨(R u44 Z1823 44),Z6396,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2670,(R Z7321 u92 92),Z2670,Z2670⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4802,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z5623 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u109 Z2128 109),(R Z6730 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R (R Z7569 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z5213 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1408 u92 92),Z5770,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z6949,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R (R Z7678 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z539 76),Z5346,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1593 93),Z6016,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z7202,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,Z7834,Z3399,Z3399⟩⟩,⟨⟨(R Z933 u81 81),Z5471,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1848,(R (R Z6454 u24 24) u88 88),Z1848,Z1848⟩,⟨(R u113 Z2719 113),(R Z7345 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3726⟩⟩,⟨⟨⟨Z164,Z4843,Z164,Z164⟩,⟨(R Z1196 u88 88),Z5660,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z6806 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,(R Z7596 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5257 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1438 u12 12),(R (R Z5804 u38 38) u102 102),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2361 109),(R (R Z6991 u64 64) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3195,(R Z7709 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5371,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1736 u33 33),Z6136,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2602 113),(R (R Z7230 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩,⟨⟨Z980,(R (R Z5507 u63 63) u127 127),Z980,Z980⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2781 u102 102),Z7383,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3813,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z986 u81 81),Z5522,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u103 Z2007 103),(R Z6500 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2786 u102 102),Z7491,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u76 Z175 76),Z4849,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1254,(R (R Z5673 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u44 Z2193 44),Z6815,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2986,Z7607,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z5268 u38 38) u102 102),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5810 u38 38) u63 63) u102 102) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z7010,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3205,(R (R Z7722 u64 64) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5378,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1758,(R (R Z6186 u24 24) u88 88),Z1758,Z1758⟩,⟨(R u113 Z2613 113),(R Z7239 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z5569,Z1031,Z1031⟩,⟨(R u103 Z2027 103),Z6560,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R (R Z5716 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u44 Z2243 44),Z6839,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3029,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z447 65),Z5307,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R Z5851 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z7093,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3315 u127 127),(R Z7758 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z776,Z5404,Z776,Z776⟩,⟨Z1799,(R Z6252 u92 92),Z1799,Z1799⟩,⟨Z2659,Z7307,Z2659,Z2659⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4783 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1091 u81 81),(R (R Z5607 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z2066 103),Z6664,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2891 u88 88),Z7536,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5195,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1370,Z5748,Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R Z6877 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3060 44),(R (R Z7661 u24 24) u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z505,Z5330,Z505,Z505⟩,⟨Z1553,(R (R Z5982 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z7146,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3341,Z7804,Z3341,Z3341⟩⟩,⟨⟨Z920,(R (R Z5442 u63 63) u127 127),Z920,Z920⟩,⟨(R u44 Z1829 44),(R Z6408 u92 92),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2675,(R Z7331 u64 64),Z2675,Z2675⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z5641,Z1146,Z1146⟩,⟨(R u44 Z2150 44),Z6759,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2964,(R (R Z7576 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u103 Z341 103),Z5229,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1415,Z5777,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z6963,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R (R Z7687 u24 24) u64 64) u88 88),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z545 76),Z5353,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6046,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,Z7209,Z2575,Z2575⟩,⟨Z3424,(R Z7851 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z958 u17 17),(R (R Z5477 u38 38) u102 102),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1857,(R (R Z6464 u24 24) u88 88),Z1857,Z1857⟩,⟨Z2736,Z7354,Z2736,Z2736⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z5530,Z992,Z992⟩,⟨(R u103 Z2012 103),(R Z6520 u92 92),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2817,Z7498,Z2817,Z2817⟩⟩,⟨⟨Z180,Z4861,Z180,Z180⟩,⟨(R u93 Z1287 93),Z5690,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),(R (R Z6820 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2990,Z7618,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z5278 u38 38) u102 102),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1489 93),(R (R Z5814 u38 38) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7039,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3209,(R Z7730 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5383 u38 38) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1762 u97 97),Z6196,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z7247 u64 64) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5586 u63 63) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2047,Z6572,Z2047,Z2047⟩,⟨Z2868,(R Z7517 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4888 u63 63) u127 127),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1350,(R (R Z5721 u38 38) u102 102),Z1350,Z1350⟩,⟨(R u44 Z2248 44),(R Z6847 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3041,(R (R Z7644 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z5311 u63 63) u127 127),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5861 u63 63) u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z7770,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5414 u63 63) u127 127),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u103 Z1810 103),Z6284,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2663,Z7311,Z2663,Z2663⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4790 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),Z5615,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2082 u102 102),Z6692,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u113 Z2921 113),Z7555,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z305,(R (R Z5199 u38 38) u102 102),Z305,Z305⟩,⟨Z1401,(R (R Z5754 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R Z6890 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,(R (R Z7665 u24 24) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z525,Z5338,Z525,Z525⟩,⟨(R u29 Z1565 29),Z5992,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z7174,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z7809,Z3357,Z3357⟩⟩,⟨⟨Z924,(R (R Z5455 u38 38) u102 102),Z924,Z924⟩,⟨Z1834,Z6420,Z1834,Z1834⟩,⟨Z2679,(R (R Z7335 u24 24) u88 88),Z2679,Z2679⟩,Z3649⟩⟩,⟨⟨⟨Z139,Z4826,Z139,Z139⟩,⟨Z1186,(R (R Z5651 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2170,Z6774,Z2170,Z2170⟩,⟨Z2969,(R Z7580 u92 92),Z2969,Z2969⟩⟩,⟨⟨(R u103 Z346 103),Z5244,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1422,Z5786,Z1422,Z1422⟩,⟨(R u45 Z2332 45),(R (R Z6974 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7697 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,Z5359,Z550,Z550⟩,⟨(R u80 Z1642 80),(R Z6058 u92 92),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2579 49),Z7218,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩,⟨⟨Z967,Z5490,Z967,Z967⟩,⟨(R Z1866 u108 108),(R (R Z6476 u24 24) u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2762,Z7365,Z2762,Z2762⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z999,(R (R Z5542 u38 38) u102 102),Z999,Z999⟩,⟨(R u103 Z2019 103),(R (R Z6532 u64 64) u92 92),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R (R Z7502 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z185 76),Z4866,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1304 u81 81),(R (R Z5704 u63 63) u127 127),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2232,(R (R Z6825 u24 24) u88 88),Z2232,Z2232⟩,⟨Z2994,(R Z7626 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5283 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1493 93),Z5840,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2471 80),(R (R Z7056 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3304,Z7735,Z3304,Z3304⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5387 u38 38) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6224,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2646,(R Z7264 u64 64),Z2646,Z2646⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),Z5596,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6588,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2874,Z7522,Z2874,Z2874⟩⟩,⟨⟨(R u14 Z264 14),Z4896,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1355 u92 92),Z5732,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2256 44),Z6857,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3048 u127 127),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u14 Z478 14),Z5316,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5870 u63 63) u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R Z7775 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5418,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u44 Z1820 44),Z6366,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2667,Z7318,Z2667,Z2667⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,(R (R Z5620 u38 38) u102 102),Z1138,Z1138⟩,⟨(R u109 Z2116 109),(R Z6720 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z7565 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z5207 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1405,(R (R Z5759 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u109 Z2318 109),Z6946,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3079,(R (R Z7675 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R Z535 u12 12),Z5342,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z7178,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7816 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5463 u63 63) u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u44 Z1838 44),Z6440,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2708 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3690⟩⟩,⟨⟨⟨Z160,Z4836,Z160,Z160⟩,⟨Z1192,Z5657,Z1192,Z1192⟩,⟨Z2182,Z6801,Z2182,Z2182⟩,⟨Z2975,Z7589,Z2975,Z2975⟩⟩,⟨⟨Z357,Z5248,Z357,Z357⟩,⟨(R Z1434 u12 12),(R (R Z5799 u38 38) u102 102),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6979 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3176,(R (R Z7704 u64 64) u92 92),Z3176,Z3176⟩⟩,⟨⟨Z564,Z5366,Z564,Z564⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z6122 u24 24) u88 88),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u49 Z2589 49),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3460⟩,⟨⟨Z971,Z5503,Z971,Z971⟩,⟨(R Z1870 u108 108),(R (R Z6484 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2773,Z7371,Z2773,Z2773⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R (R Z5552 u38 38) u102 102),Z1009,Z1009⟩,⟨(R u103 Z2023 103),Z6546,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,(R (R Z7507 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4872 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R (R Z5708 u38 38) u102 102),Z1322,Z1322⟩,⟨(R Z2238 u108 108),(R Z6829 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2998,(R (R (R Z7635 u24 24) u88 88) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z421 1),Z5296,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1497 93),Z5847,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2481 80),(R Z7084 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3311 u127 127),Z7745,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z5399,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6244,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2651,Z7278,Z2651,Z2651⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4777,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z5602,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2062 103),Z6606,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2883,Z7529,Z2883,Z2883⟩⟩,⟨⟨(R Z294 u78 78),Z4901,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z5737 u63 63) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6862 u64 64),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3052,(R (R Z7656 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z495,Z5325,Z495,Z495⟩,⟨(R u93 Z1531 93),Z5964,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,(R Z7790 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z904 u17 17),Z5432,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1825,(R Z6398 u64 64),Z1825,Z1825⟩,⟨Z2671,Z7323,Z2671,Z2671⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4803,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z5624 u38 38) u63 63) u102 102) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2133 u97 97),(R (R Z6736 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2953,(R (R Z7570 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z332,Z5215,Z332,Z332⟩,⟨(R Z1409 u92 92),Z5772,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),Z6953,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3099 u108 108),(R (R Z7680 u24 24) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u76 Z541 76),Z5347,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1604 u127 127),Z6020,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2556 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,Z7840,Z3412,Z3412⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5472 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1850,(R (R Z6456 u24 24) u88 88),Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R Z7347 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3729⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4845,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1197 u88 88),Z5661,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2186 u108 108),Z6808,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2982,Z7597,Z2982,Z2982⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5259 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1439 u12 12),(R (R Z5805 u38 38) u102 102),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6993,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3196,(R Z7710 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5372 u63 63) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6166 u64 64),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2603 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩,⟨⟨Z981,(R (R Z5508 u63 63) u127 127),Z981,Z981⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2782,Z7385,Z2782,Z2782⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35314 ok35314)
