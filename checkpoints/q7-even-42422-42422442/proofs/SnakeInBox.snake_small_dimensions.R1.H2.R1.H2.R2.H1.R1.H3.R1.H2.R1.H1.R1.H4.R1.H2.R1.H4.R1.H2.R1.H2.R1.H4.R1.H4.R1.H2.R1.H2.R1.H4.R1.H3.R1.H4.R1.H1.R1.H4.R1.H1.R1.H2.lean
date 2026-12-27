import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s21601 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918839888039215168) (lf 90117) (lf 90117)) (node (lf 4362477615) (lf 8265105211006091182126) (lf 4362477615) (lf 4362477615)) (node (lf 135804250415255) (lf 1062940780652232742) (lf 135804250415255) (lf 135804250415255)) (lf 3219847)) (node (node (lf 918828891447050372) (lf 954857684640038928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 9371954912317672259668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 7231799298206673846292) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 237595) (lf 810743593928343580) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 747682760227078164) (lf 8523358271) (lf 8523358271)) (node (lf 197919140266084) (lf 882795693897973796) (lf 197919140266084) (lf 197919140266084)) (lf 3309943)) (node (node (lf 1333122668064800806) (lf 9298113863140357341214) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 1663115) (lf 1130537659237564472) (lf 1663115) (lf 1663115)) (lf 16980549845) (lf 864780749256523806))) (node (node (node (lf 1597587) (lf 1144026466477916236) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 9298077846437966217268) (lf 12282405043) (lf 12282405043)) (node (lf 1777879) (lf 6124985642184786214924) (lf 1777879) (lf 1777879)) (lf 3375385)) (node (node (lf 44533509398541) (lf 1135006070465789968) (lf 44533509398541) (lf 44533509398541)) (node (lf 106115288719541) (lf 138000521560112) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 6789194534027151147028) (lf 843877) (lf 843877)) (lf 3293511)) (node (node (lf 12819095695) (lf 1008906378532012060) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 85222218334230) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 8707836070477622345764) (lf 15906676909) (lf 15906676909)) (lf 3506559)) (node (node (lf 59926403915789) (lf 8264952087519248678956) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 138003205521488) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880247) (lf 864785690951942188))) (node (node (node (lf 13221798021) (lf 1135030262339436640) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 8265060179407863906358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 6494001588452941152268) (lf 2056415) (lf 2056415)) (lf 3522847)) (node (node (lf 954862087049461892) (lf 1008918473160097808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 138004682309742) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 9076536757075279380502) (lf 1892515) (lf 1892515)) (lf 3490135)) (node (node (lf 1351717) (lf 1144030862041055260) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 1130537657895387172) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911023) (lf 828759095439196208) (lf 16040911023) (lf 16040911023)) (lf 138549404860432)) (node (node (lf 130304812884133) (lf 9371864818334892130348) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 747674513084563468) (lf 1728595) (lf 1728595)) (lf 135256306548920) (lf 954858789453594670))) (node (node (node (lf 9195012228) (lf 138546786828304) (lf 9195012228) (lf 9195012228)) (node (lf 1499191) (lf 8265105220901695832128) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 6493992582353198022670) (lf 8389369933) (lf 8389369933)) (lf 3457327)) (node (node (lf 118209782210711) (lf 819741997224149020) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 85221547245580) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 7969786163542802956324) (lf 15369543845) (lf 15369543845)) (lf 3342691)) (node (node (lf 819750800901554310) (lf 8264925058224903012382) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1892551) (lf 891809493645049904) (lf 1892551) (lf 1892551)) (lf 16577896691) (lf 116559171977244)) (node (node (lf 97318524477583) (lf 8264961095818015064110) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771093) (lf 828743704423890964) (lf 134704738771093) (lf 134704738771093)) (lf 9335178535360133824700) (lf 1135006073083625524)))) (node (node (node (node (lf 1138821) (lf 963875884313002048) (lf 1138821) (lf 1138821)) (node (lf 3288702993) (lf 9371954891426951331886) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 972878683709308984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 25840603750411) (lf 1144008871808172048) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651826838) (lf 9372081019704308629600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 6789140490831622602772) (lf 1827031) (lf 1827031)) (lf 3408193)) (node (node (lf 1269899) (lf 954858784151683100) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 85222083919892) (lf 4228243487) (lf 4228243487)) (node (lf 15906726059) (lf 891802891542118436) (lf 15906726059) (lf 15906726059)) (lf 3375485)) (node (node (lf 7181033515) (lf 9372080983420424912926) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 107762542051396) (lf 42336231399437) (lf 42336231399437)) (lf 16443416757) (lf 954852741804097566))) (node (node (node (lf 4630618117) (lf 1135023665269669972) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 9298113875234985246772) (lf 16308953267) (lf 16308953267)) (node (lf 1843417) (lf 666609717644263436) (lf 1843417) (lf 1843417)) (lf 3522841)) (node (node (lf 1204243) (lf 954863182198259728) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 107762542510148) (lf 105565532897460) (lf 105565532897460)) (node (lf 827427) (lf 972858890352525332) (lf 827427) (lf 827427)) (lf 3391821)) (node (node (lf 1835166) (lf 954868679756480540) (lf 1835166) (lf 1835166)) (node (lf 12953559225) (lf 792723704772952100) (lf 12953559225) (lf 12953559225)) (node (lf 139104127590605) (lf 1071946878650482724) (lf 139104127590605) (lf 139104127590605)) (lf 94568939094032)) (node (node (lf 90673421238059478307651596) (lf 8264961094718503436332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 138004547862608) (lf 16040648847) (lf 16040648847)) (lf 16577781975) (lf 954857684640227372))) (node (node (node (lf 2617434119) (lf 1144052854756982908) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 8265105215404137693238) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728667) (lf 792710507210866700) (lf 1728667) (lf 1728667)) (lf 3326247)) (node (node (lf 2080563219) (lf 1008922871206674448) (lf 2080563219) (lf 2080563219)) (node (lf 1564827) (lf 1130481581190922252) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 6789149506826970382372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067)) (node (node (lf 88255274414894044026257412) (lf 1135030259721961500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295867589) (lf 828753601303609382) (lf 14295867589) (lf 14295867589)) (node (lf 17114718443) (lf 1062950674377801784) (lf 17114718443) (lf 17114718443)) (lf 86865915133980)) (node (node (lf 8707655931444491223180) (lf 9298122878036193493036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309215443) (lf 76974941601804) (lf 16309215443) (lf 16309215443)) (lf 1040507) (lf 1135002774548742190))) (node (node (node (lf 11476770955) (lf 810734797835190288) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 7896161338824648720460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 738668409583337486) (lf 15101305037) (lf 15101305037)) (lf 3391797)) (node (node (lf 963870385950048390) (lf 1008893184392282140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 738675560569667598) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 9002803831672416895012) (lf 7047274567) (lf 7047274567)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 7896017198347805163550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277897) (lf 96767425970224) (lf 13356277897) (lf 13356277897)) (lf 9224480056519836713138) (lf 123156241842204)) (node (node (lf 131404458746023) (lf 7896071250339426730030) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406036) (lf 747680010642702358) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678942) (lf 864791194952532022)))) (node (node (node (node (lf 1138823) (lf 1135012670153392192) (lf 1138823) (lf 1138823)) (node (lf 106114751783085) (lf 9297978767246163886132) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288983) (lf 108860778807366) (lf 6510288983) (lf 6510288983)) (lf 3244303)) (node (node (lf 9961448981879765196806) (lf 1008901980485435408) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3825655861) (lf 137998239858702) (lf 3825655861) (lf 3825655861)) (node (lf 1826975) (lf 7969732111551181389844) (lf 1826975) (lf 1826975)) (lf 3195205)) (node (node (lf 10478164998020038606860) (lf 1144009971319816220) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 85222084116500) (lf 12953575599) (lf 12953575599)) (node (lf 13429720636300764741676) (lf 9002902910864219226148) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473789)) (node (node (lf 11745452171) (lf 7822203208151649861676) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 138001863475268) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 1134996726899245086))) (node (node (node (lf 10000343173) (lf 1008923975214694486) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 9371909858729212428340) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 6493992581253686394892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473693)) (node (node (lf 1220629) (lf 1144014369366392848) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 138001997955142) (lf 516123) (lf 516123)) (node (lf 942147) (lf 6493992586751244533782) (lf 942147) (lf 942147)) (lf 3244369)) (node (node (lf 1835200) (lf 954875276826345500) (lf 1835200) (lf 1835200)) (node (lf 565315) (lf 882795697320525860) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 6789194543922755797030) (lf 1957999) (lf 1957999)) (lf 100066497314832)) (node (node (lf 130304007577771) (lf 7822284272944942678060) (lf 130304007577771) (lf 130304007577771)) (node (lf 130856783528078) (lf 138003205652568) (lf 130856783528078) (lf 130856783528078)) (lf 9372058511608756486326) (lf 1135001675037114412))) (node (node (node (lf 10134560903) (lf 95660598853648) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460757) (lf 9371954895824997842998) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 972854491232206860) (lf 1810525) (lf 1810525)) (lf 3506473)) (node (node (lf 3691175943) (lf 1135024762163740688) (lf 3691175943) (lf 3691175943)) (node (lf 1400987) (lf 1130494775330652172) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 7969741127546529169444) (lf 7315693637) (lf 7315693637)) (lf 3539291)) (node (node (lf 810742502000967812) (lf 7527046288075924013086) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 91269867831334) (lf 125908377247941) (lf 125908377247941)) (node (lf 1949932) (lf 972885278631592004) (lf 1949932) (lf 1949932)) (lf 95668450738204)) (node (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 828740405889007630) (lf 64327135043605) (lf 64327135043605)) (lf 2056427) (lf 864790095440904244))) (node (node (node (lf 24740957921293) (lf 1008893184392282128) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957927) (lf 8265105227498765598796) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353229) (lf 8781388847497343172622) (lf 16980353229) (lf 16980353229)) (lf 3408183)) (node (node (lf 5972877333) (lf 819749693805658140) (lf 5972877333) (lf 5972877333)) (node (lf 16980123837) (lf 1130511268139532302) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 7969822192339821985828) (lf 6912794663) (lf 6912794663)) (lf 3244399)) (node (node (lf 3825606695) (lf 7822239229252087496734) (lf 3825606695) (lf 3825606695)) (node (lf 13289160840) (lf 1107982275759226928) (lf 13289160840) (lf 13289160840)) (lf 68727329169461) (lf 138546787147804)) (node (node (lf 8781442908838841073806) (lf 7822338317239982850094) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 747687707224096804) (lf 48934106488855) (lf 48934106488855)) (lf 8523849825) (lf 954863182198366262)))) (node (node (node (node (lf 1204363) (lf 954875282128011340) (lf 1204363) (lf 1204363)) (node (lf 105564995961004) (lf 9371810779537410097204) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564384981) (lf 6789041407241773760524) (lf 14564384981) (lf 14564384981)) (lf 3457297)) (node (node (lf 783713206178758790) (lf 918833285130780688) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 91268592222235) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 6789149498030877360148) (lf 6510338129) (lf 6510338129)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 1008905279020367900) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 792718756635082774) (lf 17114325175) (lf 17114325175)) (node (lf 15906726061) (lf 1071946878650286116) (lf 15906726061) (lf 15906726061)) (lf 3383707)) (node (node (lf 26941055131685) (lf 9371729710346070769708) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 1130534361507938372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13798732086116386390102) (lf 783720904101576748))) (node (node (node (lf 11074117765) (lf 1135024762163740739) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 7527136373262611120182) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 7969732107153134878732) (lf 2056413) (lf 2056413)) (lf 3408159)) (node (node (lf 46732801187861) (lf 1135012667535654928) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 10402988136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 7969732112650693017622) (lf 1876163) (lf 1876163)) (lf 3539285)) (node (node (lf 1351843) (lf 1144026463994478620) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 972867689868099620) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 828753597881057318) (lf 1958123) (lf 1958123)) (lf 116553870237712)) (node (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791060496) (lf 138005084799080) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 16443449529) (lf 810743601377476654))) (node (node (node (lf 11208351879) (lf 112155286536208) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 9371864829330008408128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321693) (lf 6051207674188580175886) (lf 6510321693) (lf 6510321693)) (lf 3506477)) (node (node (lf 100615985488019) (lf 1144052852273938448) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 891797947766325260) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 6789194542823244169252) (lf 15906676933) (lf 15906676933)) (lf 3473761)) (node (node (lf 8412526040113556504708) (lf 9371720695450234617886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468220762288046086) (lf 1130534359494672422) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 1949872) (lf 105564055535644)) (node (node (lf 61026049777679) (lf 8264952088618760306734) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726246480931749908) (lf 1098956383531728910) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1139548161054703836) (lf 954862082686738484))) (node (node (node (lf 94567463469188) (lf 810742494416699408) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802102669479) (lf 9372081008709192351820) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338079) (lf 792711606722494478) (lf 6510338079) (lf 6510338079)) (lf 3522871)) (node (node (lf 153937533648916) (lf 963864884028997660) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564735) (lf 1130533258372415502) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 9076626836764408348708) (lf 16577781959) (lf 16577781959)) (lf 3195253)) (node (node (lf 7046832165) (lf 9298077834343338311710) (lf 7046832165) (lf 7046832165)) (node (lf 1679563) (lf 972878684984377400) (lf 1679563) (lf 1679563)) (lf 16443662549) (lf 783715955963707422)) (node (node (lf 1450033) (lf 9371864819434403758126) (lf 1450033) (lf 1450033)) (node (lf 103366625961301253300994070) (lf 90169081135140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 211114689265728) (lf 1008906378532118582))))) (node (node (node (node (node (lf 90119) (lf 918839882200670272) (lf 90119) (lf 90119)) (node (lf 3288719377) (lf 9298122879135705120814) (lf 3288719377) (lf 3288719377)) (node (lf 9076798002144061571270) (lf 828759097586679856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3318163)) (node (node (lf 112161729912964) (lf 963864884028997648) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925158) (lf 9298167937122211463254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 675621313334919188) (lf 1843423) (lf 1843423)) (lf 3506491)) (node (node (lf 253979) (lf 819750793317302300) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 792718756500865044) (lf 4228309039) (lf 4228309039)) (node (lf 7449976939) (lf 8707745998485074772004) (lf 7449976939) (lf 7449976939)) (lf 3449251)) (node (node (lf 1400875) (lf 9371900839435329765406) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1107986673805738040) (lf 1679437) (lf 1679437)) (lf 16980549813) (lf 864777994370547742))) (node (node (node (lf 7158066364012550996100) (lf 1144026463994478659) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 9371864822732938641460) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 6493920523659648335884) (lf 15101272277) (lf 15101272277)) (lf 3408153)) (node (node (lf 1225005488064806924) (lf 1144013269854748688) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12416639157) (lf 101165472743480) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 828743702276407316) (lf 876645) (lf 876645)) (lf 3342663)) (node (node (lf 8191210140077751713934) (lf 1135007169977434140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 747687700647411739) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980484301) (lf 8781623046772594769956) (lf 16980484301) (lf 16980484301)) (lf 3277185)) (node (node (lf 90671650296583557193433100) (lf 9297969755648862617644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472097464460) (lf 10402725968) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17114783975) (lf 918828892922937388))) (node (node (node (lf 1543626759) (lf 1135030259721961539) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593222676) (lf 9371864823832450269238) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1826971) (lf 6789149493632830849036) (lf 1826971) (lf 1826971)) (lf 3309861)) (node (node (lf 954862087049461892) (lf 1135019264605519888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 138005084962932) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 747680008495218710) (lf 1990891) (lf 1990891)) (lf 3539287)) (node (node (lf 3557138469) (lf 1008923970718318620) (lf 3557138469) (lf 3557138469)) (node (lf 11953940561512599404548) (lf 792724804284579878) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2089199) (lf 8707691961886615994416) (lf 2089199) (lf 2089199)) (lf 139648916504592)) (node (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 792710509358350348) (lf 5839167571) (lf 5839167571)) (lf 16510550200) (lf 963865983540813870))) (node (node (node (lf 1006739467) (lf 139646432673808) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 9298122889031309770816) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241755165) (lf 6789140487533087719438) (lf 6241755165) (lf 6241755165)) (lf 3244337)) (node (node (lf 819742003734659206) (lf 918821190502694940) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 137998105378828) (lf 4094074909) (lf 4094074909)) (node (lf 1099008066820014244) (lf 792723701350400036) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178857)) (node (node (lf 1035927981531652258) (lf 9297942726354516951070) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630343) (lf 96767425773616) (lf 1630343) (lf 1630343)) (lf 16443662515) (lf 116553870237724)) (node (node (lf 131403519221927) (lf 9297978763947629002798) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470204565) (lf 972858892500008980) (lf 134704470204565) (lf 134704470204565)) (lf 8523800687) (lf 1135006070465912884)))) (node (node (node (node (lf 1204357) (lf 963875879145463872) (lf 1204357) (lf 1204357)) (node (lf 35737416605713) (lf 9372080992216517935150) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777753) (lf 101164197412920) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 9961376916589078724614) (lf 864786790262095888) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9076653868811560468630) (lf 85221547507724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 7231862348601457147924) (lf 17114587351) (lf 17114587351)) (lf 3440961)) (node (node (lf 10478020865789331144716) (lf 963865983540641820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 137998642053140) (lf 8523341871) (lf 8523341871)) (node (lf 9224444023324234301610) (lf 7969885242734605287460) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869)) (node (node (lf 11745468587) (lf 6641611587432091074604) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 138001863278660) (lf 59928820162629) (lf 59928820162629)) (lf 139104664461493) (lf 954849988058832926))) (node (node (node (lf 4630683653) (lf 1135023662652096579) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 9371900851529957670964) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 6051207673089068548108) (lf 778333) (lf 778333)) (lf 3375389)) (node (node (lf 1543675923) (lf 963870381587218448) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 138001863737412) (lf 499755) (lf 499755)) (node (lf 876647) (lf 9076770943156391444500) (lf 876647) (lf 876647)) (lf 3457357)) (node (node (lf 15033958558) (lf 963875879145439260) (lf 15033958558) (lf 15033958558)) (node (lf 12953559217) (lf 1130500274499485732) (lf 12953559217) (lf 12953559217)) (node (lf 139104127590573) (lf 1098968476817358884) (lf 139104127590573) (lf 139104127590573)) (lf 107213926793232)) (node (node (lf 90673421238057828838834188) (lf 9297978762848117375020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130856783528134) (lf 138004682096720) (lf 130856783528134) (lf 130856783528134)) (lf 16577781943) (lf 1008900885470511148))) (node (node (node (lf 4764917767) (lf 1144052852273938499) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 9298122883533751631926) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056395) (lf 8707691942095406694412) (lf 2056395) (lf 2056395)) (lf 3375401)) (node (node (lf 3691175955) (lf 1135023662652096528) (lf 3691175955) (lf 3691175955)) (node (lf 2056383) (lf 666609712476880908) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 7231871364596804927524) (lf 7315726437) (lf 7315726437)) (lf 3391835)) (node (node (lf 99517413499013) (lf 1144037459110920220) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 882796796832153638) (lf 15369609413) (lf 15369609413)) (node (lf 17114718439) (lf 7969885260326791331908) (lf 17114718439) (lf 17114718439)) (lf 94568939094044)) (node (node (lf 8707709976289488486540) (lf 9371909854331165917228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 738668413341433870) (lf 1744981) (lf 1744981)) (lf 2072827) (lf 1135002771931029550))) (node (node (node (lf 13624270987) (lf 918821190502694928) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 8265096220299510841420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 7969732108252646506510) (lf 16980386013) (lf 16980386013)) (lf 3424565)) (node (node (lf 963870386419851398) (lf 1144001175226662940) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107741) (lf 1130493675953225742) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 7231952429390097743908) (lf 7047274535) (lf 7047274535)) (lf 3195245)) (node (node (lf 3288653861) (lf 8264952079822667284510) (lf 3288653861) (lf 3288653861)) (node (lf 14564253833) (lf 138000521297968) (lf 14564253833) (lf 14564253833)) (lf 2007157) (lf 123151745310748)) (node (node (lf 131403384938639) (lf 8265006131814288850990) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 828744803935518742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443678910) (lf 864791188510081078)))) (node (node (node (node (lf 1204359) (lf 1135012667535679552) (lf 1204359) (lf 1204359)) (node (lf 11879702701) (lf 7822284277342989189172) (lf 11879702701) (lf 11879702701)) (node (lf 6510288981) (lf 118756383457368) (lf 6510288981) (lf 6510288981)) (lf 3293455)) (node (node (lf 10671480971) (lf 1135002771930857488) (lf 10671480971) (lf 10671480971)) (node (lf 3825655861) (lf 137998642511892) (lf 3825655861) (lf 3825655861)) (node (lf 17114587295) (lf 738671709728833556) (lf 17114587295) (lf 17114587295)) (lf 3227973)) (node (node (lf 85837127663780156267462668) (lf 864790088797028380) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 137998642249748) (lf 12953575583) (lf 12953575583)) (node (lf 13429788191944442740780) (lf 9076689887159191650340) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3506557)) (node (node (lf 15772016811) (lf 7895990184446622285868) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 1062957274601717828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826975260727) (lf 1134993975838007326))) (node (node (node (lf 11074084997) (lf 1008923970718318659) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412517) (lf 9298167918430513791028) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 6789140486433576091660) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 3557007381) (lf 918839882200645648) (lf 3557007381) (lf 3557007381)) (node (lf 1007679) (lf 10402988112) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 7231862349700968775702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375445)) (node (node (lf 303139) (lf 963882476215304220) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1130511269615927332) (lf 581699) (lf 581699)) (node (lf 1648378493627318318) (lf 792724799251415078) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 105564055535632)) (node (node (lf 130303739125925) (lf 7896071249239915102252) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783495310) (lf 129752774836328) (lf 130856783495310) (lf 130856783495310)) (lf 16577896665) (lf 1135001672419401772))) (node (node (node (lf 11208302727) (lf 98959536390160) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 7822338327135587500096) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 8707836057283482812428) (lf 6510321749) (lf 6510321749)) (lf 3375405)) (node (node (lf 5838921751) (lf 1144031961552699408) (lf 5838921751) (lf 5838921751)) (node (lf 2056363) (lf 792718755963994124) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 747687705076613156) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 1026919682631049378) (lf 7822194193255813709854) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 137999850209318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15973843120) (lf 8707836088069808390212) (lf 15973843120) (lf 15973843120)) (lf 98966985670684)) (node (node (lf 26941189316623) (lf 7084360467899201519662) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 78074453032974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072701) (lf 864790088998453300))) (node (node (node (lf 42333143965709) (lf 1134993975837704208) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015777091751) (lf 9298122895628379537484) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 9076536752677232869390) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 5973155863) (lf 864785690750451740) (lf 5973155863) (lf 5973155863)) (node (lf 12685058221) (lf 85221681266702) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 828752498369429540) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 7046832167) (lf 7822284265248361283614) (lf 7046832167) (lf 7046832167)) (node (lf 14497136776) (lf 1130511270958104632) (lf 14497136776) (lf 14497136776)) (lf 13724936101522781798452) (lf 139648916504604)) (node (node (lf 8781505959783715651726) (lf 7896125293534955274286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426915254295) (lf 792723703497883684) (lf 65426915254295) (lf 65426915254295)) (lf 8523849793) (lf 963870386754863158)))) (node (node (node (node (lf 1335435) (lf 954875276826345539) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 639588119879991308) (lf 14564384981) (lf 14564384981)) (lf 3490065)) (node (node (lf 26939175854093) (lf 954862082686615568) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543157) (lf 91269868093478) (lf 4362543157) (lf 4362543157)) (node (lf 6510288977) (lf 7969741118750436147220) (lf 6510288977) (lf 6510288977)) (lf 3211591)) (node (node (lf 10551960982613777399822) (lf 1135006070465789980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 828747553654112278) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639757) (lf 1098968476817162276) (lf 139104127639757) (lf 139104127639757)) (lf 3408255)) (node (node (lf 26941055082509) (lf 7084360466799689891884) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1130537660042870852) (lf 130305886822541) (lf 130305886822541)) (lf 13798700558169410289718) (lf 810742501865848876))) (node (node (node (lf 13221601413) (lf 1144031961552699427) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 7896071254737473241142) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 738667311682322444) (lf 1810587) (lf 1810587)) (lf 3440927)) (node (node (lf 98966046916740) (lf 1144019866924613648) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564861) (lf 16845439080) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 738672809240461334) (lf 1876131) (lf 1876131)) (lf 3359063)) (node (node (lf 1368227) (lf 963886874261880860) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 90170356203556) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 91266445082662) (lf 16040943791) (lf 16040943791)) (lf 117653516083216)) (node (node (lf 130304007577765) (lf 7896125292435443646508) (lf 130304007577765) (lf 130304007577765)) (node (lf 184723389906960) (lf 1130534364192292972) (lf 184723389906960) (lf 184723389906960)) (lf 16510779608) (lf 819750800632234030))) (node (node (node (lf 13355835527) (lf 116553869918224) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 7896161332227578953792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820749) (lf 6124994650483552600078) (lf 6241820749) (lf 6241820749)) (lf 3359023)) (node (node (lf 118208171532435) (lf 774706000279355420) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 85221547048972) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 7231916400593078714404) (lf 15906676901) (lf 15906676901)) (lf 3514795)) (node (node (lf 1368103) (lf 7527055295275178770462) (lf 1368103) (lf 1368103)) (node (lf 1468229558381068294) (lf 828759098861748272) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1933488) (lf 105557613084700)) (node (node (lf 91276186993368266130636814) (lf 9297969756748374245422) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400518164) (lf 675621317093015572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1139548161054703804) (lf 963869287243235380))) (node (node (node (lf 112159649513604) (lf 819749693805658128) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669463) (lf 9298122900026426048596) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604055) (lf 6051207677487115059220) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 1261056277933637652) (lf 1008900880973791260) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362592311) (lf 698140415546802196) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 7305793448880598712356) (lf 16577781927) (lf 16577781927)) (lf 3309941)) (node (node (lf 7046897701) (lf 9371864810638310735902) (lf 7046897701) (lf 7046897701)) (node (lf 15772262603) (lf 101165472481336) (lf 15772262603) (lf 15772262603)) (lf 16443662517) (lf 810737553727979550)) (node (node (lf 3288719405) (lf 8265096203806836424750) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 792724803009511462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371) (lf 1135007172595253302))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954868685058244672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622097) (lf 9371909855430677545006) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191327264458147414166) (lf 96766150705200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326211)) (node (node (lf 1171471) (lf 1008900880973791248) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9371954913417183887446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603743) (lf 9002686729286012026900) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 1302683) (lf 864786790262095900) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 828747553519894548) (lf 4228309023) (lf 4228309023)) (node (lf 7315742795) (lf 8781532974780047196196) (lf 7315742795) (lf 7315742795)) (lf 3187075)) (node (node (lf 3154485291) (lf 9298122870339612098590) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 891820483057057819) (lf 44535388921925) (lf 44535388921925)) (lf 16443547861) (lf 918823944785068062))) (node (node (node (lf 1089541) (lf 963886874261880899) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 7896161325630509187124) (lf 16308936883) (lf 16308936883)) (node (lf 15101272277) (lf 6789068428839538032652) (lf 15101272277) (lf 15101272277)) (lf 3424537)) (node (node (lf 1225023082331250702) (lf 864791188308672528) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 12953526455) (lf 138001058431032) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 7305793440084505690132) (lf 942181) (lf 942181)) (lf 3260747)) (node (node (lf 15101075615) (lf 1144014369366392860) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 747687708499165220) (lf 12953575609) (lf 12953575609)) (node (lf 16980484269) (lf 9076770951952484466724) (lf 16980484269) (lf 16980484269)) (lf 4496523280)) (node (node (lf 90673421238059478307651620) (lf 9371756731943835041836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 16845176912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114783959) (lf 918841537910636588))) (node (node (node (lf 2617368583) (lf 1144037461594194016) (lf 2617368583) (lf 2617368583)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 6789194529629104635916) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 116560313360516) (lf 1144026463994478608) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564851) (lf 138005219180662) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 6789194535126662774806) (lf 1925283) (lf 1925283)) (lf 3211609)) (node (node (lf 3557072901) (lf 1135024762163740700) (lf 3557072901) (lf 3557072901)) (node (lf 11953940565910645915652) (lf 1130500274633703462) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114718383) (lf 96764003221552) (lf 17114718383) (lf 17114718383)) (lf 139646432993296)) (node (node (lf 6936768500368374268044) (lf 9371900847131911159852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 828739306377379852) (lf 14430150867) (lf 14430150867)) (lf 16376332472) (lf 1008901984982138926))) (node (node (node (lf 5033287691) (lf 774706000279355408) (lf 5033287691) (lf 5033287691)) (node (lf 65424633159703) (lf 9371909865326282195008) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 7231862345302922264590) (lf 8389369885) (lf 8389369885)) (lf 3277107)) (node (node (lf 963857191810515078) (lf 954849988058529820) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107765) (lf 1062934733606715404) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 8707655926492527198244) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 1035923583015338118) (lf 7527082316872943042590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 138000521101360) (lf 15503909063) (lf 15503909063)) (lf 16577880275) (lf 117658683621404)) (node (node (lf 131403519221903) (lf 9371765740242601426990) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002018649834406084) (lf 1098959682066612244) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800671) (lf 1144013272338382900)))) (node (node (node (node (lf 1335429) (lf 1008911880586788928) (lf 1335429) (lf 1335429)) (node (lf 4362477585) (lf 7527091336166825705524) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348821) (lf 1062950676256882744) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 9961448974183116652550) (lf 918829986595848208) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1515577) (lf 137998105640972) (lf 1515577) (lf 1515577)) (node (lf 14967038111) (lf 7305649324896429572116) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 1008901980485435420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341855) (lf 972858889278283796) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 891802893152731172) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 11611234443) (lf 7084333445201925619756) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 972885277557686299) (lf 44535388872717) (lf 44535388872717)) (lf 139104664330421) (lf 1008895937332641822))) (node (node (node (lf 4630814725) (lf 1144030864524427348) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 6493929530858903093260) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 3422740499) (lf 1008906378532012048) (lf 3422740499) (lf 3422740499)) (node (lf 516147) (lf 108860778528795) (lf 516147) (lf 516147)) (node (lf 942183) (lf 1107966880113295380) (lf 942183) (lf 942183)) (lf 3178833)) (node (node (lf 15033958558) (lf 1135012667535654940) (lf 15033958558) (lf 15033958558)) (node (lf 12953526449) (lf 828752501791981604) (lf 12953526449) (lf 12953526449)) (node (lf 139104127393965) (lf 1107975676206317604) (lf 139104127393965) (lf 139104127393965)) (lf 95668450738192)) (node (node (lf 90673421238059478307602444) (lf 9371765739143089799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122059348295822) (lf 138005084799056) (lf 122059348295822) (lf 122059348295822)) (lf 16577650871) (lf 1008900880973979692))) (node (node (node (lf 4765048839) (lf 86863432089616) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 9371909859828724056118) (lf 134702591025301) (lf 134702591025301)) (node (lf 1663131) (lf 9002839847275296391180) (lf 1663131) (lf 1663131)) (lf 3408169)) (node (node (lf 3691241495) (lf 1144030862041055248) (lf 3691241495) (lf 3691241495)) (node (lf 1466523) (lf 666609718919331852) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 7305658340891777351716) (lf 7852597349) (lf 7852597349)) (lf 3440987)) (node (node (lf 125906229502117) (lf 1144052852273938460) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 1130511269750145062) (lf 15369674949) (lf 15369674949)) (node (lf 17114718383) (lf 891820485338775620) (lf 17114718383) (lf 17114718383)) (lf 94562496643100)) (node (node (lf 8707709974640019669132) (lf 9298167914032467279916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 747675612596191246) (lf 64327403610181) (lf 64327403610181)) (lf 2089211) (lf 1144009973803499566))) (node (node (node (lf 7453250302387237781643) (lf 954849988058529808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104703966975552176150) (lf 9298113888429124780108) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804045) (lf 738668411193950222) (lf 14832804045) (lf 14832804045)) (lf 3522869)) (node (node (lf 7896026205551422750854) (lf 783720896249823260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 792718756098211854) (lf 12953559221) (lf 12953559221)) (node (lf 7449927751) (lf 7305739405685070168100) (lf 7449927751) (lf 7449927751)) (lf 3244397)) (node (node (lf 3825524773) (lf 9297969747952281223198) (lf 3825524773) (lf 3825524773)) (node (lf 14564237449) (lf 1062946279485440048) (lf 14564237449) (lf 14564237449)) (lf 68727329415221) (lf 123158389325852)) (node (node (lf 7010555477762724118670) (lf 9298023799943902789678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 972859992011636758) (lf 1761367) (lf 1761367)) (lf 1148555360443547838) (lf 918834390481076278)))) (node (node (node (node (lf 1335431) (lf 1144019869408149568) (lf 1335431) (lf 1335431)) (node (lf 12953460911) (lf 7896071253637961613364) (lf 12953460911) (lf 12953460911)) (node (lf 1549291054346977364) (lf 129751499767912) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3375377)) (node (node (lf 10671480967) (lf 1144009971319816208) (lf 10671480967) (lf 10671480967)) (node (lf 4362543159) (lf 90170356465700) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 8707601874500905631764) (lf 1843297) (lf 1843297)) (lf 3260741)) (node (node (lf 1302559) (lf 918833285130780700) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 1130537656821645332) (lf 17114341567) (lf 17114341567)) (node (lf 16980484331) (lf 972867685371740196) (lf 16980484331) (lf 16980484331)) (lf 3539325)) (node (node (lf 8633859947400709554314) (lf 8264925065921484406828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 1130533261996294212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826975162423) (lf 1144003926154002462))) (node (node (node (lf 13221568645) (lf 1135024762163740707) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 9371954894725486215220) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 7231862344203410636812) (lf 1810643) (lf 1810643)) (lf 3522845)) (node (node (lf 5704491029) (lf 954868679756480528) (lf 5704491029) (lf 5704491029)) (node (lf 417835) (lf 16845439056) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 7305649325995941199894) (lf 1892581) (lf 1892581)) (lf 3391829)) (node (node (lf 319523) (lf 1008918473160097820) (lf 319523) (lf 319523)) (node (lf 614467) (lf 891802896575283236) (lf 614467) (lf 614467)) (node (lf 1648386740300070958) (lf 7969786164642314584102) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 105557613084688)) (node (node (lf 130303739125901) (lf 9298023798844391161900) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 138004547862632) (lf 53331750395921) (lf 53331750395921)) (lf 16577896633) (lf 1144008874291871788))) (node (node (node (lf 13355786375) (lf 100059182235664) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 7896125303430559924288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321741) (lf 6051198666989325418510) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 47832447049751) (lf 1135030259721961488) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 1130500272888872972) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 8707610890496253411364) (lf 6778560549) (lf 6778560549)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 7895981169550786134046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1062940781927301158) (lf 1630279) (lf 1630279)) (node (lf 15973843120) (lf 972886378143219782) (lf 15973843120) (lf 15973843120)) (lf 100066497314844)) (node (node (lf 61026184060967) (lf 7527082325669036064814) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 78074453229582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389566573) (lf 918833290969448500))) (node (node (node (lf 42334217707533) (lf 1144001175226662928) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505339063) (lf 9371909871923351961676) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338135) (lf 6494001589552452780046) (lf 6510338135) (lf 6510338135)) (lf 3473719)) (node (node (lf 5973155861) (lf 918828887084204060) (lf 5973155861) (lf 5973155861)) (node (lf 16980091061) (lf 137998239596558) (lf 16980091061) (lf 16980091061)) (node (lf 16040911047) (lf 8707691955289546227748) (lf 16040911047) (lf 16040911047)) (lf 3309935)) (node (node (lf 7046897703) (lf 7822338308443889827870) (lf 7046897703) (lf 7046897703)) (node (lf 14497120392) (lf 101165472284728) (lf 14497120392) (lf 14497120392)) (lf 13724904574675183108148) (lf 139646432993308)) (node (node (lf 8781505959783715618958) (lf 8265060175009817395246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426780905495) (lf 828752500516913188) (lf 65426780905495) (lf 65426780905495)) (lf 8523620417) (lf 963870381587324982)))) (node (node (node (node (lf 1597579) (lf 1008918473160097859) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 7896125296833490157620) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 5534689831825006821388) (lf 15101272279) (lf 15101272279)) (lf 3522833)) (node (node (lf 44531361898509) (lf 963869282075574288) (lf 44531361898509) (lf 44531361898509)) (node (lf 466997) (lf 137999850471462) (lf 466997) (lf 466997)) (node (lf 12986944728738600517712) (lf 747678908983590932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 10671546511) (lf 1144013269854748700) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 137998776270870) (lf 17114325167) (lf 17114325167)) (node (lf 16980484325) (lf 1107975676206120996) (lf 16980484325) (lf 16980484325)) (lf 3441023)) (node (node (lf 59926672416805) (lf 7527082324569524437036) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 138001997496390) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114783987) (lf 819749701120606252))) (node (node (node (lf 11074183301) (lf 1144031964036055126) (lf 11074183301) (lf 11074183301)) (node (lf 93089501971846011145191444) (lf 9298023804341949300790) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827027) (lf 8707601870102859120652) (lf 1827027) (lf 1827027)) (lf 3473695)) (node (node (lf 116558232961156) (lf 954875276826345488) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548467) (lf 129752775065708) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 8707601875600417259542) (lf 1925351) (lf 1925351)) (lf 3408215)) (node (node (lf 1400995) (lf 1008922871206674460) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 137999715991588) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 972868785957175334) (lf 17114718439) (lf 17114718439)) (lf 123156241842192)) (node (node (lf 130304812916909) (lf 8265060173910305767468) (lf 130304812916909) (lf 130304812916909)) (node (lf 184724396580880) (lf 639588122027474956) (lf 184724396580880) (lf 184724396580880)) (lf 16510779576) (lf 864786796906020910))) (node (node (node (lf 11208417415) (lf 117653515763728) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 9298113881832055013440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 6493929531958414721038) (lf 8389369941) (lf 8389369941)) (lf 3408175)) (node (node (lf 100615985488007) (lf 783713199668314140) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575901) (lf 137998105182220) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 7305703376888051138596) (lf 16443547845) (lf 16443547845)) (lf 3539297)) (node (node (lf 3691372583) (lf 7822203200455068467230) (lf 3691372583) (lf 3691372583)) (node (lf 12027736550504384708614) (lf 882802294390292528) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7986913395) (lf 112155286855708)) (node (node (lf 91277957943850287122169894) (lf 9371756733043346669614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 738671711876317204) (lf 119311307530389) (lf 119311307530389)) (lf 1139548161054572732) (lf 1008905283517022260))) (node (node (node (lf 918828891447050372) (lf 864785690750451728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 9371909876321398472788) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054815) (lf 6124994653782087483412) (lf 6376054815) (lf 6376054815)) (lf 3391803)) (node (node (lf 153937533927446) (lf 1135001672419213340) (lf 153937533927446) (lf 153937533927446)) (node (lf 4362592303) (lf 738675560972320788) (lf 4362592303) (lf 4362592303)) (node (lf 15503777959) (lf 882795692287361060) (lf 15503777959) (lf 15503777959)) (lf 3162487)) (node (node (lf 7046897713) (lf 7896161313535881281566) (lf 7046897713) (lf 7046897713)) (node (lf 13758980235) (lf 138001058168888) (lf 13758980235) (lf 13758980235)) (lf 139104664576181) (lf 810734798842003486)) (node (node (lf 35737416622125) (lf 9298113871936450363438) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511405016791359471638) (lf 828753600028540966) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3187075) (lf 1144014371850010678))))) (node (node (node (node (node (lf 1106053) (lf 954868679756505152) (lf 1106053) (lf 1106053)) (node (lf 4362477613) (lf 9298167915131978907694) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061571222) (lf 96766150901808) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)) (node (node (lf 25840603766799) (lf 1135001672419213328) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076626847213796245654) (lf 9372081014206750490710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 6493992585651732906004) (lf 15101321375) (lf 15101321375)) (lf 3375425)) (node (node (lf 1269907) (lf 918829986595848220) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 1130504671472320532) (lf 8523341879) (lf 8523341879)) (node (lf 16040960235) (lf 9002893903664964468772) (lf 16040960235) (lf 16040960235)) (lf 3219847)) (node (node (lf 3154468875) (lf 9298167906335885885470) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162635) (lf 891820488761327684) (lf 59928820162635) (lf 59928820162635)) (lf 16443547829) (lf 918821190502998046))) (node (node (node (lf 1409392645) (lf 1008922871206674499) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 8265096207105371308084) (lf 12282388627) (lf 12282388627)) (node (lf 1777877) (lf 666609716033650700) (lf 1777877) (lf 1777877)) (lf 3473689)) (node (node (lf 1225023082331250700) (lf 918834384642424848) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 12953526453) (lf 107761266884635) (lf 12953526453) (lf 12953526453)) (node (lf 827459) (lf 972858889278717972) (lf 827459) (lf 827459)) (lf 3375437)) (node (node (lf 1573022) (lf 918839882200645660) (lf 1573022) (lf 1573022)) (node (lf 12953575601) (lf 1130494776941264932) (lf 12953575601) (lf 12953575601)) (node (lf 15906480301) (lf 1062939679261524004) (lf 15906480301) (lf 15906480301)) (lf 86865915133968)) (node (node (lf 90673421184014633310388236) (lf 7527091331768779194412) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097415308) (lf 129752774836304) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114783927) (lf 954857689941966892))) (node (node (node (lf 4764852231) (lf 1144037459110920259) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447573) (lf 9371900852629469298742) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056403) (lf 7969786150348663422988) (lf 2056403) (lf 2056403)) (lf 3227943)) (node (node (lf 1237015) (lf 963886874261880848) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 698136016963354636) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 6494001601647080685604) (lf 1990819) (lf 1990819)) (lf 3277145)) (node (node (lf 6778429477) (lf 1144031961552699420) (lf 6778429477) (lf 6778429477)) (node (lf 97926681115943859833552900) (lf 828753594659684379) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1958063) (lf 972874283515314224) (lf 1958063) (lf 1958063)) (lf 89620801110044)) (node (node (lf 8707709976289488486564) (lf 8265105209906579554348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309199059) (lf 76974941405196) (lf 16309199059) (lf 16309199059)) (lf 1024123) (lf 1008901980485607470))) (node (node (node (lf 9597722763) (lf 783713199668314128) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 9372081002112122585152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101305045) (lf 7305649321597894688782) (lf 15101305045) (lf 15101305045)) (lf 3375413)) (node (node (lf 963870386419851410) (lf 963857187447488540) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094009373) (lf 1130533258238197772) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 8781442902787499622436) (lf 7986815079) (lf 7986815079)) (lf 3228009)) (node (node (lf 1035927981061849222) (lf 7822230222052832739358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564253893) (lf 972874286937866288) (lf 14564253893) (lf 14564253893)) (lf 16577880243) (lf 117653516083228)) (node (node (lf 131403384971431) (lf 7822284274044454305838) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117540287063797563540) (lf 738672811387944982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457101795695841518534718) (lf 1144013269854871604)))) (node (node (node (node (lf 1597573) (lf 1008911876090257472) (lf 1597573) (lf 1597573)) (node (lf 11215908654132681342992) (lf 8264961099116549947444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401685) (lf 107761267179588) (lf 5973401685) (lf 5973401685)) (lf 3211535)) (node (node (lf 9961448981879765196810) (lf 963865983540641808) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 35737953558581) (lf 85221681725454) (lf 35737953558581) (lf 35737953558581)) (node (lf 2089183) (lf 738671708118220820) (lf 2089183) (lf 2089183)) (lf 3178821)) (node (node (lf 10478164998020038606868) (lf 1135002771930857500) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 972862741596012564) (lf 12953575607) (lf 12953575607)) (node (lf 68726792233005) (lf 8707755005684329529380) (lf 68726792233005) (lf 68726792233005)) (lf 3441021)) (node (node (lf 15772000427) (lf 7527055302971760164908) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 107762542248004) (lf 59928820162573) (lf 59928820162573)) (lf 9298262528114529304756) (lf 1008893184392585246))) (node (node (node (lf 9463472261) (lf 1144030862041055299) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864371) (lf 9298122882434240004148) (lf 64325255864371) (lf 64325255864371)) (node (lf 778315) (lf 6125057699778824273932) (lf 778315) (lf 778315)) (lf 3440925)) (node (node (lf 10134659219) (lf 1135007169977434128) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 108862054137926) (lf 516139) (lf 516139)) (node (lf 843843) (lf 6125057705276382412822) (lf 843843) (lf 843843)) (lf 3211601)) (node (node (lf 15033958558) (lf 1144019866924613660) (lf 15033958558) (lf 15033958558)) (node (lf 869299194305118384) (lf 1130504672546062372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9298226494919463764140) (lf 9076870031144286797860) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 98966985670672)) (node (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 130855441318030) (lf 138005219033168) (lf 130855441318030) (lf 130855441318030)) (lf 140204310192311) (lf 1008913530458210348))) (node (node (node (lf 9597689991) (lf 94560953008144) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 9298167919530025418806) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956932425629850) (lf 7969876222341210996748) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457321)) (node (node (lf 5838725143) (lf 1008923970718318608) (lf 5838725143) (lf 5838725143)) (node (lf 2056371) (lf 738675560435449868) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 747687703466000420) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 125905692565637) (lf 6420241643651337650206) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295801989) (lf 137999850012710) (lf 14295801989) (lf 14295801989)) (node (lf 16040960177) (lf 972885277557784644) (lf 16040960177) (lf 16040960177)) (lf 107213926793244)) (node (node (lf 8707709976289488437388) (lf 9371954890327439704108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 792711608869978126) (lf 48933972254741) (lf 48933972254741)) (lf 2056435) (lf 819754099167117364))) (node (node (node (lf 1155085) (lf 963857187447488528) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 9371900864724097204300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353237) (lf 8707601871202370748430) (lf 16980353237) (lf 16980353237)) (lf 3359031)) (node (node (lf 3825393685) (lf 810742494416699420) (lf 3825393685) (lf 3825393685)) (node (lf 12953559213) (lf 882790748645785614) (lf 12953559213) (lf 12953559213)) (node (lf 7986798663) (lf 828752496758816804) (lf 7986798663) (lf 7986798663)) (lf 3162479)) (node (node (lf 7046750245) (lf 9371756724247253647390) (lf 7046750245) (lf 7046750245)) (node (lf 14497136836) (lf 1130534360165761072) (lf 14497136836) (lf 14497136836)) (lf 68727329300533) (lf 138549404860444)) (node (node (lf 8781505959783715651750) (lf 9371810776238875213870) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 1107967980832997398) (lf 65426915254343) (lf 65426915254343)) (lf 1148555359906676926) (lf 954863187500105782)))) (node (node (node (node (lf 1597575) (lf 1144019866924638272) (lf 1597575) (lf 1597575)) (node (lf 12953460909) (lf 9298023803242437673012) (lf 12953460909) (lf 12953460909)) (node (lf 123709622509781) (lf 6051171644292049518604) (lf 123709622509781) (lf 123709622509781)) (lf 3408145)) (node (node (lf 11745353871) (lf 819754091852234768) (lf 11745353871) (lf 11745353871)) (node (lf 466999) (lf 137999716253732) (lf 466999) (lf 466999)) (node (lf 6510338137) (lf 9076536755975767752724) (lf 6510338137) (lf 6510338137)) (lf 3293509)) (node (node (lf 10551816850382935736334) (lf 963869282075574300) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 738675561106538518) (lf 12819292319) (lf 12819292319)) (node (lf 15906726093) (lf 90166933454884) (lf 15906726093) (lf 15906726093)) (lf 3359103)) (node (node (lf 1417261) (lf 9297942734051098345516) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1071964473856475204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 1144001175226966046))) (node (node (node (lf 10000375941) (lf 1135024764781297750) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 9372080995515052818484) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 7305649320498383061004) (lf 1810635) (lf 1810635)) (lf 3359007)) (node (node (lf 5704687637) (lf 963875879145439248) (lf 5704687637) (lf 5704687637)) (node (lf 417819) (lf 118756383326235) (lf 417819) (lf 417819)) (node (lf 1990885) (lf 738672807629848598) (lf 1990885) (lf 1990885)) (lf 3424597)) (node (node (lf 417827) (lf 1135019264605519900) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1130512369127571492) (lf 680003) (lf 680003)) (node (lf 17114718443) (lf 792724800862027814) (lf 17114718443) (lf 17114718443)) (lf 112163272884240)) (node (node (lf 103915728511141) (lf 9371810775139363586092) (lf 103915728511141) (lf 103915728511141)) (node (lf 184724396580940) (lf 138004682096744) (lf 184724396580940) (lf 184724396580940)) (lf 16577667257) (lf 1144008871808360492))) (node (node (node (lf 10134610055) (lf 105557411463184) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 9298077853035035983936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 6493920524759159963662) (lf 8389402717) (lf 8389402717)) (lf 3457325)) (node (node (lf 84023517546408279781031942) (lf 1144037459110920208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224227824150015983770) (lf 882790748511567884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 9002758795676143108132) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 1026919682161262724) (lf 8264916051025648255006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1468229559387742274) (lf 1130533259983028262) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15973843120) (lf 1062968266563715152) (lf 15973843120) (lf 15973843120)) (lf 100060054863900)) (node (node (lf 61026184060943) (lf 7822230230848925761582) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632852) (lf 1062927586512699406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 114852565098911132447113276) (lf 954862087988478004))) (node (node (node (lf 42334217805837) (lf 783720896249823248) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 9298167931624653324364) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 6789149494732342476814) (lf 8523620447) (lf 8523620447)) (lf 3506487)) (node (node (lf 153935386165268) (lf 954857684640038940) (lf 153935386165268) (lf 153935386165268)) (node (lf 16980091053) (lf 1062934733740933134) (lf 16980091053) (lf 16980091053)) (node (lf 16040911015) (lf 8781478931584518651940) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 3825606693) (lf 7896125284738862252062) (lf 3825606693) (lf 3825606693)) (node (lf 12175328511995280900106) (lf 138001057972280) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16980549875) (lf 774708756708950046)) (node (node (lf 8781505959233624260750) (lf 9298077843139431333934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 90169080938532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389402689) (lf 1008906383028650038)))) (node (node (node (node (lf 1335443) (lf 1135019267223158860) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 8265060178308352278580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272279) (lf 6051198665889813790732) (lf 15101272279) (lf 15101272279)) (lf 3277079)) (node (node (lf 44533509398543) (lf 1008905279020367888) (lf 44533509398543) (lf 44533509398543)) (node (lf 532537) (lf 96767426232368) (lf 532537) (lf 532537)) (node (lf 123709958095064) (lf 9076545763175022510100) (lf 123709958095064) (lf 123709958095064)) (lf 3260743)) (node (node (lf 14966579351) (lf 918834384642424860) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 972862741730230294) (lf 17114325151) (lf 17114325151)) (node (lf 15906676941) (lf 972867686445547556) (lf 15906676941) (lf 15906676941)) (lf 3473791)) (node (node (lf 59926672416781) (lf 7822230229749414133804) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 972886377069330459) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577880279) (lf 864785697394393132))) (node (node (node (lf 13221666949) (lf 1144031961552699459) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 7822338321638029361206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 8781388846397831544844) (lf 1827019) (lf 1827019)) (lf 3490079)) (node (node (lf 116560313360530) (lf 963882476215304208) (lf 116560313360530) (lf 116560313360530)) (node (lf 1548459) (lf 138004548092012) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 8781388851895389683734) (lf 1990887) (lf 1990887)) (lf 3424599)) (node (node (lf 1466531) (lf 1135023662652096540) (lf 1466531) (lf 1466531)) (node (lf 11953940565911115702338) (lf 1062939682415673380) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1958119) (lf 1098969576328986662) (lf 1958119) (lf 1958119)) (lf 123151745310736)) (node (node (lf 130304007577741) (lf 9298077842039919706156) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791060496) (lf 738667313829806092) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 135256306548920) (lf 918829992434565166))) (node (node (node (lf 13356032135) (lf 123151744991248) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 9371900858127027437632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820701) (lf 6125057700878335901710) (lf 6241820701) (lf 6241820701)) (lf 3440943)) (node (node (lf 118208171532423) (lf 810734797835190300) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 972854491231772684) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 792723699739787300) (lf 16443547813) (lf 16443547813)) (lf 3162467)) (node (node (lf 88859811120685952352403462) (lf 7895990176750040891422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761479) (lf 1130511270421233712) (lf 1761479) (lf 1761479)) (lf 7852679219) (lf 112163272884252)) (node (node (lf 91277957943850287122137102) (lf 7896026214343152943150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510599237781) (lf 747678911131074580) (lf 121510599237781) (lf 121510599237781)) (lf 1139548160517701820) (lf 1008905279020490804))) (node (node (node (lf 112161729912970) (lf 918828887084204048) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968320663) (lf 9298167936022699835476) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 6493929535256949604372) (lf 8523603999) (lf 8523603999)) (lf 3440955)) (node (node (lf 153937533927444) (lf 1144008871808172060) (lf 153937533927444) (lf 153937533927444)) (node (lf 4362592287) (lf 1130493676355878932) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720617126) (lf 7969876235535350530084) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 1333096279248781348) (lf 8265096195010743402526) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1925323) (lf 1098979474550980664) (lf 1925323) (lf 1925323)) (lf 16980549861) (lf 819744752982736926)) (node (node (lf 26941189365777) (lf 9371900848231422787630) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038389123694614) (lf 91268592762918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195139) (lf 1144014369366499382))))))
set_option maxRecDepth 524288 in
private def p21601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda467e836b1a2a18cc6478d17099e13ac6eec6971a3535fe08a8090996f04ec5fb804900a2345c0be8dea8c672fdc3198048839f01446bf41c983920afc0e743ef886e0ec2024cbf7009234541f78bf70092345465b804b06d63422024cbf70092014c6ee8cb6809332dc6678de31a2a03c4647804907c62fdc0188de780aa01826f1cbf700920fba6eec0f11c1134762a385589a3700ac6ee4d198176006403c43ef86d60f8e5fb83ef07c632dc0288cdf80c200d41b7463380621c021f1cd171a120fbc68a84e906662fdc1f880f101e60d746478cef0d4200c436980610dd20dbc0098501099a346c1f18de687df2fdc319836d19fa0fbc6478d091a2e16e468c8d1a87df2fdc01883ef196e1c06028806087df18cc6848de307dd18ce68b83ef02ea33ba2ccc63305721b6c34143ef999e0fbc2cc416780a604ec6d884f703ce07a40b3459997ee323c01884a580a601821f7cbf7199e014c09d8d171a1213a466f86491a3a37f435086d30dd21c046fd8d1507de16642524dfb9a2e37ec2804dfd97ee192468e80531a2e3424274833306ba0a241f68cb704ee37f26fdcbf71a2e133c1b68cfc99bf33bc07a8d1501de32dc6848bf71c1e337c1b68dfb19f9383e677817d1a2d1926029870684e31a14324416782ce09c416b4df786f20e8a6f1cd1709d20ccc2db85b91a3a346c2ae83f51bee0a2268cc4cd09d20d16199802b07a20d1434bcde30d2d166613b8e0e894b059c27b8d190bc6140425285989bfb2fdc6bfc0e90016018213fc13b04fe35fa6fdcbf700a2345c26784e91bca04ec6fe8dfb02ca13dc68c4e2d827609e427d81629c5703240454e298922389e1bc83aa818b091c062470782761c1a35ac70d0d69377619884cf1bb9389608a812c9c4718b41914e2186620d126fec1e31bf9387e274835a9be704ec6f94e1d88ce127a6b9c13b04fe35ca6f9c2771ae537be6f786b48e0f13ec6f943dd87ba113a375c46d07d114d62f1853487671c1c37543af875e10fc1d9457589a60f442ba4e1b822a039270cc08d0c1b1c1430646f18dfe1bc233dc7190cf60ae26fbc2651bed385e179825c9c2b120c24f4e13817a0d2403d4e1189420d6a707c0f1196d383609d8d729c1716b41434e09991e381e01880609beb0d6c04686110d391a463488707009a37d2702c02f00c137de3508df70b35380e1bc83b09c03140c2884d5f8a06357a6ffc4ed0a6537f668c8dfb89da0d6a6fcc59d099137de36987008c07180c34b46fd8e0a1bf26fac69b1b6d37ce13c81669be3186c31c4def8e1a1b5424e4ded8276059a6f5ccdf03c605926f0cde10a0137a6003801307c2379e12680c09bcb378c35046998d321a3a6f1c6d30dd2140203ec1bf073601f26f0c35b1b5e1b8a1acc33306b1377e1e284069bbb0f3c1a24ddb865a049a144c4ef07ea0d7208fc11f1b910a1e14382c50511184637f86109bb3002c00380e28c3f001c072425f8de6187a12dc25f057a096a6ebc48906be100a6b9c05f1ae5375624785430bd1153618e854c9ba710e421983190bd903ae0178061002201f2073c0eb0026039a2f5c5a70bd5374609c803902a1373e1bc83ac9b9b02bc05d47118e22195e37b865680d70ecc1d5806b0131372e03380789b9302bc07246998e0a1a641ad4dc780ce02626e2c06700f9370e19c846708d20d4a6e0c26b0e3a19ce38186729b7f042403d4dbd878e15a237cc7070df136ee09e818d004536e600a84c89b6f13c41adc33306b536d601f80bc9b6704ec27b84c89b6313dc02981648cc71bfc3314b819b5e1ab258acb81046a2c52387c70f0d6f1c0c35b45658992173c2b2844e86870cc41a1435786660d5a6d7c7050d3136b619884cf068536ae2c685dc8bdf02bc05e408389260c7c2f7407f80fe00240414da988da0d241cf4da78b9a122c2d785ec9b4b040c18280cd0231177e2e68315090a17b427982f108d6177c2838d989b4712146d0c5cd062a17ba1fdc3fb1b3f181c31d4d9d88e2177a6cdc37f0ba2123c2a485ef058e142a6ccc5cb0bba177c2b084d70991365e10a8552817f02fc00580c48c0304e401984df0496055a2ffc0050c0217fa6cac6d70c4b1c0c3124d93827609dc0b345eb863217aa6c8c5890b81363e11082829b1b0ce409c804100451bee236844e8ddf1c1437746038c061bea6c5c6d30d2d362608e80e300320262036c10900d91b1e37986c69b0f11a46c2c379073d360e2328459139936062e685ee9aff13ec0b34d7d812e07ca6bdc46d07cd15362e6848f0a9a17ba0b4c13b09fa05a2376c6ff0dd935e62918527139919b6234839e8c17182c3364d778b96177a6bac7070d2135ce27e81669ae31bb437f86928d771c6435d46c18c361b5232ac70d0ca91afe36d86c08c0f181c35f46778d821b6c33b4d6785de359a362c6910e0e1b126b7c66b0e0618ba6afc4b31abe1a3a2f5c5cd0bd535b634887070dc935ae33587030e1d1c4e6ae87129ad304f409f82d69acf062c0e5462d8d12186e386862c8c13182430d46698e1a19a26b2c3c307f5358e0c582f305ad1b7e0808465021d191638286448bfb17f436f84b28cc31bdc330465b8e32196a6b0c3c507d11c2e386870a8c6f1c6431b463f8db618fa38bc7190e2d357e38286de9abb18243194d5b8c5a1c3430b437b86f60e726acc37f0755) (ReplayFast.packedGroup 6 0x1b8c06483b31aea19140af81d10432065c0df8512800333346868cfb02ea33b41968d21196a31bc00045139a1e0e2c2898dad0baa00ac6888de91919032613285b71a250006267804509d6032461b85010dca1b8c6ba860d0122022c0e88001043236b40df838b1a1d31be08a812f092a033c66740c9808a31bc0648cd49a4333ec6668045026a34340288cfd1bd630da03ec03506da334468f8d0b1b6e0114026869d1b5e018430886e300223674690807d18720274031808d03b2153c6914d159a06153c68240899aea011409a811501ca039c6e480a904c2057c04485ff004e30d40158c1e804f1c140138c8a99ab0cc402281351a29333e21488ce98df018c6678704877b0014205836f006a0ef462f8c6d18ce36dc08f870118b20fc41ae8daf0dc636747098c6e877b00141de8cd3199a011c66684e906b636bc3718d9d19aa384e2a783ae877b0014205836f006a01246db83bd1a1a0184008801300a232ec1f88e35013a30ec0788e13192538d6205868d093638544674cbd80a2381461d8063011604540728dc90152324c0138604877b00d40308011002601441de4c9588d617621dec049077a027471a8cbd01e238dc02683f10d3e36bc36386e3082a0f2c6ce80bd192938de61b8e13191932f665a8cbd009a132c6f24e358936012264acc9500fa307a1dec049077a0134717c69d0d62191a65ecc2b00fa32f21dec40b009232d424d80f1191a0ef47098c36877b012403183bd1c56233a1dec045019e022c30686ad077938ae3468e149bbb0f2c1a94d9d89961402323c49b07790016024836b00aa0da40028c5f19a633447028c2f013a126c6658c2f0e323672002c36900aa01240028c6d18ca13ac2678e05182e1a5c3824005826a0da402a836b009201143238d1f19fe0cc47028c39013a018c38280291bd61a3c65c860d1c560012323c0550092191c6ee8e0700aa381402281351c6a32ec6498e2f187538d62758e0f1c43133c34b4e0f9a36383a6eec0551c0e377270dc24d07c9377602a8e05008a04d470d84eb099e388404e8ddc9c43133c7028deb1bbb377460f4e1b9c4230ea6f5c33100c61c140148e1b0d1d191e1b4805506d601246808deb00aa381461a809d00aa381461a806309d60114030800b01ca03a408a82610116183430886e30c8e057c0ec8d050a9e14042658d029c4300a471083cb079e324c01885ee9c430cc404e8063071a386c7104e338dca1402717c02b00c60e347174e318d0618aa717c33101560f3c0028e218d1e0d026f5ce07196737ac6594e1b8c1a001404580a91c3538460798cba9c1f1c1460f4e0981ea31526fec36d19f537ee234839c9a2b018c0148d149bd7322c0788cfe8d33338c66d869918611c1601487049bc7134c7104dd589360ee26e7c491062e048a6dec547075d36de27584f11a1932be6578cbb02e632c2368c6d119e633240b98cd89a2b34543824db1888a0e7a34cc0290e0a13a434c4dab80a6078a6d3cc2b197632d465984e9008e00a434c87049b3b00a438283b91b271ac43494d898c8210c259bc6e30a012cd6242849e889f2cd459b844e9a3338441a14d17813e02746184d15800a1a3a369c6d319d9333e667808a9a13011c026869d0c22022c048806303a630c2391cd0d199a05cc66e4719985e0e34665470d99d60e346194705871a36b2381c5c50ac2170a37fc0270bfd1bde2d885610b891bce07a8c928dc303d464346db887a11141d646d399ba05f468646d18da2338c0b88cd28da305d40be8cc683c7078c367c4f702c91a36219868c8d9b120c6e746cb84c2039a346c437075900de01b8d1880af015c6c44685809e0182144c3330511177e2e58daa8baf177c6d1410f8202043a08bc103022d046e081811a8293171c2eb413382660522088c1010221044e080811282170404085410d8202043219fc331067d0d061988340868f0cc41a34119820604620afc13502bd0d76199835c8bcf17242f346798d1a19e2320c68d0c8118d634686348c531a34314461d8d1a1872340c6db0d01181634286048d431b4c35046138da6184a355c6f70d55193e37b864e8c331bdc30c466b8e0619aa33fc70d0cfd17ee38685fa8d531c3435446838e321a0a337c7190cdd087e379821e8d931bcc39146b18dfe1ac2002c705000912ce37084b288631b4421846a58d9a10c2341c6c908611a0636784308cff1b2c21843778d4a0dda15cc683057119f633f82b88ccb1a0415c45fb8cfa0ae210fc665043d00162fd80048c0b18140024cfd80a23812677c13b1b6132de2e78dbc991f17346ea404d809a36da634c5cb1b392fde02e8d928ad3173c2b44195827a06522f4c5cd0bd117b62e685ec82cb04ec0b241638276058a0acc13902b1055e09c815682a704e40a94155827205520b0c13b02c10d4e19c83528a17174428545dd8b9617722edc5cb0bb517662e585d8845704fc115415182720542091c105024517862e585e084ff017413f43e38632369a041c5cd010505a602f8168823f011c0268c5e80930f8c08f8bf700920144030803508420dba1f1c11f1a120f8c0238c6917ee0124319c051023a018400580e484a309446e6411f97ee0124028833b0c6637cc677836b1a2a03d464780af027600c401184fd06be0e046e4811f023a32dc1d84ccf8c1a1a3a319cccf17ee)) (q (ReplayFast.packedGroup 6 0xc1aa8047011e192470280271a5a30ec277809d00c60d6c34e8611011a074467783ae804f00040298e050006011c02484e906b636bc3718027013a018401a8c6e804f0124001804709d20d6c6d786e30d3a1bc4308869b011e00040298e0506aa1bfc048836d1b4e022c34c850109d2014c70284a30952133426781d71a0e2ccc59880271a0a059c01883e101890246029835519bd01a60da850900d1023e024808b0002014c001808f06da0244671809f1a02011c0558e0518750326187832e815700a41c683bb0d5e1ab46ba8daf1a31024602384e906b636bc37180910a02133c0be8cea8123381434c408f80060d541b78001006a1292045c00306aa000402981e3075d01361108254808713ec0b240038002014c024800308160dac0df80c91c0a30dc04e80448007012402680010006014c7028d171c0e0184012803506de13f46f9816503a2022c0df80c9187232e4031870500863864347408b83a2345c659808b0a8e024461d838d011d02462678e0f1ada074a045cd170116338a001c04d0da6013400180c919e205f4670408f9a520eec35786ad1aea1bbc1a184a3094214ca045ccdb18621c141c686930d623752001c00100a613f41b4804d1c0e1bcc000805302ca00040298e0703a201247028d170116151c02980610016023c001811501ca024467b870d023e0eea048c0f301ea31ea047c60d0c261b8c37a815e81171b8466c40038122000c047404d8002014c026832d00c200d41b78df31c1a09cc0ca8126809b00040298049009a02740458e051871022e024804d013a022c0008049013a014c7028c2b01e630ca045c00100a6381c0fc8cfd0c8e30dc61d8c1f09ca144c7108d1a809b00041cd808b008602ac0268d0a8157022c02180030736000402981e30092183c6608cbb197e13ec138816481170004024808b037e03240558d0a81171c8c617800100a6078c1d7800100a6078c0fc804909fa144c0b28e05094a00c4707868f0d261834358808b04e230fa1cdc00100a6078c0fc80490a6a0e6c00180430c1e0ebc65d8cbf09fa144c0b281d1023e0eec1c68e051855183e0008053009233f4380800b006a00c4072836f022a13f40b281d1011e183c6ba87188a6b07e402981bf0192342c35184cf09ce13f40b2850103a21b8c377853487371c8c000805303c60ebc1cd8c2f9c2233ca1cdc001094a00c40298e0509fa05941b481f90092139c2898e2107351c8e000805300921c0401a836f09fa059439181bf01560322391c0530e02002c072811503a202443078d75006200d467e871987361bce3798cf28737383c1cd46ff84ee058407381d11afd1b2e221844d0759075e0eb85328d4733840f18d228c8f014c0f18e05187d144e000805309fa0da40248cdb02ca0e6c04e8e0518690e6e02981e31a0a09c60e8811f0c8d06562488122823f139435686b10dde1b9c08f406980d206520afc15f099e074e280817d09ca139c67b86491a5d057e68284e5023f14cc2518500819334341b58d1e8157014c1b58e05008a30e2026cd251ae632e2022c705071a0cfa000c04518be0004630817318d901160228047009a02ac668836d0a2502ae0228049009a00046638cd3013e011c2748e2f06b501360228049009a1a8c138869d0c2213c402380010192027c0e9809102be02ac0668cae81930114024804d1b5e1b8c278800119c6047c68b802f1c0a00440648ce306aa102c1b78d9d19ca0e6c03d411f800201140268ce31b5e1b8c278811f019333841b680c919b5047e00080450092338c1aa86cb195e102c1b7803507e201346d786e30d3e1b1c2788d9d19ca136424d811f082a0e0c6ee46cb809a1a6c09a80470666014467e8d171a1230c408a80631b92039464380a90dfd02ae0558090808b00040248045198e333404f805506d2334c7028ccb0e3230bc2ffc3bb1b261c12022c04900021c8c02a83691c0a345c2ff817303a601146808c3b00c60e34046860d0d5a0eea2ffcce319b630c42758ce3077b388438243b3892a04aa055c1150d96057a013cd75008e0ccc6458c350156018c01385fe867f364c1dd41bf837e0dac6fe41bf9a160da467f411f809a2e041dc408b813a022a044c32d186501f6243849e800b0de41ce4001809200141de800118be31b46358c671b6e0db408f8c65099e1a443828c1719fa140462c86e31b5e05d41448c630b6e31ca000c3bd000a012403e836f0002011c289804d01121a6c04e8d750766340461d802f1c0a0044009833f1a4e06fc03c433f8716134419f8343079600ac05e8c928767011c289804d1b5e1b8c34e86f11b6e3674646817507660cb40648d03037e08642a781d10a0234142518dfe991b011c289804d1b5e1b8c04e8db718df032461a451399a6332c27484cf1bc1022600080471b6e013434e86a30c221ac413880890a26340465d8c6f012203340af4c6f83b234a42a78d2707160eea045c063071a022c1dc8c3d822a191624a81288a2700040268daf0dc61a743088db7008e36740ba83b3065a144c04881d901923452289c115024d0ece67580c9899e1402044c04d1b5e1b8c35182710d3a184434d8db7026a011c199805119fa32f40448d9d0116024403181d9187a153c61f40019a1a333467d84eb008a05d42678ced065a000404e8c3719fa38142808cb50dca) (q (ReplayFast.packedGroup 6 0x4240128033067d009613b82470e9e0094226843b02762ca41cf82d10582071439b887f089f2e3c0bc8b30867f008c19d83aa804b065c5848b4b02762ca456b810702122c0c227833b0046009439b80a103360e3459d833f1b592d2e56d819b00912b5e5a58ad695b302dc61b444f889a110c21d844915b2066c2274b29820e042419c803500451d3e13b8b290e9d2d762a381ee9697066c5984b29818a091a58cc1390066008a584c03318dd2c0e1aa83f495df2e5c577808f1695091e1238ab8955315dc2b447a3820a04aa031c0631be91d7e05989d48d1f01dc43b435d898614ba123c27706ba2aa4545824715650fd6226844307550d7613b8107021236341a3c179152909de13b82c105920414197812684ef0d745b48107020a0fd407280e304ee09ec5a183470892102c22184030676041c084802302721d7a1fac35d020e042458c868f07ea0ce43d1802302762d0a1fac40b07ea041c21d8449017a386c05d47a396d2041c0848d8d0ebf05bc594468f8d1e0d721a3c16f068d1a3e58c8a9f00620fd60788b0286bb2da456981050f462c245b084e9153e00d40198b5d165205ec0b78b5b16862d8c32487050ebe2dc43478b191b5e012c1fa835c96132a7c1b58b668f472da408381090f46008c09c813b165205bc5a147a386720cec395c06106e1190e2c085dc897b0a9409343a5897a14ba099c72b0f4604cc5ae8035153d04ce3d18ad316da1cac09981a1068f0d1c59441338f461cac099834780662a7a099c43b089a0cf41d287a315a62db41c884d10e560b0416881cb153e2ca447a802500622c0c05981330c86362c584834690ff02841c6887e8f471e8c3958abd00662cfc0bc8bb2937326e4584c0b511e91e8e16082d103961cac638819f089a10ec3d183a315660e3c63947a398e22c243d1803518d92c2621d844d006a0e94018819f07220b345848c73814221fa166c035006600c416688f5016602d44ce858913710b3647a82c108760b34224825d07d6267405c89b898e32a2c019873698db05e45c747a581422aca3d1c7a3008200d454a47a3955200cc598475f84ee376239bcc6d159d1cae16082d10396113421d872b16da2b4c39b83a3165206843d1838f16c51cde5698b6d05820b440e5844d020e10ec08481391b1a008c1d28b5d07221e943af80710e6d1cae16082d103961cac3a78c6f820e04240aa81390972008a3d1c10702121e8c3d2802297132a540b58a9a8e9f1d3c0bc817316491d3e59d816b16a11cae22681070876042409d8023067212e41d2874f15ca1cac0aa8b3e8e57066c395474f8876113419c83a50e9e06743d28b8918db05e45704b8986720e441c78b888e9f12e4636819f0e571e943a780730e5531b60aa8ace8bbf11bc17a85de98d701dc0884c678a2e147c2644c65891a16b4070840698c70d7c04b8dbc98bf19cc34540df88b2183206dc0db01be008a62cc4770b92040422c867e8b17147428a84c88afb15f42c584c898ab11d423b8a64987f116461d461d8c3a1b72155c209014d06b61b2836e834f06b415581a698770b9c0388110986f11742b881490e1e30d61e1840f07ad305e16d81fd182d0b1e261858e83eb169424585ec83e307d416381f0985f16946474c2b83f6305e0c281a89667151418e8d8095d711ac6bb416389f6058a574c57104811c8e1788d768e3301640b0470d9c1a0eba37fc4db02a91bd617384ef0ae218d438a86ee82a7136c0a946f38b4e17b2378c15d03b51bbe2878461029108fe15a8199047d1b8615682408da7160c2ee46cf8a42146426446a385ee1a8a35fc5ad080d1abe11082588d5b19cc31d46a388d6184234ec4f702c51a6e31a86b88d330f14202467582ba09a2323c0b104b1184e33086748c2314946bb460f8cc20772306c0b3021d14d66b582408a67034c1354513846619ea284c21d0cf506ae11981aa89df0b8422d80770172044a26ac4a101ed12a635f87208947137c0a944a18c36188a1fbc03d02a10f860a98151096a001c0b243df8c3218f21eec03302a90e9e1e88de2811f01640474253807a137c129815687431af41fb439b89c201041a9435b863217b213fc24b02ad09f6124815684e713541a1427184420a1212fc4fd02c9094624a8130848f028402241eb8d6e1a920f4c4df02ad079e25a815483af11b46fb41d387e20d720dfc4e102ad06d6270815482cf06e40aa415f8066054208fc04f0189035e0178684818b00cc03040a98ce209aa048c3a1086e0e9a047c1eb0d9d022e18b828480070f7c1ee40018002000c0458c6700a6023c62c836b18d6018401880f118a9023e1b58df318c6014c0488c6a8117022c001800100a601240308035005e319460b80a118c2078c6388c6d09da0ef2046c5770991022e0018001011e319c0468c590096022c63583f1023e192463982890d3e097c36383af15d62ba402984f702ce37b413080f118aa00c41238329018a0f2c05d84150152125471280d6823f000c0468c59011631ac0798c628117000c1b68c6518da012404580008123381c704408d800600040478049011a014c1b78035075e31ac13f8aeb15d213dc0b28ded03d2079c13e827705ae318c07a85c104a23152046c36d0119023e001800100920da4046cc6d18ca022e0298e05008a305a013c0f5183d000e00080530092) (ReplayFast.packedGroup 6 0x2e1c0d1814104aa096c10d85890cf629fc3158a9a970f040432986590cf6357410d8a9b04b2162453f4b7b89e616c25bcc5910a62179a0e4c527039109be041853704dd2dd62a2812c96e3148c6344b6d8a4e071a5b4c2dd08912d9e1af83ae96c312442a38b6096c7050412d4b61812e380a5adc5d1031e0b5a0a6c2f3029a161c12b4b0388fe2c0a5aac6090cb12d464ca8ad912192d2e184811a9687305c59fc6570c612cee29385508a67280429989e09673157413b4b3186322ca624785431b012c866b885109633031c1364aed88da2bb2588c2250ad109de13b802a8a17095c12c803d02a90dfe1bf850a9613089416b4b03810e046a57ec93d089229aa57bc2d71ad2063c2644af3810a031c0ca405380a60582577c269056a0772576c34907392b4e2878ad295d7186c2244575810e15d2572c31705ad2b8614f832282cf00e40b34adb81aa11f408c45c182fe050412d82570162086c07f8269081616442e04ad988ca30ea271c34b09c52b5e2d085ab09912b4e03a81a8959f02c410d82588a7314e429f84c881170884045454180ea0aaa29dc53b0a82132243fc48310fd08fe170823e8e9f11d43a7460d89ca367210fc2e515b1074e171860c8097012c0e94137826e087a1bbc33506ed2b1e1738ab88dff120c545460385ea1bfa2d7c2eb0c050e9e24785ae84e711a46fb402d805a09ca015c02b074d1bbe17486ee8513012c1444a9589222a520dac04103692af61788aea9573118c6354ab388c6388c6354aaf88ba02d4175810e954716842d58c6686b712141ad4a9f85b6082c1914a9b88be30ea224c46308912a5618d8097024515162a28082951f03846e74a8b88d2127a1fdc3fb023121fe1d88437093d1e9623e80cf02311d3e2068d648e6f124c18f85ec8dff160c2ed46cb8a86020a301c465022116be2a585a30bd115d6066811680b7016c1d8452d8a5a31a2226c54909911126039811080b7371c02d83aa8887168c6fc426f863e124c04185ed0a7a37e2136c26f055a09b21a3c04f07590786293807a8267005c6dc4107816e02d44294063826607840838063153e2ae41a381c38072070a1facb89153d0fa601e8448848f010422441e18266041c1f483f503c2091a1facab9153605d45514247889a091c224800708860fd2123c3e9020e2a8c1238ab8867f16bc14542778c0615d2123c17b1529070e26d81c302a9041e1238051020e110c21d810501ca04a420e849e848f091c19f803104ed198e0788b78867f091c3318033067e1b2c5bd8b3b02da2d42365c6cb02f605d459246cb965a05bc5a4433f800e00bc0128dab0d961bfc58d8b0501e20cfc5bc46ff800e00bc0128dab006605ec57e833f01ea2ce2365cb21162203bc5bd4663848e09de3658b7b0cc609dc59d816d094a2d42331c24716f6198c5b4817116a11b2e12386cb0cc61bfc5a1817516b51bfe0be81731691198e02986628d97091c13b86cb02f605bc2528b488d972cb40ba84a51649198e702802484ef00cc2244247848e00bc0038277065a00922ffc0bd04b9091e030844d0886013c123444983761bfa099c133174d079601880bc82130b44160810900f601fc01c81c68267113422181e5075a04cc1b48abc826710ec226839d02662b946df802f15790fd60f183b083cb11241fa8b6d0bfe11342218109020a02640f283aa889304cc57283f516da1124084810500b6084c04c43f587ea04cc57282d1058207e40e38449889a10ec084807f00f200ec1ce43f582662b9422681070876042401c83f50892113422183ad0bff013c55e44b9810a0eb2224c05515790fd66c6839d1b7d04ce0998abc87d30cb413b41e183c201640f183f482670fa457b844d00de110c0278449026607940f08b5507560cec25c8b3f02de2eca25cc10702122c621f4c44d157a110c04283ad06d22e4c1c6809d0bfe2eca13fc27f02ae09241f4444f88fe046a224c109020a013c04c43f5889a110c12f83aa867f1134221836b0755097e02f825e859b2a3c545809d156509de0828126848f01541d6420f854e0cba031c02500c62a3c02c8a9b041e2a7a031ca9f004a018c557805f1536083e0b98ab882b30414094406386aa0214365404580c62a2c03187a50089018e0228025009e018c56380a115e5018e04d809f15b501160128ad3008a2bb404e8b62808b013c54f4025808a2e8c123874f008a009427b8277026637b403184db0066055c0be82a316e9018e022833f04ed011622782cd0e9e009427b816503a209dc1fa80a10a62091c09d8b2902b601145c38aef09d2011c03140458212041c3a7813b008a008c25c844f04ee0b3401284f702ca07446f6808f07ea028412382c108860b242248105071a1c1434981790cc61ac41df849502560c84197820f0e0e2fdc150819708120564000404584ee0b343a7824702762ca41fa80a10089113e13b82cd0e9e091c09d8b2907ea028408381090676008c022c0450066113a166c74f089a10ec123813b16520e7c012808f04ee0fd41688107058204245c7838d0d960cec01180330062071459d8b1103360b321facae104ee1d3c012808f048e04ec2268107088604241fa803300460cec1d643f582f22b3a012c2470e9e04ec13b8107021200945d183f50676008c019833f82f20122012c2470e9e04ec22681070886)))) (q (q (ReplayFast.packedGroup 6 0x197414b815d17a2014c63b400382520c4c20082ed1a160084042819503be088406c825704b200f405e876d0626065406c876901ba00f401183810922041419783e906fa171403f800305a601b20efc129080224344a5802112420c4c0428195018e124468588fb03fe0a5c0ae81df0c42192c4fa80f683bf0c2c32d866f03bd100620081308a6706140d1442d88363582200c40105da00840948313065e07e4216822104ae09640a080b10b8a102c29982e700e206146b2810a8a67342c4e682eb0dbe18bc31280f9018e33bc0ca442d85da10040948313065e07e40108d0b0a6627346948a4f05ce061418185c11876042c21680b1170d170614b83030c5618c4317866f0c9e18942e045338202171c175853300e2061456c862b0c62195c0d1814104ae086c33d8b291ad514ce68589a9052e0c0c0ae853304362a0433782690b221cdc32889ce95030bac315864b0dbe27d60bf80b116c51946181865b0cde12440ef453385d6095c12c8141016205fc36f8d5d0ca10df6011837d15d900ee01d8dca8803281c6858b510c5e189431886570c5619bc4ca807105d20bb401089f504360b141128221065e27840fc8129052e32fc0428a810162096c0a081a308020abc0fa87370b2214ca540c0ff08161712200cd230a1a15442e285bd09e616c42008a71891a048a4facd0b05da008412b82590282281c5a886310cae2654174812902b20c4c19781f913ea068c0da83e903060b5c21c844b07390086010813094d7371c0038dca8043160c01049fb96e20cbc4de81f900e632f46814711865e07e4051466588da0e721edc62f0c4a03e2010c12906262ca44fd81291a1600844a488fb1296171c17481ff030a0c2c33283db0cbb0c4c176811d19de248438c815d052e32e40ed8b47009e0184703865d0bf600cc61b43db8ad6342c47d81ff030a0cf449a876d0ed20f6a332c56b03fe061419e89350eda1da404283db8922380c2c3857b0a710cf617486ef0e222b4a010c9fb02520bb4080833d03fe0614173807100420f6c54485c90616028c30c86170c62199432a810b043634540d143db80e207fc65f40218b1200821e0c25f075d05862488e02804327ec0428129067a0c4c2b5802114fe065422f80b51536031c31786250d6e03dc61a829707822a0a010c9fb010a04a42b58021061635ac5478a80804304a44fd833d05ce01c40ff818515b218c432b81a302822b4c31786b70c5611942e3810106260bb433d821b04aa3434042856b0b0e15ec0b08021016212440ca8a8f0bde003429c8e0314e230d45354161810a008424881950bde001c00681610a72380c65c8a4087832a3c527433d86260bb42b58d0b139a360c4e78d11065e07e46b88cbf00e626f4037830b05d62abc05a862b0c5e18d432d866f0d6e1c5461a8149138e14342468091067a0f6c1ec840b078231944d4815d052e077a688cd0b062615ac0428195018e34446b8c5891385344655780b50c5e135435b8297186a26a454789c693f704a418982ed0ad6342c503890d132a2d44038862f0d6e0cbc0fc8cbf010a1624486846513f6344405a848d0246031c07084d5052e27826b6c087014535ae181830b14a12bf61738a9b15f9359659f81a29a6f05ec69b4cdf8c6a337a6b1c315065d33be1108cef199b33341424d2f862a2ca2696c4d70aa134a64e680711291349e5fe8bf102f62ffa692c1010b3127d650389951a46143c4fa43e7888e10e41f34d23940e24344ca8b5100e218c432b81a69a4318c40388d19830a195c0d14d0b9a1604c227dc4fb0b790fee1e1847d07f515f62a4857c8943128407f4c0788be34625fdcbfb180d346e22f82dd1a3302d40874d158282332a4f5c20d040627aa689c311065d2cde3808b3700c12fee5f9816f17f5342e1538d0a9a2327ec4868a011a1f02d461a4021801e008405e4d0d9c0e00c400980bc9a17085c1798d0982520c4c197457d8a9615f2683c01102c1341629285529a0701cc0864d0185d6112267fc2eb0dbd2c461e4859f0af62c421bfc6cf06fe13225f7c59701a62fba67dc3c307f533de04b81f699df08841404ced8c6e1652672c20302ba2fea66fc715029107860f081c499ab2a84552817d157530165e78bc3013a3012669c35f199f12241d54bd58c3616ba5e5cbcb17a205ec5ea46278c32189a65dc2550b1202f2540ca8512962a042328aaf016a32ea666c4fb00b20592660c04f19820182665c0b104a933060048098997f16bc65ecd5b0145113624783a7089a360265dc69b1869135617584d50dbd091612282d697b319bc3154bd797b217545eb4cb982ba0a5c5fe4cb58b22179a659c217065d32be35a862280a30144027812299270c840984c8d8cde1882645c5a70e6d31ee6ec870098e7084c0c58ba298e30c6c6b14ba386362e8a58cc40f1ac9178e32d866f03ba178c13441df83be0ad40ed81dd010a178c58c812283bf099c13480c70bc6048c04281de982f16b40708284966f013c0ca45fd8d3a305a2cac47f1b49164e2c985950bfa2cda637c00702c117060ae85c098db1234210835f06e60dbc01a806100a20254635c6db080930de10d8254982f05a438c83ae9767034c2cb826c971f02c45c74ba792ae2c0c4ca4ba38a8e35f25cbc2f516e12e4e2928602971f01bc0854b899c46042a5c3c0710202) (ReplayFast.packedGroup 6 0x371601c81b91b89392e19d85649c930e441a14e478ba2173c09c833909c213225cdc4cf099a2e6a722c2a7170d36c62368db107d5390e05a865d180d1b4e17a846b0da5390618a85ec8df70de437d4e3f837206d2222c445086e0f9271ec43d093d358617885da882f119c20b8d609be333fc6f881189c77074c6f887a49c73148c28d4b7185e22dc271bc41f02513416171810e9a07085c682457f88c6340a168c2f70afd037e17180de85830b44031850d0582072a559c2e7156534ee0bc816b1a7538d617381109c5f13741a94e2585fe1e926e4c05d1b912d2e0438b4a8137301404d809f178d0ec6220844b076138662448404977b02845de44fd89fa13221bfc4c9031e0dfa34ec69d02ca0c5c06e8194838f04e40e3405980b23862710c44108960eaa200c1050801113e292844e838f04f40e34e1b89b614ba70cc719008609c2709c92f14b201cc45d4e118826104453d4e0f88b2115422989309c130b9c1038ab29bf310cc6fc435d896e0d726ffc51d0a460d4a6fec07311b5366e25d84c50a5d0e9625a83a49a4f115c22c8455126d0026004800701312bde1798af69a470b1415d825c981700c412e4bf980ea01c4471498d931a2fe45fa816f1a4d2fe64c681751a4d26365fc8c0b02da349a445cd9b1a462634104888a9b3708346cd4df9886e0eaa33ac3030ce9366e100820710ed348e10181fb10f9345660b8df115b516162bc85848a3711bc68a408d874e123c046851b1b3502360468d23057617b26fac32d19110a460fd818503b9077e14881de9bd706d40a98dd10121348621d8d2100c5077e05981de826708746d7401d9b1a1324099801d0131328e64c8ca302de32226f4c3a906dd15fe295857f0bb51ab610e83050d5927ee4fd86309bc7135c2c74de18e0232c23d7c3070f5d2c0e1858b029ae302cc6b84af395e6028a6efc4a302a6176a6eece070062004c06041df860e11fc06681df0231376614e8bf49bab16b40724dcb85e2358e1878d6296a308745a84dc785e2190a29ac5351b5936f62cf8dbc8793167c1e484029b8315ac2dd4dbf8b3e16a43674dbd8b52319a2b2c4f90ac936e605b8c349b5f061417085fa9b5b0b940a44da7852609026c9c6550bf608cc0d24b5185c62d4460b4d8d8036005404c4d8b852609aa284c3030a1135be6b781d29aff074c181821d0b312f4617180b317a2074a574c2e3182e35bc57443ef88660fba6bec3070f5e165c0698dc08def1bdc2e140198032002c03d4d7b852608f23d7c47b0f5d35ce286856b029135c605b893c9a531234694452d85ee14b2406c80d1081358e152832e8c8711bc3214b5181722d42017c02f00f534a620d8dde9a2318dc6884d23888614a623885289a4314343914c699ade042a294c5290bb315fc2ec408d88e231a42ee851b0a52023268ac5810bb12ae610e8599157119f6335867c9a2716640854d118d0e2a7a32ec65d0c5d06660cc867a9a17109c2e24cfb83062e8a66fc56b0b7932f615f8ba2996f08a42bc8cb698ef02cc26a4c6b82860a74601815f19b1317e29381d695d302e45744ba7974e3282622c46503a530de62f8322982f0b8c22f80b9021d2f5e01880ba95b70c1456d41bf808206fa5e8c62f0cd608f25d3ce070062004c05d46ad81aa11f413586ad02312e1e10a8d1296c7050c6904b519ade09025a3c00b0026018259fc087197d16162c284c8961311941758cdf0b5d07a60e581c7007207a257ec01b001a01ea001c0030261178612c803d04ad163623f830d0231113e17a858d08de17820c9c30d089d000e001831103260bd410a820e95cb18d43614a818b8200cc12a46478b12191a316c62d153d29c62a38e02832704c40018215032527ee30c82aa8ed30214538455386be122463541f1812e2a020c9c76913f604bc685800316c22e8c04b8a950a8e064c0f88bf70aa612d42974a818a8e07c2386c70d03e127ee153876893eb0d246bd480d901a17cc42241a19a8633640d08c448b8309542e081548ed31da409847af8b2e179a20cc3c5083211b41a483e48edb037406c80228ed3000c1768d128e23173c58441ed83e607b427b8dec8de70bd436946df9c0a00bc00880788007000c15381308cbb189407d4651862e305a325c3190de5170612a84df04b1142e18b828288030884572437d86fa2c0a1f4c25705ae05040c181a487bf11f42078cfa86fb18fc15c433d84ae136c28541df8c76189407b406d830a0cf2010c3df0145000e098800300420bd42ed851d1a1601b42ee876d0ed2077c2a7850b044a162c2de8437086613e41d541df80060bd4684406d8262000c17a80210bbe176c2ee8b710a1a10cc0ef837d00da358c2a78da086fb0b9c03881ff030a2bf40d4cb3f035101b60ef802100060bd42ee8451086e10cc2ed851d0a2a2dc42ef8d0b0f5e1eac4e189cf06160df431c8ba70626142c05a89fb010a01b21becd0b137a1eac3d7861b1a0602c412c8225099214e41b083aa83bf008400182f50bba10dc21985db16e2177c685899500e22bf4318861902520c4c197854f07620214388406d844a14e41d84003826234bc094840112960bb44a48d0b11f60084001806d0442095c12c8313121a0c2c17685c711f60ba40c281ff065e19741f485c517ae109c686406d921a252c18585c705d206140ff8921121a)) (q (ReplayFast.packedGroup 6 0x9e618f81f484ef127436080de84b3034c7214253852e050c10e8bd0849718dc5a5424985ee14942ed421185ee18420f7cc170d360f5a0eac32d17e506fe2b88be4837719f411e41b98286068a0bec31503e9059e1978157858a162412c40c9854203220aac2ed04420a8412c414f84420a8409ac30f0501047e2358b3481d708446b340ab8c361a2457040a18b1e171204fc17902d634f202fc2ed1c8901060588cfe807b18bc35b83d4807316a4201402b805600e41b48e210056138419c85cf027214e201cc02b007a00e42708139157e2ac41238040807b00e4015803d048e2afa01ec3550ba200ac19c85cf09c236cc7268aba807300ac72384e10896110409c803d00722aec5508041075613dc02f404195422aec27e805e807303ac01c403d80560e8c1cd81b5042e00f42118130807b00ac01e804106e61294015850d1c8e027c2798550813f00ac01e8e4709c20ce42e781390a7213fa01ec02b07460e6c0df84e10672174422582d5088210e409c856506ce364401584e1008210e4223827e805702840158ab1007300cc030844b08820d1a015c39d027200ac01e8039157e136c0dd84fd1c99017e0b98a9c8073015404f811f07ce027c055811f1776133c01c87051aea1b9428084eb00be2d5a08fc33b073a17442e7813909b606ec27e84c909ea2dbc0b98b5881570cec2e885cf02722e545cc84db09ea132204fc39d0272027c5ca84db037613f45af81731699027e2728039099e14043728d750e0a01541ce813907ce070c26d81bb09fa2b540b98ad0807b00ac19d8039073a174416985cf059610e42238139176a2e4455d81c309b606ec57184fd09922dac1c68b5309ea2edc0f781d506d60d940b88bb113e62df4207803d07ca27c2015c0eb0055017e2a3825e805702ac19d80390ba2173c09c8abb15822aac27a838b0992137c561811f151a04d46ce86e50dce35d4358802b1526017c54e8173154206e46e8824902ea2a9202fc05f03c6023c5508a91013e0eea09acabb09d6139c54e8ac500be078c3838cd4823f0e2c26587050d2635d437686e50a0212ac2758511153a067c02f81e3154102ae01c80eb15762aac272811f154204d454680ab0e0904d6298839d1b8a0ec208fc5310a1a07e42aa40eb8066379a055cd750dca367201ec5cf0b96137c12980ea8073028409c839d173a2e9401c8ba909b606ec27e8b6502e62d3a01cc03917162e94267803d16ee02ac5d5860d0dca35d471f8add037205f45b240ab807a2ddc0aa8ba4807b02845ce8ba501562eb45c584cf007a2d3c7068df304c209e458e8baf0aba139c28086e30dfa166c1f9811f174100f60508b9d01562eb401c8b8b007a053c6f38ab4807b2e942758135099e0cc419d85d10896173c16a8441087204e42b2803d09922ebc58584f50aba00ac6af8baa815702845ce8ba50b9e172c09c84df04a613f405580eb8b72092a055cb4f02ea2dda01cc0a1173a0e7401c8add01d62ea40558343175902ae5c583910baa02aa0aac17d02ea2d9455a8dab169d02ae055811f86d62ad2075c5d10b96386a055c56b171610e42e5844717420f941e68a6c80732e945c580391ba2055411684df175a03ac12480ab161503ae5d2839d01d502ae267802b04ee35d42568e3281430d541ce86a101422e9427484cf01562eb40ab811f02ce2b746e880eb04920d1458540eb96ee05f455a80eb16c9059e1ce86a101422e941aa80ab175a055c5d484e9099e1a5c71f41578386136c0dd8b6502fa05cc55a8b77169e00cc324803d02ae2ebc5788b0a823f065c35080a1174a133c5d4811f1756140c0b38add07222c8471f416781422e9401c81b916ca05cc55a84a5169d047e05086a1174a133c274811f15ba06e45b2817d02e62ad45bb8b4f0c9213dc5d78bf704fa2c7208fc0a1174a0d54169844b05861104165806f039639245a78175156a2ddc019811f0e02048c6ed40ab899e112c22084df05122d940dd816717522b741c88e3f0d261bb41a181971c022eac7248b4f02ea02aa1a1c4df02aa00cc55a428982fa02ae55a860116ed028635080a107160e340558bb503862b8a055c0ab0d4202841c5838d073a06ec5da8ae702ce371426f8af90512387a055c3ad0dd10286374839d01420d0c0e181bb15c602ac1df8ac8875b0d542258441075a0efe04783bf023e2a721dfc17316710d0e050839d0ab602ac1a18dc5023e2a321a1cac901d62a42055c3550896110425c40a18dd21a841aa844b0882028472480ab176a2d4c26886911c7d02ae5b986a081431a8405580290dd20e7426d81bb16e62dac050834315ea023c5a943438d420e7421c85cb0b9a111c0b88abb16fa180401e84d317720fac589834307a21a4c5378a6d0d6217c41df4b7389d20ef259cc11f154102ae023809d01552bc61168b388dd30d5471046a197220e742748e4f15e2387c35086e916e62d7c0dd8d9d172906ee2e885cb09b606ec2974b7382fa2dcc555860117361402727c11f1555387e0238e1e9c93023c1d64db39b663882269c4cf09a62ee2075c1b901d538fe0148e4887cf3814573424b84960f9c2c74289973613a46f2427d9bca0a2201ec03d04f90e762258439073e070c1ce415785a60b0c0a8815709b6072a1d1c44b0872091c71f83a29c9b2a740b98aa089fb17442e7833b09f9) (q (ReplayFast.packedGroup 6 0xbe43d588450f1a1fdc3e283cd0fb902e62b5800d0036009415d85dd08e20204228801f1b8e030c188830f062a0c4c17c83bf03321f943fe87950f9a20843b9882d05c20874081818509de01dc05c862b159a19ea0ccc01f001a030c0cc877b0f9e1f543a98077067638d20ccc5c905c206643c287890efe1de43a384ef043a0614692419985c2172408181990ec21f043f78819030a2ae20ccc10305c2172409c81990f761fb43aa818509de01dc05c862b0a26307a0ccc10305c2172409c821d079a1d443df8c17017201dc3158c1f0332308a1e6c21d020617246d786390b290efe012830f062a0c4c3da879b0eee1e743d3874b182e0cee676862a804b009409d813906762dac595816f16890cee09d8139079a0efc59e4025867604f400a813f0652009219dc13b02720ce2012c2d7067600921fac0710e810cee006801b00f1098e19d8bfa82e733440b98d1e847334ac0b98cd6833733d46a1819b189508d618982f11ad10786177800d027a04e400d821703c2071a0dfc13b002a007c09f80e50a1603a209ac5a30976003409e801f098e04fc13181250176198c2c781bf065a0cac193823505ae173411c87e50fae1f843a9877b061a11fc2d98df1018e033409a87ce837f198c00f800d04c602ec09d8015027206fc3eb85b307ea01845f08bdd02da2f7a1fac00d002a0c94194806107e906fe331801f001a098c05d85a3002a19f4192832900c206fc05983f5827604f409f813907ea0b5c55083bb15fd06fe006801500c212ec263858f003e02ec3b0876f0b6606fa33ec01f001a02ec00a80610d221d842d9867c8d23003400a8061016619f609d8139053a2fd4650816b193104d609d813f0269198e212864988ce3852132c42508ce0992308c5970ac915f62f9874284c7098c2d18127090e15f430088288c1b049c36585f30ee515f609382630afa201421285d788ce160603e81268afb121c2f986cb0c0220b2131c5a30976003400f84c70796163c06085b3024e16041318c8b0c2215f430685d68afb1f842be876f106e0b8c2c2c40f04f9098e2d185b3024e160425d84c70796163c2c282630fc215f43b787fb106e0b8c30fc40f04b1098e00f801501d200341e580c108ba098c2b88c850c3e1d5406987648c3f346c2a5862f0fe61adc61a42638ea61f3c3ed8263081e034c2a445858b4616cc09385810b0a187c16f85710e5e1d4c3e78d1b04c60bec30d8689064617cc10287e50a8a1ee230fc5a30b66049c2c087e10afa1dbc3a087fb05c6346c17d861b0d120c8c1028c630f9116162c287e10ede152c3fd45858b0a17cc13c87e48b0b16142f982790ff916162a585f30b0916061e587d10eb220442c0845f0ae218bc35b8c35101218443f482630c3b08745744611827604fc18b80e10b5a0a2a306c571001a00540308be48c03119c212849e8baf17cc3f245b3816a02dc3a945a3885213822c2c2790ee514b6006801b00f214b457e45818eb2305c402442d8b0210b2164c46b00f90996240849e84c70a4c14a87d0846b003400a801f020a166c05d82c901c6161411a877b0ea6033458d8afb01ea02d458f84270fad08d600f8015020a0b24071813b027208d45a48b2d16362c14132823b17062dfc2d98662846b04ec09c85a3046a2c5c1318b248b472c041318afa8b0b007c00a81050592038c006859b01761dfc3aa87cf01662c1457d80f3019e2c3c71b87f285930b24082813b002a007c09f85848b37003400f813f027232ec12b458b890a2cca2c2c2811baa0a0a2bec7e1053620422b2c21d1b1515762d1859d07e6146a2aac28f0d59152e1478b508137301404d8bbd17a501ee03a807311fd0046008800700f5152632e8cfe8a77171c22e867e8a7302dc288c57109b50f5e1eb85ec8a07120c2038435093d13fe6c98dac89fb01c40d48c3e89b730d426d87a4873b0ed403a839c89eb0d7c70c44eb891617a2270c46b1c2907be22f80b903dd0f7e06783de89b71adc31d41c18a9615241e841b38366070416b44d3801a005403044d18bba10cc21d85ed1ad2110a1ebc4f31aee141c1eb435b8b4e0d6a265c50709ea0f42088c0a31ab60442167c4290b750b0e16785cb058600ac12a858e801f003c57b437f801e0dfa046c00f0119132600785848973003c3b644ad801e36f2255c00f1b7d1296007857c8943003c29c444d801e1132137c00f04dd110e00784428897003c5514447801e1b3a220c00f0a75100e0078ad681b7003c06d43f3801e162a1f5c00f18cd0f9e0078dba87cb003c2eb43d7801e36621e8c00f0991008e0078022847300ac1e88b2f168208e457f43d1962a08dc11d8b06879b00ac0bc8173164d0efe0bc816b16a50eee0b58a9c821b02d408643b18b96348416b43ad8286069a1d5c00b0c3d0e3e1d5838f18a20e2c627438f871e0e446a743ab9aae314c1c68d5286330c646c04347861e0d1a1d1c2a11b1d0e76155861d09390df603889fa86cb0b9c6034347854209c21a2c30d0f490ce6368833902ee05e40b58d3886730ce40b68d368687040c2e4830d06f90cee0b5817917fd0ce6698816f1a810b56365812685a7085c2ad40c9983a0e34640401785da0322007c0170676003c19c872a8597021c0ff8c5c84ef116413b428985ba390a107c2ed041d09fe63f816b18f909f660380b50941) (ReplayFast.packedGroup 6 0x3400a813900c22fa40b58be6810304f404080b9803a02e411f413d825a04f410682010e5904f63de812d04061cca096c139027600742698bfa81030a1c04040c396520aec321409985ba388c68d407980ee2d0c563401d803a151c04c821500f208fc06180ed885221fa061c01d042a0264061812d102a084c3cf87330a8e03b43c08085032618e430d8ad90eb104b600e8099042a01e4040823e81db04ec09e831b19ed039614f8d10818700742a6801d00f2085440880c3046102662a6801d81ca2cc4072807901320664365801d025a1d0200ec19900f2026407284c5098212ec09d8015003e131c00e8c8f185e164407681d90bee1f243c887fb106e021c0ae80d518b50766001878d0fee20c42aa87dc8333026403c80808133066410b87bd0fd2057439980e50276003400a81d901320c7c3c0808700c22f320eccb2901cb066410b807901ca1d042be873281cb08fc061813b001a00541d8843f0f7a04d41798759024e121c072806103b21fa4545815d10022bf40398bc0887f17cc11843b1847e020440a423f818620320ccc219001a0cb409d8015027201844c6412d8bee1cf203cc287025a04f409f83b1025a172c3d18d6900f204ba096c01b06560bdc3998219050e1cf40968545047d01e618d80790431030e0618199102910b620d864918c604a21f3c5f511b1079e2ac85070ab5064609c802303220f9c0f38164882f10fc21e8da9171e27d21e3c3c70df5101e346805708090b0e2e782c2836700ac0d9410d88be04321fac10518e10dfe047837e87af11bc21643a3861e0e8a1e6c02b152d0e3e18385e286ff13dc34e433f89420dfa166c2e915a508d61148568838f0f5c6d0417785ee071a0b8c171001a0054030823482e304ec0068015027205c40bb806117e108d609d813917ea05ac5fe41cd8ad6152a0e3c525038d006e00d807985ee04f409c85250a5a073200dc00d003601e411a4099802a006c0908098846b172c1c784d3067e0bc411a83271ad208546c682cc87630c9c1d843bf85c611221c7c025067f0a1c098433b841a08243cf42cb81663092143c6d3026908d608285cb046908c60408840841702cc2a441f78ade15b425940e585e60a8c2cd408181ca107c0fb80e509020cec0068139003604d42cd82bb05e6082c11887b11516207c0408d9b00ee0a1c3fd829518962acc0ce8c32850f04ec09f85ad0505082e09a81f70b360bcc15d80e503ea082c2f987b4841704d40fb859b05e60aec07284810676003400d85f303ea2a2c41080811b36143c03b829f189507de09a82a303ee164414680e506760b7410584650be60e3c14387fd0ad6162417d82cb0c3618d43448715064605240fc82af8a1a156a0fbc1f701ca0cec1578135054617cc1c782870b12093419f438f802a007c13c80e30a050cfe09d8139105a02d46568c9f02de325a157c1f7041508c617f830105f61e4442482310ff5082e146833b05ba04d415187fb05f6082c191820d0e81082e09a80e509020cec344868b0c36189410583c50b12105c20380b1018e03da0fbc28d01ca0cec09a82a30b4a16d414387fb05f60394240833b001a007c5458265067e02f40fb4287851a1204006801f0be61ff454582fb04ca208405e8e0903ee1ed2105cd1b105107de09f81391c2d039619080e5024d07662cd800d003e04fc09c84250b7217fa072c6cb01c906fe1e181ee81d3103c1c740e5853e04d419d82dd098204ec00a801f098e04fc07485910b620a8c2cd82bb05e60a040728487037e21243da81d90b5e18c430d87430cae1a241058a9f023a0abc17e8ad30f9a29c441041d980e21d0a0dfc01f002a039409a859b05e617cc41b847b0f620cec09a85f30602166c17982bb0276003409e801b07ea01e43a08c43153e04743438c190e2e179c29881d903ee1f22074c135003e00540df80e90676003414382f3077e1fec41b884900c22fba1dfc1350be620f43fe80d309aa04fc09c80b1016a09742c4882c850f04d400f8015037e03a419d8287001a005403083bf0be62fbc3fd43bf90921ff43da874305f618b456c433f8f62382440f4287906e17cc41e41bf82760a8c0df828686771dbc190860c85f305ac0bc8d3e8597346c416423f8bea1d0a118c317027604fc070833e833317c440840c38bee17d442440c180e2042a05cc31d027604f45ae4025804a02e415d82a70b3502e60618025062602e418887790eee1dec18781990efd02e605c80c0833304ec09c81fb02ba050c66340c1804a0c5418887b5061e1ff41898015003e038c06687cd002a006c04c82cb0e8502e605c802506220664012801506260c4400d8099001a03040308231027604e40fd815d179e331c04381430e5d08c6006801500c204ec672872881830094188801500360c4c04c830f001a007c09c879d0ff61f3c398818503fe371c170808706863184060823118ad06663cc830f06221eec3dc85c902060c4c00a801f01c603340cc86390b19066618783110f760a4c10e82e105f219a42fd823f064a331205cc02506220c3c18a831305f202e406187b110921f843c887fb079a1f22061c0c3004a0c44187831505f2171c0cc810308f20cec3f287b50ffa1f341728185043a17ec31c8da4867717c406141998186009418a83130be21e52061c135004a0c4418783150626))))) (q (q (q (ReplayFast.packedGroup 6 0xd2e405840d100d0ade1e4836f069604ea159c331066e114c1ea42b18fbe113c3d6426f8d7218a407f426b8be6210a046cc2f10650036006876704d61d6c046872484d7015c3b585f5185e1dd2046c0570ed600343b3826b0ee202343ae83b508aa0cc419b82f102fa1dd423b8dc70ec60ac41e9856b04de176a158c0571bde1daa137c26b0ee2015c3b5800d0ece05f43ba84770b9202343ae83b508aa0cc419b83350a1a14941c9874d00fe1a9c03a868308422b7a135c0570ed617dc2f8875b1a5e1dd2046c08d16e21d6a046c0570ed617d40468774823b0cc419b833508a60472006c381072a003406780d30ec61d243ab82310eb6371c3b88c8b0be21dd2118c057192507ae41585f1105d00361ca8381001a1d8c0f5875b046217d43ba423183d61d6c2fb87710e9208c439b41eb8e9209bc159877509260ccc19b847507f21b0c33c8dc7191639043b887570b22171c0f582b1056e0a5c13542b39b8e17c43b8426f88ae045e6e38770801b0ccc19b847507f21b0c3208103022e04642c682b304de115422b87750eb61d743b8848f00190e5602b876a8703015c3b5838106620ccc1ca83a1171a2e141b58aa687430e041ca833307422e7c1b68aac87430d9c1b48ab6872b114c2588331066e12bc2538333069e1acc1ea83d3016e17c42b986f90dca0e5428083a106ce0da460943a198220db46aa4395866212bc25385011aa20cc41998d4d06d6303a1c0c77507021b2c3a4426d82ba09b21c0c057066e0cd4081847d019e0ec436186070c82046415986a508a61daa1a7c337066a172423d868283d70cdc19981ea86770cc419a807308c60e52184ccff08ca38c2137c33706660c2205cc5230a5232542ab8577017107ae13783a0823b07ac1ea411788fa0ec46cf8e2480fb0b7414d8e2303a5015e03e842900ae13843b84057885201f408b805709c21e4a02bc487085207d4243811d085201f424f84671056015c207883883eb11ac24f411d823a10a403e83210bae07d2164c33106660d7c1c0833b1a960d3c01241f5823a00f408b882b05921e2a01ec331066e117c05a803d1a35047e370832280fb10a408e85f3077607d408f807d08ca047408b8331066a0fac365878700e62da431886ab0a860e64286855087d7119408e8331066e0cd4417882300e62da4318862f016a1aac35b83d90baa0e6203ec11708d22cd403e879687cb088432843bb823e07d4233849f022e121c1f241f5877607d43ba43bb823a045c19b8333090a0d6c24f84670ec61d243ab82790e6e1d9c2c8840f052a034c1fe86c30c5203f20fac5f30239047e08e811f0be61d1208fc725022e1c9c18f8487023a047c3008738823f11941988337016a346c31786b707aa103c0fa873a823b047c092811c861309bc35e83f8823b047408b8726823f1cd408ec117023a12141848783063e1d6c214811f10260eec70e880687770eec20781f510150eee2328331066e02d401e8aae8613150c6d1411d822e168c08e8309024a1e4a184c309024a045c1dd878b0846119c24f83e585d6119408085c7066e0cd423986830c56105c68087868777045c2328331066e2abc05a862f0d6e0f641ea856b0ae2102c3be82a70b89047640b85a3023a204a19fc4290dfd047608e880b08f60cfc3ad845d022e1e0c24385c7066e0cd408086830c5610a454583e4823b045c3c1841d06be121c24f84350d1a04742024309822e04943a441178b460fcc1f583bb0cc6100c41f88250ece2abc31586370a9a1f0c1ad83090fea033408b80870e75100e2e38103066e0cd423e80cf080620bc3b184650d0610fc315830506b61102201c47d02060cdc19a840f0a76100a1f5c3f30776171c0818337066a11fc1f580cf0cc6209422e86830c562abc3b343eb88fe0c3421483bb0b8e0fac21f43f388520eec2e38481093e10d4228835f1c32031c1f9830d08fe10fa1f9c42907e6120424f835f0d1a021421a8e19018e375c13283bb105e1dd455785ad0c561ffc31b8305022d0fce24083f288831d5c55787f0887f040c19b83350862190408c43bb88520eec41c84078902127c02bc437086a0d7c6698dd70a8e386434685ad00ad0eee2148e1508fa1144233882b081e0ec41dd86bc88071af41d843f58b4a375a1f9c35f1c2a15341f18435080d0fae2288e1487cb340440143d1885238521e6c337066603541fc86c30c822b6a1ddc47d07621b0c320810304de0acc3d243b1866e0ccc06783f8867f198c403433b891a1a620b9c29d01fd027e04f81728637000c46a429f81fa189c053428783a62f642b2426f866a0cdc33f40eb8a4e03aa006c31505e211c400641c78906389a006c00d038d08fe00684ca838300340e04231801a15720f0c00d067d0236006808c83b300342644199801a392a0bbc00d097105c600684ac827f0034255413d801a129209dc00d094104e6006844c826b0034137412d801a110a071c00d0895036e0068446817300342204081801a100a012c00d01b5008e00683f2803f00341f5401d801a0f9200dc00d07a10056011800d89a600740068177003604ec09c8bfb003a009439982070e510036006801d03c20092006c12d02e204f405c8081027a04b400a801f026a0a8c3f4800d0f02038c0668198801b04ec0068015027e0184399833b07ea0eec1e641998276) (ReplayFast.packedGroup 6 0x2e669780578186234c09e88d10d46234c09e88d11106015c45b830110ba05f444780b901861b4c44e82db03f20a647048323117e1a2471c861b022d02e606186d3113a220c14c8e09017222fa0bec85d027a234406188b70da6227418081fd024e030c243829b00fa2acc22f88bf02e2231a02bc8d3027a23446e388c701861b4c44e885d182e18c432b82e1024a21bc55e850d16e222fc03b8c2b111e085402b413d818617cc45b813d11060bbc10b8d63115621740be8cff0c5618dc2ca812510dd05f605880b3016a22744638167854e059a09ec5f3116e2174232817d10de0c3423f813d111e085402f8311113a02cc0e98df10c56031c06686370e2e22ac0c982a51ac6021415e82bf050a2de40f9417d824a030a09ec1850616217408082e90be622dc2e480c308fe198c4638aaf016a18ac6f886370e2e19ec06380cd0326086c4558085054a0c3c14285910bce14c4076413999be0522061c17d11a208c4469885d038204e445b80c3025604f412488c7113a073445541398462234c18a817d11a20704168848f0271070642e823111a605f4468888305ce070445b80c3025604f4463889d1156305c17d828f0c361a2419181fd16ea223a118c17d11a2233c2fa88b71b8e231c42e823111062e4c10b8249113a372c2b5829d16a222aa118c8cf0bea22dc0e0c17d11a221745b888bf05ce01dc56386310cae070444781eb842a34720e0c18503f630ac0d1850d0286180c44e417d919e17c42fb88d31a5e22da09cc5ed0b3a04e20b8c4251515047664785430b3a0e9c06d8550822f305c46341038b86156c381855909e6036a02bc2f11ac6077c455403d842e358a006c00d007a116408b8231023a015c42585c702060a9c3f381d3016618bc0e08625092e05ca081c231022e047401e817d03d6015c4258103062605c43db82ef1965040e2e3800d007a11643cb84790382040c05880b30fce09ae2c4815482e3015c08b8745022e015c08e884b007a171c0be81eb001a11640808337066a2b6431586310d061aac23a8497093220fc19d83c508360b246eb882302e22bb202bc11d007a045c0be81eb046217c41598635001a040419a8337007a11642e484770d02037c3f182ed054e162402f87cb0616015c3d982e7030a043c56782b880af0acc31a803d001a037c3f182ed00ae085c684417d801a00f422c8101066e0cd40be85c908ee1a0c359841304d505f608e8117001a212c0be86b90c6a2aba0bec117023a212c2e3800d02fa02d40e0417d807a003424b826a823b08c408b811d0c5e18d435b82b31b8e20bc01e817d05610ace006803d08b2040419b83350b9211dc218411d8462371c006803d08b204745b8881b158e1ea45c981d30fb1047608b800d182e04743f386030de611c44118ac70a4a1eda158c00d007a09ae05a82b2823b00f4209800d007a11dc08085c9023908c608b8231001a00f422c8101066e0cd440b85c908ee17c434188130c5609ac15d880706960ac215dc00d08de38e41088803158e1e82158c00d007a040408e426b801a00f422c8335066e0404341862b0562201c135811d816a0472158c00d007a11642ef83d70fa602c4682426b873e00f208bc26b04621b2c6178d2f191e202c3c18591007a11d419b8333022d09ae59882311a5e1faa09ec5a70c9610f409e8dd30bd614f429b80230bb2006a09ec229155104ae2e586f30c060bd42c184350866147428a84d1025a0b142b485e90a7a008a03cc5a90b3e006a01ec00d00ae0cc419b8079108e04f4407830105ba04ac135882708be301c05a803d0c5e186c205840f0d6e1a2441983d90ad617cc421824918c61eb43e385c503fa0a34191426b80ae04f44078079108e09ac02b82b11c722072158c057027a203c03c884704d60034231805706620cd415886310d560bdc3d6807705760e6217bc2f70c850ac6006846300ae074c56382b08257015c09e812a8577143428d41c1801a040419b8335061104f602b813d104e003439f81c108ca371c42141c180ae0cd419b8079108e1724006810103821a0c315800d00ae000c1dd41c180ae003400187df03a618ac337805700f2211c23f878f08f620cc00187df027a209c1e2841b18ca1fe410e8293085a1f1c2f28674827b015c03c8847001a0404198833706660f2c22f80b50e7e000c3ef80bf182e18ac317834f0d6e20cc1ea83d9081615ac2b8884306be0bc42ed8ca51bfe023601a837280f3015c1d0805700f220cc365878f08fa0234413840f0799023602b808d0186210a06ac3791b5101e62d2848b00ae17b427582c505760c5418e880f0f8e035402b808d1086177421a84710ad220742ed800d00ae0234421850d00f21eb429581c081ab015c06a8827001a169424585ed062a203c1f187f909d60234421856b0a9604f43ef40d580ae169424585ed057602343218842811b1b2c02b878f01aa11f404640d580ae34bc40782ff001a11942e3843f16621fe461780d510650eee0e987de87630d7c1bc8cce87432cc43fc4025891a0094091400d80ae00343b5411781aa2b6c6cf83fe801b0034205841308221d8c3b383c5022e0fd43ba4117801a104c3b185f50be2045c3ad439f8826201a1cac445073d05f62098411105e05f44124103866e0cd43cb87ff020636246d243938e1e0f621c0c361003d)) (q (ReplayFast.packedGroup 6 0x143408442ff94de28ac1df894085b7381c062825a804b2a3c6378024859b36ac1e0409f813e338469a816f1a8d0b2615d85c4807310d4219803885770dbc1b980351c5d0ade244842106be15642ad83c90a7e036a050c70301410ace10e80b31b4d0ac650c85f1142d0a6652b85f114b1062605b841303121272147c62502e509a620980b7093a08f430586dc84cf24bc5338e130b5d0236046836e848b161c2e242318e22006a113c421044d08ae16f82dd1299089e244835f056e0ec2109c5f114b90816147861c820f041c42d80b3113507de11584bf1bd907a615183e4839b053400741c5805609120dcc227050106de0c58213038906be0d785f707cd06be45d85f11171064e0558171031f09242bb82d11726085c29282f103d2063c681853f003506266ca8172807700ec00241718262168c055414588d610a424f4139853602cc5c4411d816e03ea076c29d01f903960d781b705ad0346068807500e623e2068c9bb00e224ca055c05701a202ac1018a0303f23472055c057001a034405580ed023a298c09c89850b162a1c23f8301090629c468e80850426046c07289c8827303b45b080aa823b07ac076c0ed0642049c055800d090e10a454540ed81a2280c055800d00ae298c0c48985010e03b45438b030c7a18642348945014601bc0388df70a4e2722076c0d11a5e298a055c0d100ae03b4531820d01a2015c0768a6314e602ac4a282dd16d2186c344854d150e0c0457040ab81a2015c0768a6314e6280c17e894505ba02ac5b440ed81a229cc00680570312261407681eb140503b66978a87160618e430d894500e604343318a7a81a303440618321001a03b409340d182e2030c02b800d023a051406886310cae04e419082d4827304e40dc81870be6272a0a2c0c306420514093411d8642049c08e80570d96064a0c6c18d02ed064e09c8193037317cc502419396d2186c344846505be0bf4102807d064617cc518828d052a10a40be85c30e0629342c385ab03c104762f9811d128d05162f986cb128d04e62f98a748187030c0a240e38ab6143407181388187030c0b8c33f0019055e2c48171084a10f43754103842e0732061c00d037207ac02b8465018627cc0928977010e34bc53a81930c72186c0e98aaf19fe034450e8a6901620bbc0fe82a702ad030e02b8d010c5618d431b8715024a34bc0618103054a00f40fb86ef030315ac0bec4290b8900f6177803c820705f45268a05060a15d2061cd010c6a1c54318865705d611944af866312fa10a4081895501860602081c2170ab6040c28682a7029215c44b441f793262c0c4e541f1816602d451241b9801a0cfc0dc41dd88ba15c46d641b9926604940f5805711ce34bc4a3890b160618e432a81b9030e23e20dcc90b1a5e251c02b88e7160618fc39086390e160c2c23f8461042e156429885e70b220b3c2ad856b028e14346d68916831304940064145801a051452a8469085216020a2c0571256049c0a289e901db151c04b80ec828b34043188657028a26cc0c3c1ff0303061416641459a0218ac3658a650cc6296c05a830b0c5e19ac318861900e60bac0a285510ab607e40518085030228542b8829d0482135410e80c71b9e28ea0c0c531085219bc32d8147059e17142c8828d054628ec0ae8aee828f15ec2c3813a828b10a468086310c3218ac337865b00e614342908519161215ac16785c50b2202041468a3b02ba19d410182b501460774042853110fd04f618280cd022f02d46f840cb8692109c1ba400d81962a0c006812914c217cc3658a848197032c00681290d9607ca065c129001a298c2fa86cb150d003600680cb150604a44a1846518e6015c0018a2d042a271c08b8057138e000c19482090279045e10a8d6304a62922065c00d1506280402b8943000628b423281d30c5e19ac31286310cae18ac33780b305d6032c4e382ef042e358c6848a49051a05cc10e8675081609042c88dc081970bac03881ff030a06e2006c00d019604a2068cad91a0226ea065c21503e22e8c5b08c73152a151c15f805d1ac637b41d28d96801b34bc0a3812904620bbc02b81170626085c1978d63051a17c400684570b8e20ec50289471462293408082eb01be02cc101830302ba087431586310c5e13545e8867b0cde193c33580d1019605140c3818904d20604120860509ce07da118c057022e17c45028947139628c40ff82eb16c62b6208bc31303fa08c41898117076a17c424d8a05128e272c53a818505d62b64038849106f213f43178cbf0a1a18940428aed024629f406380b501f108c6189823103fa17c44e5837d15b108c62f88946828f34bc02b8129028e25141338c730461099e1da8b6114e508c64e4807100be28bc4fd80de828f2a1c0a3812883fb085c1074147801a280c18585c900ae20d4189894508b207f41778217065e083c6b1828d145e292c10180df02ba08743158631071e2f44337864f0312051c33a8593030107f64a281011406015c4e4818503fe30fc17380710c5618c4317867b0c32195c312821b034605040fe8143145d07f618982ed054e095c12a85890162384457980f883e717c42fb8a64839b149c2ad41c182ba099a0becb030b2a277a09eca2d18d6271a08bc2030412264a061c95503fe257a05cc3471b920e8a02bc0570172049a02bc6cb00ad) (q (ReplayFast.packedGroup 6 0x2cc32e4017802e1b2c0c841f185d6143c0c283c8832312540978d2f002d062610e818c8213076421385ba81f707ec68c40d983f614ca053c0d30b2e2c6200bc0d90c8a094400b82f10046377c03f8dc708aa029c208847501f601ec08483b5093a1b5430d83eb05fe062448e4109817e041c44483a51145008e18982f11b8e160c15386030de60cf42198223044a16f4028802309f20dc41cd8db504b503ee23b84111b8e0bc422a80bf1bbe042407d83b103220ed4083885310aa0a5c0a185971912325c2db8c90832311dc2088455093a08441dd40fb817e03ec1da8389020e19c435e81910b2e034c19d874f1135064643d83a7112d04266e380bf08ee11546e582a503f208540c883b102120ed4083885302860a74644410988aa11dc1d88411093a1b640848619030a15042088455093a1b5435a8655020e216c42983c304d20b840a183d50722068a0c8c0bf082203ec1da8107032201dc0f1cc1f184a05ec6144191876a21e4440810d85c60a7413e40fb88ee104422a849d04ee1b5430d810d158e267a053c07f0626371c1d18057076a03440538583054e1bcc2198051178d029e05f8191184d005e1d180ab08ea104400b807b014e078c0f880fa814f01ec15280a703c7017c0f183cd129a0f5c47f850f076a0b020f1c4550c62186c32b86d5093a0ed446c8889112a0ba41e940a780f6029c07dc94d07ae23fc48e850f076a0f92053c45507d6186c36a849d076a236444488a30a1e2c2437a856b1a16233200bc41108ea01fc18985f1002e095402f82a7041e07e405383d711fa248c1da807501a60a5c14f40a7814e0ed42fe8887115e224c03b80dd852e057462140178be20c4c22a82a501f60bb402f801704ce07e411085f10202029c1da888711262b1c03b82e7030a18ac31883c90416195c28680dd03461544201814103c62632053c455093a1b5436c861b0c322b1c4438073014d03ee2f8845501f6099e1eb839d11f908461f186d881f70a942f8831308aa04041fa862b0c5e186c31286d5093a0ed444388a105ce02cc10580c7053a03ea105c5c9032a2a54449830b030a19ec10d8ccd050107ce17a85830c060a8c110833c823b323408e40d981b2084412482d10aee04ec0f083611bf107162b88db881b303641d18645050e07cc2088c5507f2099c0d7861b076a1b5419a40d98746191414381f318aa17c420883f90416285c45c83b5066a1b5c31280d9085a28f2045c2f3020a0c5c15182210d5e178412b8b5b029a0714040808a84171044105827683e707cc531428788aa00f418980ab03fa11d4208825503e20f5c161892483e3104414383b511b2101445180d303e10a1e208847508aa127420082770daa0bac57588a284ab11542f88255076a21844508405060e165c069828684ab104423a849d08021b5c12a89228803104423a849d04ee1b5c12a8a1085870ed424e86d704ab1894216423d8c7e1c843d7420b876a06ba0f8c29304150136150804c8383216c5638880832307c448b80b71275063618181c081170634045414b856a08f206cc317054608840a682f3020a2d6c040827101b203740638d8f01f202c435782550b120b0c0a581910801070614b81c0885b034c07e441782ba2eca1c4c61b08aa2b1c08684170bbe2202086c6b50c36104422a83c3016a043462c838907a9109665e8d6281fb0a5c07e442383a60d9450d4399873223d21f9c09707e5106e20d89b70bee274220dc5f50be226d208ec2930239105e42781d310f10af615e8650875b08241d64409914617c44504405916217c445744039c0e2a021ffc84d00ee21921fec85500ea23c2134c2e102860a740d282b504d10fe649685f1125d0fd60e98ac713450fce2a3870c87d7074c56389a487cf0334182811a85230c0c0ae829087af218c2f88860869f263c4468dc713e2275405b82f1120e01fc05f807107ad042615986d50db2186c30c81090a820d3a1f2c075041215045aa83ac85830b042a043e38c3215021ebcddf07490f4e2878c2a879b16bc56389d082cf037c5578cff144629bc058816687932b1c03b81a883570ba428785c7158e01dc3158631161219ec32b81aa871f10841c743c7947e247c05b807107490f16080859918750ec642783b507610f0663681288777214c42a885b05c20874149814304d10ec647b818911dd0e9e03b83a58286307a1d1cc6d0c8909b614b826c82670c2c2e4813287430454094439f9a5e27e21cbc3971a4d0e660e9899c871f16b41c743979b8e383a1c7c2a50b850df603a8dfc869f23b41a6c10d13210426084885085670acc039807511d90ace347885080f701ec4318077111101e620d8078849f0b8c15941c5849e0712061c5d301850d2e2e783c686770c1c19d42b78ba602aa0c9c2b703250cee0698610866f0b9c27e433588b21272199c08d0d0904661868118823702cc6f8411986be122431b87170236046404280c716ce1b6c2988cb5081101e61e2848906be375c1e4836f069a01e409d8d588427084c52f433180ee21f216dc0b514250b0622a86170c321aa436c8397085e1272084cac710ed018e031810905810ade1288217056d009638c802480a3014416d432f9a5e0942184c30900910c8e01a8352804b2a3c6838024861334ec184431d98c231e40b78c74861334cc0b78d448213) (ReplayFast.packedGroup 6 0x10340df42ff8b8e36ba17bc9250be2248a178c96f0be225b216dc14311b509f613e85f105e10ac617a82da853f0a7c15842f5816602dc49440fd81a603f20f7c3c303dd0bc647e8143123509f613e88fe82770c0c09d415588be343a072cb6102a900ae01580e4838b11740e2400d801a27620d1c3fd123d052e0a581a2858301dc43d427d8286247213bc07b1189091e12383e884b70df45fc89508383070445e412f80e609da032c22d001a1254032805f025d06a617381a91c69095e1d585c0848f00ac12b406580ca08b4111cb61001907ce1cd81f2842700cc60541f3807e09720ebc33306e5069625b84b50b610666298820a82c7007c1bd413b830a07ec37840918be22442006c00d0c89010e5c981f2805b0d240eb8d731b610036365802d012200344ee801716e217c44ed400d802e2dc41768495058e089c006813b1126243c4cb8411187e18bc312842d0086278a09dc49516e2003417682c70be2244444a8999082230fc3178625085a2794021c199034a010a048c02d0446274c4f78017172e17c44f6402d8d9609440168103002d00b6128802d00a32dc400b402d805a0944048832d0ab614342048051030a07fc19b813a812300b41288017062637ac0aa898d06722cdc36f803501aa02442a7851f1c520dac05041558922097c1bf8e26827724742f8891a80a3268c2f889a4805b1b2c016813b002e2e5c00b81550332005c2488313054e0bb40d285bd008601440b18cb91249055600b85f103320c4c17682a7092206942de804300a2058c65c89228277005c5cb8223005a0fe2045c28d082d00b61118017172e00b42f88495011622e410985f1058e221c17684590332232c05a83650c5618bc35d86b7014e30d41788404811700b42f8830b0b92116404582e7030a30fc03881ff05820f1431586310a1a086c35d8657034605040aa84950426066452e80a7147a0694151855109c616f42d0813a82ab0bb415381a504ad022e24a82130be2091c163819914ba069459d808b0a62055451e42478922106c18982ed054e06640d2804300a226ac2fe8cb8834b15ec0a38e2907021542016cb97092a00b445d82c71112061410988d905da0a9c189820f048e18bc35b86310cae07e4163888905d6124422c8199119a02d461a856b0baa010c02881a50bfa05044c642478b5e33fc557806f01622334236858903ae3614123825a805b12540168213844e0032016c38308b2104417a827d05ce061461f807103fe0cdc318862f0a1a195c31286b70346066401682f7042500b605a83c3186a0f542ea802d0bf21b2434a42f785da10442168a470aa2051c021419986f21244082819885eb0b1c128427d88220de42488459020a106c4e882ed05d606644e280b5155e09f431782970d6e26b461a82f18ad6010a168c37915d90b1e18981fc858714fc1bc834b0276007c1a886648583061419b42a18b4232da14fc5f50bee28da14cc40b0b7d0666213858908da0d2457685bb06de145c28f8198815308741818daf015106ee10e830303750646170846303220ad45e8429185ca171c38584fe84d3303460a81751801099e4ab814312d5096626b82c70a5d055605384a90f5d02f6279801a80870a8411081550bc217bc05e814f068e004c02140bb800e02ea053c47b014d095617383c8823b0cec069840f023908f6307871e8423103c721420b847a2b6a103c5210ab507be2b881ee840304ec2ac411988fe04620e9c1e70a5d064603b8d65158d019603286cb002d059e14a8201186e09b209bc65f0ce609b2032c0650765043613686130521034614e80d081fb0a4c068c19103a5019669780168047323407e4017802e008c03284590bea24e2032c023002e0e8c2fa85f714ea24e453c841105ba01945118b930bbe07cc53782111485019614d80df0c5e1adc03289c10286081c5e882ad00f9019612482f70ad636e45374023802e095406884750c8a005c0328023053229644938b930bbe07cc4d78a5314720d940698597041618aa011c017062607f401182590626083c0fc82ed054e07f402f8411021a29e446289f913820bac0b38071030a18c431781110cae189404281a3085a06540a08a43018e088466580f8821b04042e485f113ee26fc461826906160b9c03881850c62357415c83370cae086c28681a3028202b612b81470aa1019606884950262104400b829f1b8e0bc405f80651272245442c8931016e0a740b98621031e19bc03f88f51bbe0cec0a183c7054a3222032cdc70822005c0328a23021a29ba032c411002e125403280ad0c5e1894160842d141902b66e380bf05e2074c1338a1b141a085c12480b50b2e34242da85b9195501962e481011b8e0bc42088475002e098401e82a51b962e1c0fc834f0616099c31586310c5e186432b86250d6e0b0450d8899133a0f0c05a8c3505ce01c40c283c50d0603e40518c2b015a157c09b80650a0a0dda160c0b302e50a7e12c8411053e0a3c511429f882217c4510828f81be02cc143c28f0c5d09de4538071134d09a64df8c3b118503463228017074629d44998a550be229cc6e382f114d2064c03f8057016a26ec0118ddf01a2287405f83a482cf059c10b89c115b22312133c4230731096649c85f1126d095622c8397124d005e00b822386420942108c29504b1082e35d8b188323)))) (q (q (ReplayFast.packedGroup 6 0x1bc0e483a2825f040403881851a2504ae1d0812f0bbe000c1c083b7067a04ac1198193058e0a1c1b2862b0d76029c0aacc6d00ad04be0c7812e82a335bc127412f825e03b41c8812f04a22dc403a812f074205445b8834b00fe05540c1818504d22e8c0d7415585c20a4c10e81550a1a3584391856b08de02fc00b8acb04822b34333850902ed05561d686530cde05520bbc1af0cf61514183827c82ab34bc636827d06760d42097c12902a205dc1c58b7107120efc31786b70c62195c09782c318da0ee40cf856b02aa371c1be419f9ac2065e28683ac82ef05445b8817706720aac1df862b0cde34bc636817f06760dda0bbc31316e201fc0a8807502ee0cdc563862b0c6219bc30c8209014602146978c6d0922048c17b831b018e073c2cb826d04d22f0a0bbc2e716e201d40a183cc82a32dc41db8399066608cc10e829301660b8c2318d050c5e19ac120856b0492094c178401582ee06e400a4033832e054c1fb8dd102a200cc612819f1941037e06f81a08067350c6a4817919ea00cc6064173816e103c0b9414b85c2052c089407580ea0e6403b823280eb01d4038826684ef065c1eb827687eb0aec16742f5988e308c0788c2c85630ac417a891287d717cc46243e9919623342f988b487cb02d419743e180e601d407641eb83d604c21e4c03d02610e6e2e485c7033504de09b813a871f036c10c428f840e080212ec39b04ba13641e4413985ba04e2143c00305e1095e1c782c283eb14341ea411d81660a1c67f40ed851e10a407688db051e0494479811d11fe121c2f981f511f9047607686cb11b503b608a8127051e198c47b825711f203b408e88ec81db03b41f04257822a0a3c20f8e15086a0e3c1af84f518f60dca076c84f160618ec3038625061a04541f680cf081e0f7c053859111e202e407688ee81730c3c15282ed044202e412b827087c334bc47f411d91ee0f8447c83e511ea116c147858b11fe0c3410a805f11de02dc08e88f11b96144447e43e5851e162c47f830d07c223e447b8b7111fa117402f853911dd0f861478481083e127c21b854719a509a610a821707ca0eca0afc3e102a6057c13443e583f20ed4001800d05c2050c0d7807101660a74085814b8c6218bc32b866b02950f360598c69079900ee234803b04e50ace1598071120d0f8e14e833287b32fac5f680f517b50f5e03d807112710f56149821d0ae214d21e9c2ef042e2db21e6c21d016635ea1e4c03f06a5045e23e80cf022d005e00b8d70878f005c4f543c5802e35aa1ddc0171af10ee600b8a48876f005c45643b5802e22421d9c01713290ec600b8960874f005c50343a5802e0ee21d1c01714ed0e7600b89488733005c4604397802e10521c9c01713c10e4600b89208717005c5074389802e29021c3c017149d0e1600b8a508703005c464437f802e25fa1bec01714890dee00b8a7e86ef005c4e34351802e250a1a7c01715050d2e00b88e8868f005c4b5433d802e21c219cc01713410cde00b8a1e8667005c44f432f802e289a18dc01714590bfe00b8a3285ef005c51a42f1802e2212161c01713510af600b89cc8557005c4de429f802e270a147c01711f509f600b894a84cf005c49a4251802e246211ac017127908ce00b885e845f005c1db4223802e23520d7c0171219067600b89868337005c5444193802e235a0c6c017141105fe00b89ce81830b9c06041639952326c0b78c9082672aec0bc8aa081fb327466180f11a79025e04b812681f7019c01740f788c601cc088401b8b9e174400d40df83f2066c0ce819f1865029600b826680cb168411a4051802e0c6a001c0170005008e22e85710b8e008c35286830d6e1c241ec838b03b9008e22e8571070e0e141c981dc802f0cbc00b81af065e01440118065053d0146697805100ca34bc0118017187a088c01182f081230a946b182bd0251008e1978017004612545b081288047008c128402581f618c2011c32f002e2dc419780a5012219145b88023015602940c980fd065e2dc4189822d04fa0a741018163004a0bdc10e830302ba05fc06f81330c99037e54c815f164502963228b71004602ac0c980fd014a037c317866b0c4a18c432b8619065e06342f8899700e202cc0b9849b0555029606f8313016618bc31286310c320a74101817301ee126c06387690149008e5b8832f051e02441978b71051e1044117803d004508be322828f16e20cbc208822d04fa03946f5829d009208bc4c68cf1199233cc1b6836b0dbe36dc67583bd186508be152802380460bda0c6ca0b133202cc038818d048504ce11785f1026623f2117c94d05fe23fa048c091121d03f6197801701fa06be24a81ad96e204c207ec32f066e191400b80fd044e02aa0b1c0e1054a039470540fd865e06bc00b83d701be18ac05982e30202058c11680fd080a0a9401e81ad067202fc19981bf11b2221c2e4830b030a19ec119822f1bd632220d6c32f035e005c1eb80fd080a00f415280b30922041411682c302c202546f580e5053a26347038ca282c7005c209816308da0ce20b1c40b0826104419c80ab08320d240d6857902c6076219cc8cb0be2233219bc8950be2224a147c411051d0cd60c283c4804708740698022831b17541d6402380460632121c2e102860a7412140fd88b203f2199c571066503f620880fc8667) (ReplayFast.packedGroup 6 0xc9c01088e301da24dc0438b03030a0ba431e83430c32198410d80a30276076c0d1815b0506164433185ad12620f7c0554021815a26fc4bc8071010e008458140ad81d61194056825b00e22c0c31c861b021e198c4dc40ad88ca0c2c2e485af0c5618c431b86571606254419a8c2b01b2086c2868141028602b44b2409380f604b4049897b13f229e459f89388127024c505891101ee2662049c09311d603b44a68087030e196430480a2812704cc4e88093131104ce2d786310c32195c0c38d6d12b104b6462888910c622540f888d8816310a413440a98156085c10a80a904d202c4092832d129e23744ad80f712c502e65b8821501722a6c56380c113e2177c3af40b996e2085c10a898f077e262c2ef834c81630d1431c861b019e11fc1868217042a02e40998997023633fc058812c826718e430d8a9b026502e610a8217068a18e430d863b0c0e1ad4067830d022a243c3318909081e0fec05381c50b22240c05c812c816302c41a286390c3602d40998991132e34040ab898e826718e430d8ad90cc627f2096c90113b62b644c5410d842e085453540f98b8a170c05e855881df0a9c10b820f058a053400f80df8ab210a40be855b0a0e02f42e1401b803603e4086401b80be25cc01b898101de017c1bf8973006e260416f84850b1617a418c895d0b2225c400d80d3185e037a086c543130503e601b898100be17cc4b940ef8be6260a02fc0ef12ea00dc4c0837f00be0a9401e88e50086254c07bc50f03022c2202fc0ef12ea00dc4c0897101ee254c287805f11c903de4b880ef12ea00dc4c0886d06fe0b4c28685190a4223940398d01161218ac2b5866f02fa0b3c153813f025a259c4be833b1305017e4368209006e2604232807104a606a44b3818500be2572077c33f06fd03ae17582e901d902f62b080bc81cb279c10188b481930be411c407b80f6032205dc6d3003d006e1818166801f006c0074013802602ea06fc171003a02aa068c41f080d02a615983e1131d0256054809507b1032613b89c081530f6460480f117c1025607780f317c5022e10482bc801b000c006803705fd0036098800301520ce410b82ef012a0bdc0f5800d07420d1c636831b019218ac337803d1a12022c1c540c985d6000c2d78cff089201bc00b8c5f066d02a600181eb001a11941d0834700e22b640ff81850c5e06a435b850d0a1e0cdc636831b05a2005c19785d51869025669781308127021c17380f6810703b419c811d0579017621483f480b3103c05a83db180d014606982950421013621a8e3c8087096c1ff886a806f174c01b85a3025d01060648c82806f00dc28e85150082013404084bd0085013602084870289010e21485c2808300dc2928523008604c46e382a502a60044095807f017e005c0f140378aa2174c2d1812f0792168c01b81ad0ba604bc021851b002e02fc008807f025630a40988d61054a128c612817b183d00de2e985a3025e153c6e58130802f005c1f28250806701fc04d403180c201541b7401f8006004200ac2ed0099004600f83b7002a04a4119812f08ca04c418981fd06660f8c10e8c4517a22ba43158011070219bc1da86750312164406380d31a52015a00fc131007a0056098812904660c4c00a8591003e00c419982a505e20f8c0a1803304462dc46e5839903f20642019c465028602cc6228bd10c5e086c33582850486031c2b5829901a100c6152831300be010c0f480931b1e09c4111805719fe01740b284650c5e13ec35b856b0b1230d41c0401f802a04a4178808303260edc2cb8154802b0bc41198015076a09a402f8333003e01441db846504a5007e02f833301660bc408082a51b960f8c1118143006611945e88c8919f20ad415680370b5616840d580df003e0e6200ac2f10106064c185818502520c4c0bb85c904660b9c08081fb01520edc15280150bce04cc38d871d02b6186c33485fb0c0e086c328828100ae031c58c83811b8e088c2328041066602cc14885d504850056119810102520bc41738083032602a41db82a503f6074418981770a6212446368057002a010c11180930062031c0a780590245024e05880b504d60e02018ccff0c5618bc35d862516320e042c485c5081603e200ac12905e208cc19983e30166050c00a839900ea118c0a5401582c2039404a80931bd60054644803113190106020826a815307ec1858185062605dc2e4810504c20a5c0ae8051026614c4636805701a603ac5d9813701520e0433880850666162432a85fb02c20bb4153821b0732143c1234083825215140418493063e09e464583b50a6217b402b83b70b22034c0864133861608f42f340fb982e1c4c0ee40639866128c0af85d5189900661d382bd073a0e8c0fd8143032100460c5831105de085c0a081b707a60064008806303da03ec09982d703ee098a0bbc47b02a904be028813082570f8403a82aa81d7029c33b8bb280a30e840958387033a1b2c111805105fe08741ce82e3016604040cd839b060e04bc1d3817705723574085857f00de01c41d180eb057905de02882ff044604bc1d3826919f504be0cd830707360a4c10e839d05c602cc09782bd042e0bbc0bb8183031e042c315866f067631b41a7418f857a01bc03981cb07760e8a0bbc2e3043a0e6c0cd8307025e0af408082b9037635740a0810b0afe)) (q (ReplayFast.packedGroup 6 0x1640d3823719410166013803d0ae2082414f400f829a003a027c0110262013c01b803d0579013e01b813100260244098802906f601c400182ff05ce005c085862f0c4a05cc1a7404b806e103c05b81bf05360c84027886101fe0024025404f881e02dc14d826f0389012e16c86230c4a19a4345811e809307cc1a9404781020a2a018c0310029011614e8a12808302d40538ae5022500fe21a8c65024d00ee0638433086a107c35f40318166003200ac131002234bc014839100060944149800507420d2c10e827d006231b400a40319afa14c42ac4029800a358c15f830f041e094401e80ed002204a40488ba300520d44005855b006e0e74286851f043e0804150823480170044002807500fe001e2ac853f0ab231242ad81e702520c4c107800b084e00dc0228031021207642e28c6d1a5e34741528e2d16f631041ae8567036605bc003400b8016005c61140318692109c0ec846d072900be097803d011500a60d781ff01d9002e00f80be801300a40fc802f0262083410480090062002a01ac173195e0712018c2af08ba00c44cd80ed01d62abc31a82a30e2a06040a4403181f603b2017c1310012121c104820d0c0226c2005c03713690026639820d078e00a4445800b0d46121c10189ed006205c40178663001100be175831700b2031c01781228063038420e804d09e900be175840f0b0a07bc1468cef13a500a60fc8d1d03f20f1c4458483085200a43318a8b0ab60a3c154857b05e6089412e8375042600c2014c55902fa170c10381e70179008610182090765002e101890480130834072400797e6001c01a800b19c2002464380f11bc10026003803500123734004800706d2337467184e90042002c6708cb100961a7c363839707963772004c009000e0da466e8ce309d2002c670824d19d213340148cb11bca012a014c007006a1c02004c00706d2337467184e90042002c6708cd901e603d46588c87005e02bc34f86c7072e0f2c6da400799b600840058ce1001230c40148cdd000e00bc34f86c7072e0f2c1e78d0d190d00be0108356800f002c0048c310052337467e80070aa60002014c0551c09002666d80210092002c6708029071a0024630804f005e0f3c7038c86805f00bc1cb400980920e340378021010a345c004800106be3372004c04700120d62017c6c5068100861f680010092008466e83690752338c66d8ce7099e13941de850118621b9c03386b1045e0e0c0174021801633841f88cb107da18cc0004015856e04ba005c00b19ba0dac5f9400b8016336c024835506e21084000801501ae30c200acb7319c5002e1b68bf280132e041d2400789da13c4673808f198d001600a8011024a00540088429002a004410a8e15000a1a346608372800b07e410a8217002a0044003854f157a0014697812d1c2a1144196807f0cc60d7c02b800900160eac01d836903ca05f42b58147020e00fc0108864807f033c18684db008222f201dc375007e0252004c01506c6004419680050cc601841ba8e2f02f9001e2a88005002a00443318215007613641a98125000e120c035800906ce21fa01dc0150022085401d887f06ea00c40928008807700542148010800b00540088483042e08540928a8b06f200142a781c700b60d9c6c3400588d200ec00283670d9900b60928010804b00c41ba402190ce21cc43581850a1e0954426401988fe04f200ac019010a005400984690906385470186cd0a9e0d9c0024019802a004c10b832d0032005400984691c2a049410b810d007636142a78367038d00661bc80190906380c2a782730dbe2f2a00cc1b51bf6070c3364013804a008411680150286006400980bf1c0e032a00cc21701da008400c829d18ee031c116801516e2020c205802d065a0252016c0210032085c0768c450c6a1c543178625002a2dc46c182e50dbe00b414f857102e6054412b8376804b00841168015042e37ac01286df168e2f5c14e8df501aa005a012c02103f207546ec4021803e009a00cc217002a2dc415e8269073a01c40124015842e0854010807f002a0cb400f8063006e0062031c3e1004e0a740318bc502862d1c5eb82cb01d9006617f829d0031009e0068250802b049410b802107c201fc00a81b5004e08541968bc517920dc40ba825f1781009e10b801502520f7426f832d02f9005600a821700420f8403f8bbf010e009c0444087842a3302013c015042e00841f0807f02522efc10b807f0002099420e8d0d004e30e200acd2f0042085410b807f07c2028c00a81f9014a153c55e8087198202b41af832d0152024a056c0b11c55029610a80a5010f0cb404340a599820ebc1b5887e802b0854010821700fe0f84051832d002a021e5e2817b179100561f08b471982005460c817b183500560a083e1010e029416d8663059a237c0f2801501ba2382052c663059a006c0f280b5184a05b461040a384d2085c00180a5010e00841f081f90146185430b86370c362c0c697827d158e05fa010c0ad004202b410b82ab0256099c012c2e7001a02cc0a18025018102b610a8907042a0e7c10a8269024a256c056862b0c6e0d1408c89f2815b085c10a898f00e202e42d789f6804334bc0568021127102b60928d2f042e07e4010807b138225ec17380870146044430a842b0495008601b830b042e07e4092832b065a) (q (ReplayFast.packedGroup 6 0x319402980130156249c23d83c3081e002c15880bf12262c340118ca68017249c01b892d00220a8c11080610b861c0c122856b0b56008400781f9000e03b403689048007215c43180370be62182000c0010016089c013807908a2000c6368126800700dc00280030032156c083885310c2215442d850d05ca0f52005c00b000200dc00880ab002e007402980630026114400a88a5117622e442b88b505d6010200ac01500ea0064298801f10c5005e19080370156005c0008011024e006c0298063005e0a3437b84f90591005e00080370022170c14680170036005403180ab006200be01788b110c608ac30f88cc8063229442b88b9116a0bac30f402f8be6218445788cb05ba187a00bc0570ad6002c0008017006e02ac0938037000a01d42ad85310a1a007c58488af041621ca00fc84d0416215200bc00b000200dc05588d9116221d456d863917aa218a005c001006e002c00b801b002a018c00f8861117222bc46582dd00a200ba00fc00b002e004400d801300c600540008037003e22ec43188b1119a08ac17d829500a2081404c80ab114607e4588855b0ab2081c06d823f0071007e2f9801e805f31b4055401f8036018c00a88a510ae22d41758c070c561aec0538c6d0185005e0008037024e0c84002810300ea006400180710ab614c4431886110aa214c2ca820b0a1a18e4061870b00f2077442d400b800200dc0168033001600dc0558031002e049c03c801f08c203ac00280190006156c429885b020e07d2005c02f002a005c005807a806700b400080370062005c03d8033002a002a019c127006201ec02180750332007a005c5f30662215a000c01100b6003402780070002170c38182c909f20d7c2d840078a8e01d404b83ee80030044027800d087610e402d80370066001400a806b064a0ca403a820f0ab6039c00380bf0092017402b800b0752158c12c82d7036601a404d8001061201640b5817901f9016617a809d0639012602d800d00660c94002820f017e01d429f8011000e00dc00a806b0156039c2ad8329009e10ec21c85b50b6206942b3835d00ee0b5c0d9806901360004024805f019e09fc184805905ea027462e40598406032411d89d68093103c04f4033824e31b4008804f00b6007415480590a7e051c02b85b1034a089403b806706c600cc1ba8d0d039e0314691812280670c8c02482f3006501de008804f00b637a41d4832306e50166093800d087600442ac855107de016410c81b1037a148409083610a3208c2019c219006500b6008804e804f00b4013801280eb00142ac40718032213202ccdf900b100ee49385f31271000e01d800280df037c001406b81a2000a033ce2b0005017602e8002809b013400140638c02000a030c17d0005016e331800280b338540014057859e000a029ca8b0005013e37f8002807b370c001402d8902000a013c41d0005007624180028037121c0014015824a000a009c49f000500462148002801b0f44001400b9bc616ea001c0030021001e0b4805306e5000e1e08131006e34bc0018013015604a408a8007001600540068c450c5618c438b86570ab2006c29882c30f5e05fa00dc01500e204c40068013032e156a005c12f04c200dc00d4003879204c4009855b025e04c40018027002a311431a87150c561c5c14e81290626045417584650b8e05641778013064214342908dad026a15ac1e080c307e615641478531001616ec205811c8017173c08085910ace0b5c0c1800b043a35f46bf818c80170e14005847b078a179a00dc19d000e0e1a00cc0110076006c002803700320044214855b0a1a0074152803d04b2171200ec8a9112e03ec457401b8cc6004200cc0110cc6007400c802d006e006c46688cb060a03342ca847f1be218e4083861b01de070200cc011024a0064008803b800a0a9c214824501bd006600e80370062118c00c803b02a1006643488a10032228a01dc57110e6077c46c401d8076013c008801d00b230bc02b8011024a21a4059829301a6135202cc011024a21ca027c04f185e015c182803b0022121401884631c76180444d404f985e015c1828117007630bc02b8011003a3454450403b862a00141074031802200bc435803b1166216401888c5090a0074461835b185e229c02b8305022e180445e4031805e21ac23f830d0062226401d88b310b20bb415380bb118600141078d63058a229c066813d1be2191c45e403b8062226401d8029118900ee05d804e806300c4017886b002200ec462835b185e229c02b847d07ce216201dc02f10d60c3423f803b00b2015a01dc02f10d611fc18680110902107c24f885907ce046c01d88a680b3033c08d8858809f17cc461402f80220494459802f006300dc461402f8d960faa014cd2f05a900860f380f8803f0b0442a40179186218403b888680170ec41c98007802e04c46e38007054a007c01082ff002200c414e802f001500860028130800f04c401e800680172e9c60140078262001c0e882690849001e09880070052004456c86350e2a008400282eb08ca0a94071800a800f04c401482eb08ca0a940278005003e0ce40088c450c6a1c54071807f0256001a027c0210021005e0278015003e005c05f813119fe18c431786570cd61adc008800506420a9401e80910186009c0e2829f048601c401380050baa) (ReplayFast.packedGroup 4 0x5200040028011009a049c18b800300c2015c03285ab04f6003a001c01100020014093801b002610e418b8105002a000c15182210af6170c01085ab039a001c10c4003802a00440008005024e006c02980630576004c01b83170142163c14684c30452002c003825f008e031c00080050006049c00d8063017e00440098451006e013463280ab00a60c5c08280170ab606cc0068009020e0fa426a840f051222e200bc1f90056003200ac0110002001400181270036014c03182bb0026114401b804d18ca02ac18b84d70b0e34b426e84df0ab602fc1d48375000e07e40ca82cd018e003600680b5081e058a006c3e9001a2974509804518ed00360068a6f13fe28ac03982fd027100362f9830100fa28a2002c005054a156c03084d700dd000e02d8001001a12dc25a800300c2015c13d8275024e003e008801b0246004c0eb83a9000e15641c785508007003401680030002004402680370ad60aec26b858709ba0dd402a8e05024e319405580150be600ec0748940801b002c00180010022013401b800d024e00fc055800f011a0d840f080650af615ac00a85f3128200d448e4015927e012c48d400f807a0092005c02d006e004400e8013000e08640e9855a8007000c0008011009a00dc093892f125a24a4082801b062e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21601 : (runProg 6 (evenMask 217) (s21601,get4 s21601 0) p21601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h72 h76 h78 h80 h84 h100 h103 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u100 Z2062 100) 103) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21601 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4518,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1206 20),Z5572,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2225,(R Z6813 u4 4),Z2225,Z2225⟩,Z3320⟩,⟨⟨(R Z298 u78 78),(R Z4806 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1407,Z5846,Z1407,Z1407⟩,⟨(R u109 Z2409 109),Z7178,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3594⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5102 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z6182,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z7525 u116 116),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3856⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z5296,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6524,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 Z2984 124),Z4210⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),Z5623,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6904,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3432⟩,⟨⟨Z369,(R Z4836 u72 72),Z369,Z369⟩,⟨Z1440,(R Z5984 u4 4),Z1440,Z1440⟩,⟨(R u49 Z2490 49),Z7227,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3649⟩,⟨⟨(R u80 Z758 80),(R Z5133 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,(R Z6270 u116 116),Z1606,Z1606⟩,⟨(R u120 Z2773 120),Z7547,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3885⟩,⟨⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R Z6604 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u124 Z3029 124),Z4327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z5675,Z1330,Z1330⟩,⟨(R u109 Z2320 109),Z6959,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3467⟩,⟨⟨(R Z509 u76 76),(R Z4871 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R Z6016 u4 4),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z7318,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3722⟩,⟨⟨Z883,(R Z5177 u78 78),Z883,Z883⟩,⟨(R Z1734 u36 36),Z6392,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 Z2820 120),(R Z7637 u116 116),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4042 u72 72)⟩,⟨⟨Z1139,Z5480,Z1139,Z1139⟩,⟨Z2083,(R Z6718 u4 4),Z2083,Z2083⟩,(R u124 (R Z3102 u116 116) 124),Z4394⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4766 u72 72) u78 78),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1360,Z5738,Z1360,Z1360⟩,⟨(R u45 Z2337 45),Z7083,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩,⟨⟨Z557,(R Z5061 u78 78),Z557,Z557⟩,⟨(R u29 Z1505 29),(R Z6078 u116 116),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z7505,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3774⟩,⟨⟨(R Z983 u84 84),Z5230,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6458,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R u113 Z2921 113),(R Z4162 u78 78)⟩,⟨⟨Z1180,Z5527,Z1180,Z1180⟩,⟨Z2178,(R Z6753 u4 4),Z2178,Z2178⟩,Z3209,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1213 20),Z5580,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2241,(R Z6832 u4 4),Z2241,Z2241⟩,Z3337⟩,⟨⟨Z314,(R Z4812 u72 72),Z314,Z314⟩,⟨Z1411,Z5868,Z1411,Z1411⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7204,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5108 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z6202 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2714 113),(R Z7531 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩,⟨⟨(R u29 Z1057 29),Z5312,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1931,(R Z6538 u104 104),Z1931,Z1931⟩,(R u124 Z2988 124),Z4226⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),Z5636,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6911 u116 116),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3439⟩,⟨⟨Z406,(R Z4842 u72 72),Z406,Z406⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5990 u4 4),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u49 Z2494 49),(R Z7272 u116 116),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3672⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z5141 u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1644 80),Z6354,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2777,(R Z7553 u116 116),Z2777,Z2777⟩,(R Z3990 u72 72)⟩,⟨⟨Z1119,Z5449,Z1119,Z1119⟩,⟨(R u103 Z2022 103),(R Z6612 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3033 124),Z4343⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4730,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,Z5693,Z1347,Z1347⟩,⟨(R u109 Z2324 109),(R Z6976 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3506⟩,⟨⟨(R u12 Z513 12),(R Z4884 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),Z6032,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),Z7490,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩,⟨⟨Z908,(R Z5185 u78 78),Z908,Z908⟩,⟨(R u100 Z1749 100),Z6406,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u103 Z2827 103),(R Z7718 u116 116),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4123 u78 78)⟩,⟨⟨Z1144,Z5497,Z1144,Z1144⟩,⟨(R u109 Z2121 109),(R (R Z6725 u4 4) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3121 29) 45),Z4414⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4771 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,Z5796,Z1382,Z1382⟩,⟨(R u109 Z2357 109),(R Z7087 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3564⟩,⟨⟨(R Z562 u76 76),(R Z5068 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),Z6114,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),Z7509,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3799⟩,⟨⟨Z988,Z5241,Z988,Z988⟩,⟨(R u100 Z1848 100),(R Z6470 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2942,(R Z4170 u78 78)⟩,⟨⟨Z1192,Z5536,Z1192,Z1192⟩,⟨Z2185,(R Z6766 u4 4),Z2185,Z2185⟩,(R Z3258 u128 128),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1229,Z5596,Z1229,Z1229⟩,⟨(R u12 Z2249 12),(R (R Z6850 u4 4) u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3385⟩,⟨⟨(R Z325 u39 39),(R Z4821 u72 72),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u20 Z1415 20),(R Z5960 u4 4),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7208,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3633⟩,⟨⟨(R Z695 u16 16),(R Z5114 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),(R Z6210 u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2757 u56 56),Z7536,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3877⟩,⟨⟨(R u93 Z1082 93),Z5424,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z6548 u116 116),Z1943,Z1943⟩,Z2999,Z4246⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,Z5642,Z1315,Z1315⟩,⟨(R u45 Z2312 45),Z6947,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3455⟩,⟨⟨Z459,(R Z4848 u72 72),Z459,Z459⟩,⟨(R u29 Z1475 29),(R Z5996 u4 4),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2502 49),Z7308,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3691⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5158 u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6362,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2787,Z7567,Z2787,Z2787⟩,(R Z4002 u72 72)⟩,⟨⟨Z1125,Z5457,Z1125,Z1125⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6632 u116 116),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3051,Z4362⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4754 u72 72) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1352,Z5701,Z1352,Z1352⟩,⟨Z2329,(R Z7009 u104 104),Z2329,Z2329⟩,Z3514⟩,⟨⟨(R u12 Z520 12),(R Z4892 u72 72),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1496 93),Z6052,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z7494,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3741⟩,⟨⟨(R Z930 u84 84),Z5213,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,(R Z6426 u116 116),Z1755,Z1755⟩,⟨(R (R u120 (R (R Z2887 u104 104) u116 116) 120) u128 128),(R Z7748 u116 116),(R (R u120 (R (R Z2887 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2887 u104 104) u116 116) 120) u128 128)⟩,(R Z4134 u78 78)⟩,⟨⟨Z1148,Z5508,Z1148,Z1148⟩,⟨Z2156,(R Z6737 u4 4),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109),Z4426⟩⟩,⟨⟨⟨Z261,(R Z4779 u72 72),Z261,Z261⟩,⟨Z1388,Z5802,Z1388,Z1388⟩,⟨(R u109 Z2363 109),Z7091,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3574⟩,⟨⟨(R u12 Z569 12),(R Z5090 u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1530 93),Z6132,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2591 49),Z7515,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3821⟩,⟨⟨(R u20 Z994 20),Z5251,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6486,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,Z2965,(R Z4183 u78 78)⟩,⟨⟨Z1197,Z5552,Z1197,Z1197⟩,⟨Z2198,(R Z6793 u4 4),Z2198,Z2198⟩,(R u64 Z3267 64),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4594,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5607,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u100 Z2270 100),Z6890,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3395⟩,⟨⟨(R Z347 u72 72),(R Z4829 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u20 Z1424 20),(R Z5977 u4 4),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u64 Z2443 64),Z7216,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),(R Z5122 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1592 93),Z6246,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2764 120),(R Z7542 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3881⟩,⟨⟨Z1096,Z5430,Z1096,Z1096⟩,⟨Z1949,Z6556,Z1949,Z1949⟩,(R Z3020 u60 60),Z4314⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z5654,Z1323,Z1323⟩,⟨(R u109 Z2316 109),Z6952,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3462⟩,⟨⟨Z478,(R Z4857 u72 72),Z478,Z478⟩,⟨(R u29 Z1483 29),(R (R Z6006 u4 4) u116 116),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z7313,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6374,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7582 u116 116),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,(R Z4023 u72 72)⟩,⟨⟨Z1133,Z5474,Z1133,Z1133⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z6664 u116 116),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,(R u124 Z3094 124),Z4370⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4759 u72 72) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z5724,Z1356,Z1356⟩,⟨(R u45 Z2333 45),Z7054,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3533⟩,⟨⟨Z550,(R Z4903 u72 72),Z550,Z550⟩,⟨(R u29 Z1501 29),Z6066,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2554 113),Z7501,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩,⟨⟨Z934,Z5221,Z934,Z934⟩,⟨(R (R Z1787 u36 36) u39 39),Z6436,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R (R u120 (R (R Z2891 u104 104) u116 116) 120) u128 128),(R Z4146 u78 78)⟩,⟨⟨Z1167,Z5516,Z1167,Z1167⟩,⟨Z2161,(R Z6745 u4 4),Z2161,Z2161⟩,(R Z3205 u128 128),Z4443⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R Z4800 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1395,Z5816,Z1395,Z1395⟩,⟨(R u45 Z2386 45),(R Z7112 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3579⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z5096 u78 78),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨Z1553,Z6152,Z1553,Z1553⟩,⟨(R u113 Z2615 113),Z7520,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3843⟩,⟨⟨(R u20 Z1002 20),Z5283,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6506,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u124 Z2975 124),Z4198⟩,⟨⟨Z1201,Z5558,Z1201,Z1201⟩,⟨Z2211,(R (R Z6800 u4 4) u116 116),Z2211,Z2211⟩,(R u64 (R (R Z3286 u56 56) u60 60) 64),Z4495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4519,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1207 20),Z5575,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2236,(R Z6818 u4 4),Z2236,Z2236⟩,Z3326⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4807 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1408,Z5855,Z1408,Z1408⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7180 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3595⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5103 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z6186,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2682 49),Z7526,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩,⟨⟨Z1042,Z5297,Z1042,Z1042⟩,⟨Z1924,Z6526,Z1924,Z1924⟩,(R u124 Z2985 124),Z4211⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z5624,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2279 100),Z6905,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3433⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4837 u72 72),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨(R u124 Z1443 124),(R Z5986 u4 4),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2491 49),(R Z7242 u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3651⟩,⟨⟨Z776,(R Z5136 u78 78),Z776,Z776⟩,⟨(R Z1627 u16 16),Z6349,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u120 Z2774 120),Z7548,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3890⟩,⟨⟨Z1116,Z5441,Z1116,Z1116⟩,⟨(R Z1974 u104 104),(R (R Z6606 u104 104) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u124 Z3030 124),Z4334⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4703,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1333,Z5679,Z1333,Z1333⟩,⟨(R u109 Z2321 109),Z6960,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495⟩,⟨⟨(R Z510 u78 78),(R Z4874 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1488 93),(R Z6020 u4 4),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R Z7326 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3724⟩,⟨⟨(R u20 Z894 20),(R Z5178 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1735 u36 36),Z6402,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7638,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,(R Z4046 u72 72)⟩,⟨⟨Z1140,Z5489,Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R Z6719 u4 4),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u124 (R Z3103 u116 116) 124) u128 128),Z4399⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4767 u72 72) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,Z5741,Z1368,Z1368⟩,⟨(R u45 Z2338 45),Z7084,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3547⟩,⟨⟨(R Z559 u76 76),(R Z5064 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),(R Z6080 u116 116),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2574 u116 116),(R Z7506 u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3793⟩,⟨⟨(R Z984 u84 84),Z5233,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 (R u100 Z1798 100) 103),(R Z6462 u104 104),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R u113 Z2928 113),(R Z4163 u78 78)⟩,⟨⟨Z1181,Z5530,Z1181,Z1181⟩,⟨Z2182,(R Z6757 u4 4),Z2182,Z2182⟩,(R u64 Z3216 64),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1215,Z5586,Z1215,Z1215⟩,⟨Z2242,(R (R Z6833 u4 4) u116 116),Z2242,Z2242⟩,Z3339⟩,⟨⟨(R Z322 u39 39),(R Z4815 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1412,(R Z5954 u4 4),Z1412,Z1412⟩,⟨(R u109 Z2420 109),Z7205,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3616⟩,⟨⟨(R Z692 u16 16),(R Z5109 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),(R Z6204 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2731,Z7532,Z2731,Z2731⟩,Z3874⟩,⟨⟨(R u93 Z1070 93),Z5418,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R Z6540 u104 104),Z1936,Z1936⟩,Z2990,Z4227⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4667,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,Z5637,Z1304,Z1304⟩,⟨(R u45 Z2297 45),Z6918,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3451⟩,⟨⟨(R u1 Z408 1),(R Z4843 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z5992 u4 4),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2495 49),Z7276,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3675⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5142 u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u80 Z1646 80),Z6356,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2778,(R Z7554 u116 116),Z2778,Z2778⟩,(R Z3992 u72 72)⟩,⟨⟨Z1120,Z5452,Z1120,Z1120⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6616 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u124 Z3034 124),Z4350⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4731,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,Z5696,Z1348,Z1348⟩,⟨(R u109 Z2325 109),Z6987,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3508⟩,⟨⟨(R u12 Z515 12),(R Z4887 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1492 93),Z6033,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),Z7491,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩,⟨⟨Z926,(R Z5186 u78 78),Z926,Z926⟩,⟨(R u100 Z1750 100),Z6410,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u103 Z2830 103),Z7734,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1145,Z5498,Z1145,Z1145⟩,⟨Z2136,(R Z6734 u4 4),Z2136,Z2136⟩,(R u109 (R u93 Z3141 93) 109),Z4415⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4775 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z5797,Z1383,Z1383⟩,⟨(R u109 Z2358 109),Z7088,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3566⟩,⟨⟨(R Z563 u76 76),(R Z5072 u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1510 29),Z6116,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2579 49),Z7512,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3811⟩,⟨⟨(R u20 Z990 20),Z5242,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1853 100),(R Z6472 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2946,(R Z4171 u78 78)⟩,⟨⟨Z1193,Z5537,Z1193,Z1193⟩,⟨Z2187,(R Z6768 u4 4),Z2187,Z2187⟩,(R Z3259 u128 128),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 Z1231 120),Z5601,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u12 Z2255 12),(R (R Z6863 u4 4) u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3388⟩,⟨⟨(R u103 Z341 103),(R Z4824 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u12 Z1416 12),(R Z5964 u4 4),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2424 109),(R Z7209 u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3635⟩,⟨⟨Z696,(R Z5116 u78 78),Z696,Z696⟩,⟨(R u93 Z1582 93),(R Z6212 u116 116),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2760 u56 56),Z7537,(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3878⟩,⟨⟨(R u93 Z1083 93),Z5425,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,Z6550,Z1945,Z1945⟩,Z3012,Z4247⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1316,Z5645,Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z6948,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3456⟩,⟨⟨(R u12 Z471 12),(R Z4850 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1476 29),(R (R Z5998 u4 4) u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),Z7310,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6364,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7570 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4006 u72 72)⟩,⟨⟨Z1128,Z5458,Z1128,Z1128⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6654 u116 116),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u124 Z3081 124),Z4363⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4755 u72 72) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,Z5718,Z1353,Z1353⟩,⟨(R u45 Z2330 45),Z7017,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩,⟨⟨(R u12 Z522 12),(R Z4893 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1497 93),Z6054,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R Z7495 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩,⟨⟨(R Z931 u84 84),Z5215,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,(R Z6428 u116 116),Z1763,Z1763⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),Z7749,(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩,(R Z4138 u78 78)⟩,⟨⟨Z1154,Z5510,Z1154,Z1154⟩,⟨Z2157,(R (R Z6740 u4 4) u104 104),Z2157,Z2157⟩,Z3158,Z4427⟩⟩,⟨⟨⟨Z262,(R Z4782 u72 72),Z262,Z262⟩,⟨Z1391,Z5805,Z1391,Z1391⟩,⟨Z2382,Z7093,Z2382,Z2382⟩,Z3575⟩,⟨⟨(R u12 Z575 12),(R Z5091 u78 78),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1531 93),(R Z6138 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2612 113),(R Z7516 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3823⟩,⟨⟨(R u20 Z996 20),Z5261,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6496,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R Z2968 u60 60),(R Z4186 u78 78)⟩,⟨⟨Z1198,Z5553,Z1198,Z1198⟩,⟨Z2199,(R Z6794 u4 4),Z2199,Z2199⟩,(R u64 Z3268 64),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4595,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,Z5618,Z1254,Z1254⟩,⟨(R u124 Z2271 124),(R Z6895 u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3397⟩,⟨⟨Z356,(R Z4831 u72 72),Z356,Z356⟩,⟨(R u12 Z1425 12),(R Z5978 u4 4),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u64 Z2452 64),Z7220,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3644⟩,⟨⟨(R Z748 u16 16),(R Z5125 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z6250,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2768,(R Z7543 u104 104),Z2768,Z2768⟩,Z3882⟩,⟨⟨Z1107,Z5432,Z1107,Z1107⟩,⟨Z1969,Z6560,Z1969,Z1969⟩,(R Z3023 u60 60),Z4318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z5657,Z1327,Z1327⟩,⟨(R u109 Z2317 109),(R Z6953 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3463⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4858 u72 72),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),(R (R Z6008 u4 4) u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R Z7314 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6378 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2817 120),(R (R Z7606 u104 104) u116 116),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4027 u72 72)⟩,⟨⟨Z1134,Z5475,Z1134,Z1134⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z6676,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128),Z4374⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4761 u72 72) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,Z5732,Z1357,Z1357⟩,⟨(R u45 Z2334 45),Z7055,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3536⟩,⟨⟨Z551,(R Z5058 u78 78),Z551,Z551⟩,⟨(R u29 Z1502 29),(R Z6070 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),Z7502,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩,⟨⟨Z936,Z5226,Z936,Z936⟩,⟨(R (R Z1788 u36 36) u39 39),Z6450,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R (R u120 (R (R Z2892 u104 104) u116 116) 120) u128 128),(R Z4147 u78 78)⟩,⟨⟨Z1169,Z5519,Z1169,Z1169⟩,⟨Z2162,(R Z6748 u4 4),Z2162,Z2162⟩,(R Z3206 u128 128),Z4446⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R Z4801 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1396,Z5841,Z1396,Z1396⟩,⟨(R u45 Z2394 45),Z7174,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3589⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5097 u78 78),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1554 29),Z6170,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z7522,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3848⟩,⟨⟨(R u20 Z1004 20),Z5284,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1905 109),(R Z6510 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z2976 124),Z4202⟩,⟨⟨(R u20 Z1202 20),Z5567,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2212,(R Z6806 u4 4),Z2212,Z2212⟩,Z3317,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4526,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1209,Z5576,Z1209,Z1209⟩,⟨Z2237,(R (R Z6821 u4 4) u104 104),Z2237,Z2237⟩,Z3327⟩,⟨⟨Z300,(R Z4808 u72 72),Z300,Z300⟩,⟨Z1409,Z5856,Z1409,Z1409⟩,⟨(R u109 Z2411 109),Z7185,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5104 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z6190,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2687 49),Z7527,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3866⟩,⟨⟨(R u29 Z1044 29),Z5301,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,Z6533,Z1925,Z1925⟩,(R u124 Z2986 124),Z4218⟩⟩,⟨⟨⟨Z35,Z4651,Z35,Z35⟩,⟨(R u93 Z1287 93),Z5632,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2280 124),Z6906,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3434⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4838 u72 72),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R u124 Z1446 124),(R Z5988 u4 4),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2492 49),Z7248,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3666⟩,⟨⟨(R u80 Z813 80),(R Z5137 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1638 80),Z6350,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 Z2775 120),Z7550,(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R (R Z3979 u72 72) u78 78)⟩,⟨⟨Z1117,Z5442,Z1117,Z1117⟩,⟨Z1975,(R (R Z6608 u104 104) u116 116),Z1975,Z1975⟩,(R u124 Z3031 124),Z4336⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4706,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,Z5688,Z1341,Z1341⟩,⟨(R u109 Z2322 109),Z6971,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4875 u72 72),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1489 93),(R Z6024 u4 4),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),Z7332,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3726⟩,⟨⟨(R u20 Z897 20),(R Z5181 u78 78),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1736 u36 36),Z6404,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u120 Z2822 120),(R (R Z7661 u104 104) u116 116),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z4047 u72 72)⟩,⟨⟨Z1142,Z5493,Z1142,Z1142⟩,⟨(R u109 Z2110 109),(R Z6720 u4 4),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u124 (R Z3104 u116 116) 124) u128 128),Z4402⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4769 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1380,Z5742,Z1380,Z1380⟩,⟨(R u45 Z2339 45),Z7085,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3559⟩,⟨⟨(R Z560 u76 76),(R Z5066 u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1507 29),Z6082,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2576 49),Z7507,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨(R Z985 u84 84),Z5238,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1799 100),(R Z6464 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2933 113),(R Z4166 u78 78)⟩,⟨⟨Z1184,Z5531,Z1184,Z1184⟩,⟨Z2183,(R Z6761 u4 4),Z2183,Z2183⟩,(R u64 Z3217 64),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1218 20),Z5589,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2243,(R Z6834 u4 4),Z2243,Z2243⟩,Z3382⟩,⟨⟨(R Z323 u39 39),(R Z4817 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1413,(R Z5956 u4 4),Z1413,Z1413⟩,⟨(R u109 Z2421 109),Z7206,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3620⟩,⟨⟨(R Z693 u16 16),(R Z5110 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1569 29),Z6205,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2734,(R Z7533 u116 116),Z2734,Z2734⟩,Z3875⟩,⟨⟨(R u93 Z1076 93),Z5420,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z6541,Z1937,Z1937⟩,Z2991,Z4234⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,Z5638,Z1307,Z1307⟩,⟨(R u45 Z2300 45),Z6920,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨(R u1 Z420 1),(R Z4844 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1473 29),(R Z5993 u4 4),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2496 49),(R Z7281 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3689⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5146 u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u80 Z1649 80),Z6358,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2780,(R Z7555 u116 116),Z2780,Z2780⟩,(R Z3994 u72 72)⟩,⟨⟨Z1121,Z5453,Z1121,Z1121⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6620 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u124 Z3035 124),Z4351⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4751 u72 72) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z5697,Z1349,Z1349⟩,⟨(R u109 Z2326 109),Z6989,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3509⟩,⟨⟨(R u12 Z518 12),(R Z4888 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1494 93),Z6035,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),Z7492,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3737⟩,⟨⟨Z927,(R Z5192 u78 78),Z927,Z927⟩,⟨(R u100 Z1752 100),Z6412,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u103 Z2833 103),(R Z7735 u116 116),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4131 u78 78)⟩,⟨⟨Z1146,Z5501,Z1146,Z1146⟩,⟨Z2150,(R Z6735 u4 4),Z2150,Z2150⟩,(R u109 (R u93 Z3147 93) 109),Z4418⟩⟩,⟨⟨⟨Z244,(R Z4777 u72 72),Z244,Z244⟩,⟨Z1384,Z5800,Z1384,Z1384⟩,⟨(R u109 Z2360 109),(R Z7089 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3570⟩,⟨⟨Z564,(R Z5088 u78 78),Z564,Z564⟩,⟨(R u93 Z1527 93),Z6122,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2587 49),Z7513,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3813⟩,⟨⟨(R u20 Z991 20),Z5245,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1859 100),Z6474,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2953,(R Z4172 u78 78)⟩,⟨⟨Z1195,Z5540,Z1195,Z1195⟩,⟨Z2189,(R Z6772 u4 4),Z2189,Z2189⟩,(R Z3260 u128 128),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 Z1236 120),Z5602,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6869 u4 4) u116 116),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,Z3392⟩,⟨⟨(R u103 Z344 103),(R Z4825 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u12 Z1419 12),(R Z5974 u4 4),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2435,Z7210,Z2435,Z2435⟩,Z3637⟩,⟨⟨Z724,(R Z5118 u78 78),Z724,Z724⟩,⟨(R u93 Z1583 93),Z6224,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u120 Z2762 120),(R Z7539 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3879⟩,⟨⟨Z1091,Z5426,Z1091,Z1091⟩,⟨Z1946,Z6552,Z1946,Z1946⟩,Z3017,Z4250⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4685,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,Z5646,Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z6949,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩,⟨⟨(R u12 Z472 12),(R Z4852 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1477 29),(R (R Z6000 u4 4) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z7311,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6366,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2812 u39 39) u56 56),Z7571,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,(R Z4007 u72 72)⟩,⟨⟨Z1131,Z5462,Z1131,Z1131⟩,⟨Z2045,(R Z6656 u116 116),Z2045,Z2045⟩,(R u124 Z3082 124),Z4366⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4756 u72 72) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,Z5719,Z1354,Z1354⟩,⟨(R u45 Z2331 45),Z7039,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩,⟨⟨Z531,(R Z4896 u72 72),Z531,Z531⟩,⟨(R u93 Z1498 93),Z6056,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),Z7496,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩,⟨⟨(R Z932 u84 84),Z5216,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨(R u120 (R (R Z2889 u104 104) u116 116) 120),(R Z7776 u116 116),(R u120 (R (R Z2889 u104 104) u116 116) 120),(R u120 (R (R Z2889 u104 104) u116 116) 120)⟩,(R Z4142 u78 78)⟩,⟨⟨Z1155,Z5512,Z1155,Z1155⟩,⟨Z2158,(R (R Z6742 u4 4) u116 116),Z2158,Z2158⟩,(R u64 Z3169 64),Z4434⟩⟩,⟨⟨⟨Z263,(R Z4783 u72 72),Z263,Z263⟩,⟨Z1393,Z5806,Z1393,Z1393⟩,⟨(R u45 Z2383 45),Z7095,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3577⟩,⟨⟨(R u12 Z581 12),(R Z5093 u78 78),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1533 93),(R Z6148 u116 116),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2613 113),Z7517,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3824⟩,⟨⟨(R u20 Z998 20),Z5278,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6502 u104 104),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R Z2970 u60 60),(R Z4187 u78 78)⟩,⟨⟨Z1199,Z5554,Z1199,Z1199⟩,⟨Z2209,(R Z6795 u4 4),Z2209,Z2209⟩,(R u64 Z3274 64),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4603,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),Z5619,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2273 100),Z6901,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3399⟩,⟨⟨Z357,(R Z4832 u72 72),Z357,Z357⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5980 u4 4),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R Z2457 u16 16),(R Z7221 u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3645⟩,⟨⟨(R u80 Z755 80),(R Z5126 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),(R Z6264 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2771 120),(R Z7544 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3883⟩,⟨⟨Z1108,Z5434,Z1108,Z1108⟩,⟨(R Z1971 u104 104),(R Z6572 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 Z3026 124),Z4322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,Z5661,Z1328,Z1328⟩,⟨(R u109 Z2318 109),Z6954,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3464⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4869 u72 72),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),(R Z6010 u4 4),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z7315,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z6380 u116 116),Z1712,Z1712⟩,⟨(R u120 Z2818 120),(R Z7612 u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4030 u72 72)⟩,⟨⟨Z1136,Z5476,Z1136,Z1136⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),(R Z6713 u4 4),(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128),Z4378⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4762 u72 72) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z5736,Z1358,Z1358⟩,⟨(R u45 Z2335 45),Z7056,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3538⟩,⟨⟨Z555,(R Z5059 u78 78),Z555,Z555⟩,⟨(R u29 Z1503 29),(R Z6072 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2556 113),Z7503,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩,⟨⟨(R u20 Z941 20),Z5228,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1789 u36 36),Z6454,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2895 49),(R Z4155 u78 78)⟩,⟨⟨Z1170,Z5520,Z1170,Z1170⟩,⟨Z2166,(R Z6750 u4 4),Z2166,Z2166⟩,(R Z3207 u128 128),Z4450⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z4802 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1400,Z5842,Z1400,Z1400⟩,⟨(R u45 Z2395 45),Z7175,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z5100 u78 78),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1555 29),Z6178,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2617 113),(R Z7523 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3850⟩,⟨⟨(R u20 Z1007 20),Z5292,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z1906 109),(R Z6512 u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2979,Z4203⟩,⟨⟨Z1203,Z5570,Z1203,Z1203⟩,⟨Z2213,(R Z6807 u4 4),Z2213,Z2213⟩,Z3318,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1212 20),Z5579,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2238,(R (R Z6823 u4 4) u116 116),Z2238,Z2238⟩,Z3333⟩,⟨⟨Z308,(R Z4811 u72 72),Z308,Z308⟩,⟨Z1410,Z5862,Z1410,Z1410⟩,⟨(R u109 Z2412 109),Z7203,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5106 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z6192,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2708 113),Z7528,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3868⟩,⟨⟨(R u29 Z1056 29),Z5305,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1927,Z6534,Z1927,Z1927⟩,(R u124 Z2987 124),Z4219⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4655,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),Z5633,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z6909 u104 104),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3436⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4840 u72 72),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R u124 Z1452 124),(R Z5989 u4 4),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2493 49),(R Z7265 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3671⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z5139 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1640 80),Z6352,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u120 Z2776 120),(R Z7552 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z3983 u72 72)⟩,⟨⟨Z1118,Z5445,Z1118,Z1118⟩,⟨(R Z1976 u104 104),(R Z6610 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u124 Z3032 124),Z4342⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4707,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1345,Z5692,Z1345,Z1345⟩,⟨(R u109 Z2323 109),Z6975,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩,⟨⟨Z512,(R Z4883 u72 72),Z512,Z512⟩,⟨(R u93 Z1490 93),Z6030,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z7489,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3729⟩,⟨⟨(R u20 Z898 20),(R Z5182 u78 78),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1737,Z6405,Z1737,Z1737⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7667 u116 116),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,(R Z4122 u78 78)⟩,⟨⟨Z1143,Z5494,Z1143,Z1143⟩,⟨(R u109 Z2115 109),(R (R Z6723 u4 4) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u45 (R u29 Z3115 29) 45),Z4403⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4770 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,Z5752,Z1381,Z1381⟩,⟨(R u109 Z2356 109),Z7086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3563⟩,⟨⟨(R Z561 u76 76),(R Z5067 u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1508 29),Z6084,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2577 49),Z7508,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3795⟩,⟨⟨(R Z986 u84 84),Z5240,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1846 100),Z6466,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u113 Z2934 113),(R Z4167 u78 78)⟩,⟨⟨Z1187,Z5535,Z1187,Z1187⟩,⟨Z2184,(R Z6765 u4 4),Z2184,Z2184⟩,Z3237,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4535,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1225 u56 56),Z5593,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u12 Z2246 12),(R (R Z6842 u4 4) u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3384⟩,⟨⟨(R Z324 u39 39),(R Z4820 u72 72),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1414,(R Z5958 u4 4),Z1414,Z1414⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7207 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3632⟩,⟨⟨(R Z694 u16 16),(R Z5113 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),Z6206,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2754,Z7534,Z2754,Z2754⟩,Z3876⟩,⟨⟨(R u93 Z1077 93),Z5422,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z6546 u116 116),Z1940,Z1940⟩,Z2997,Z4235⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4671,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1311,Z5641,Z1311,Z1311⟩,⟨(R u45 Z2303 45),Z6946,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩,⟨⟨(R u65 Z434 65),(R Z4847 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R Z5994 u4 4),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2497 49),Z7307,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3690⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5147 u78 78),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1654 u128 128),Z6360,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2785,Z7562,Z2785,Z2785⟩,(R Z3998 u72 72)⟩,⟨⟨Z1122,Z5455,Z1122,Z1122⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6624 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3044,Z4352⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4753 u72 72) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,Z5700,Z1350,Z1350⟩,⟨(R u109 Z2328 109),Z6994,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3512⟩,⟨⟨(R u12 Z519 12),(R Z4889 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1495 93),Z6046,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),(R Z7493 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩,⟨⟨Z928,Z5208,Z928,Z928⟩,⟨(R u100 Z1753 100),(R Z6420 u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u120 Z2870 120),(R Z7741 u104 104),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R Z4132 u78 78)⟩,⟨⟨Z1147,Z5502,Z1147,Z1147⟩,⟨Z2151,(R Z6736 u4 4),Z2151,Z2151⟩,(R u109 (R u93 Z3150 93) 109),Z4422⟩⟩,⟨⟨⟨Z247,(R Z4778 u72 72),Z247,Z247⟩,⟨Z1385,Z5801,Z1385,Z1385⟩,⟨(R u109 Z2361 109),Z7090,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3572⟩,⟨⟨(R u12 Z568 12),(R Z5089 u78 78),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1528 93),Z6130,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2589 49),(R Z7514 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3818⟩,⟨⟨(R u20 Z993 20),Z5246,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6480,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,Z2964,(R Z4182 u78 78)⟩,⟨⟨Z1196,Z5541,Z1196,Z1196⟩,⟨Z2197,(R Z6777 u4 4),Z2197,Z2197⟩,(R Z3261 u128 128),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 Z1242 120),Z5606,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2269,Z6887,Z2269,Z2269⟩,Z3393⟩,⟨⟨(R u103 Z346 103),(R Z4826 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5976 u4 4),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u64 Z2441 64),Z7213,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3639⟩,⟨⟨(R Z745 u16 16),(R Z5121 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),Z6238,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2763 120),(R (R Z7540 u104 104) u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3880⟩,⟨⟨Z1095,Z5429,Z1095,Z1095⟩,⟨Z1948,Z6554,Z1948,Z1948⟩,Z3018,Z4251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z5652,Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z6950,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩,⟨⟨(R u12 Z475 12),(R Z4853 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1478 29),(R Z6001 u4 4),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2508 113),(R Z7312 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2815 120),(R Z7572 u116 116),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1132,Z5463,Z1132,Z1132⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),(R Z6660 u116 116),(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,(R u124 Z3088 124),Z4367⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4757 u72 72) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z5723,Z1355,Z1355⟩,⟨(R u45 Z2332 45),Z7041,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3531⟩,⟨⟨Z538,(R Z4897 u72 72),Z538,Z538⟩,⟨(R u93 Z1499 93),Z6062,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),Z7498,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨(R Z933 u84 84),Z5217,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6432,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R Z7798 u104 104),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩,(R Z4143 u78 78)⟩,⟨⟨Z1158,Z5514,Z1158,Z1158⟩,⟨Z2159,(R Z6743 u4 4),Z2159,Z2159⟩,Z3183,Z4442⟩⟩,⟨⟨⟨Z267,(R Z4799 u72 72),Z267,Z267⟩,⟨Z1394,Z5809,Z1394,Z1394⟩,⟨(R u45 Z2385 45),Z7096,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3578⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z5095 u78 78),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1535 93),Z6150,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2614 113),Z7518,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩,⟨⟨(R u20 Z1000 20),Z5279,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1894 u39 39),(R Z6504 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u124 Z2973 124),Z4194⟩,⟨⟨Z1200,Z5557,Z1200,Z1200⟩,⟨Z2210,(R (R Z6798 u4 4) u104 104),Z2210,Z2210⟩,(R u64 Z3280 64),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1278,Z5620,Z1278,Z1278⟩,⟨(R u124 Z2274 124),Z6903,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3427⟩,⟨⟨Z363,(R Z4833 u72 72),Z363,Z363⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5982 u4 4),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7225,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3647⟩,⟨⟨(R u80 Z757 80),(R Z5129 u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),Z6266,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2772 120),(R Z7546 u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3884⟩,⟨⟨Z1111,Z5436,Z1111,Z1111⟩,⟨(R Z1972 u104 104),Z6573,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u124 Z3028 124),Z4326⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,Z5673,Z1329,Z1329⟩,⟨(R u109 Z2319 109),Z6955,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3465⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4870 u72 72),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),(R Z6012 u4 4),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z7316,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u36 36),Z6382,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7620 u116 116),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,(R Z4031 u72 72)⟩,⟨⟨Z1137,Z5479,Z1137,Z1137⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6717 u4 4),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R (R u124 Z3101 124) u128 128),Z4386⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4763 u72 72) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1359,Z5737,Z1359,Z1359⟩,⟨(R u45 Z2336 45),Z7082,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3539⟩,⟨⟨Z556,(R Z5060 u78 78),Z556,Z556⟩,⟨(R u29 Z1504 29),Z6073,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),(R Z7504 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩,⟨⟨Z962,Z5229,Z962,Z962⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6456,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u49 Z2902 49),(R Z4156 u78 78)⟩,⟨⟨Z1173,Z5526,Z1173,Z1173⟩,⟨Z2175,(R Z6751 u4 4),Z2175,Z2175⟩,(R Z3208 u128 128),Z4451⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R Z4804 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1406,Z5845,Z1406,Z1406⟩,⟨(R u45 Z2398 45),Z7176,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3593⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z5101 u78 78),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1556 29),Z6180,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2626 u116 116),Z7524,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3854⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z5293,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6522,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z2983 124),Z4206⟩,⟨⟨Z1204,Z5571,Z1204,Z1204⟩,⟨Z2215,(R (R Z6812 u4 4) u116 116),Z2215,Z2215⟩,Z3319,Z4511⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21601 ok21601)
