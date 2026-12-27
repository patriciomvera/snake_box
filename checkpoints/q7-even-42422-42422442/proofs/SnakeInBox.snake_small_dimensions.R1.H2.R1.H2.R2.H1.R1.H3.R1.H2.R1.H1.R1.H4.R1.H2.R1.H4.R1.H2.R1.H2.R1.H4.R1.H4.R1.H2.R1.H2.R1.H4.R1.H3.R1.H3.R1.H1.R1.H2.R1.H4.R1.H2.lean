import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s22971 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1135017065582231619) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 131955086458956) (lf 15772016811) (lf 15772016811)) (node (lf 12396716465226405969936) (lf 6789077436038792790028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7584194665)) (node (node (lf 42334217707533) (lf 139647641436176) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 738675560435449868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007709) (lf 6789149506826970382372) (lf 1007709) (lf 1007709)) (lf 68727329366077)) (node (node (lf 5704491029) (lf 123155906297886) (lf 5704491029) (lf 5704491029)) (node (lf 1548461) (lf 828753601303609382) (lf 1548461) (lf 1548461)) (lf 876647) (lf 3506491)) (node (node (lf 10551960982613777399822) (lf 9372080992216517935150) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333810761) (lf 7231754255613330292744) (lf 57730333810761) (lf 57730333810761)) (lf 16040943787) (lf 3416479))) (node (node (node (lf 4630585349) (lf 16107044931) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 9371954913417183887446) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632852) (lf 666610815545278478) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577896691)) (node (node (lf 6346382602072256233604) (lf 8264952078723155656732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669491) (lf 1071941932861472780) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 8707908128071660404772) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 2080563219) (lf 8265042159511796252716) (lf 2080563219) (lf 2080563219)) (node (lf 1564855) (lf 1130511270958104632) (lf 1564855) (lf 1564855)) (lf 7315726437) (lf 3375445)) (node (node (lf 1368227) (lf 123157382692916) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 666607517010395144) (lf 1663051) (lf 1663051)) (lf 130307900154029) (lf 1080953530431176720))) (node (node (node (lf 2617368583) (lf 86871082516496) (lf 2617368583) (lf 2617368583)) (node (lf 385069) (lf 698134917183275016) (lf 385069) (lf 385069)) (node (lf 1761367) (lf 7969822183543728963604) (lf 1761367) (lf 1761367)) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 8855446047466539712540) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 882790749048438804) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 8707908145663846449220) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 963870386419851398) (lf 9372026947921477763116) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1613893) (lf 1107993270875504708) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3375457)) (node (node (lf 100617059360903) (lf 116560447045686) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344237589254090412032012) (lf 9002749773083725561864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9298240007367613317292) (lf 1134992876326379548))) (node (node (node (lf 110510650499205) (lf 109960827043856) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308953267) (lf 85221278613512) (lf 16308953267) (lf 16308953267)) (node (lf 5973401685) (lf 7969732112650693017622) (lf 5973401685) (lf 5973401685)) (lf 140204310192311)) (node (node (lf 5435957261) (lf 95668115193886) (lf 5435957261) (lf 5435957261)) (node (lf 2056383) (lf 1044920335768289302) (lf 2056383) (lf 2056383)) (lf 15101321431) (lf 3473695)) (node (node (lf 253979) (lf 7896125293534955274286) (lf 253979) (lf 253979)) (node (lf 1026937276964839556) (lf 1071975468972752984) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2023655) (lf 3211631)) (node (node (lf 7046750217) (lf 117661166649416) (lf 7046750217) (lf 7046750217)) (node (lf 1958091) (lf 972852292208951304) (lf 1958091) (lf 1958091)) (lf 16040943791) (lf 963865983540813870)))) (node (node (node (node (lf 1106053) (lf 13690830915) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 139651667968076) (lf 7315234853) (lf 7315234853)) (node (lf 16309199059) (lf 828739302619283468) (lf 16309199059) (lf 16309199059)) (lf 7584161873)) (node (node (lf 95117487743115) (lf 6420241642551826022428) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857884217955877012) (lf 828747552983023628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 8707610890496253411364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548161054572732)) (node (node (lf 117108525670547) (lf 138549069316126) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058205) (lf 137999850012710) (lf 12685058205) (lf 12685058205)) (lf 1892581) (lf 3195205)) (node (node (lf 1302685) (lf 7822338320538517733428) (lf 1302685) (lf 1302685)) (node (lf 12101460473106039078920) (lf 8707493781512778776584) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (node (lf 3154436111) (lf 9372081014206750490710) (lf 3154436111) (lf 3154436111)) (node (lf 119311307530437) (lf 6125057700878335901710) (lf 119311307530437) (lf 119311307530437)) (lf 16577880243)) (node (node (lf 7527046286980976582788) (lf 100066027552796) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135802102669479) (lf 828747553117241358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 8781478932684030279718) (lf 1810525) (lf 1810525)) (lf 8389533793)) (node (node (lf 47832447049751) (lf 8265060173910305767468) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 1071957876786708536) (lf 12819292335) (lf 12819292335)) (lf 7315693637) (lf 3539285)) (node (node (lf 3557138469) (lf 138550545711156) (lf 3557138469) (lf 3557138469)) (node (lf 1663115) (lf 675614716265152520) (lf 1663115) (lf 1663115)) (lf 139104396091597) (lf 9664225296))) (node (node (node (lf 1122439) (lf 7527046280379342618640) (lf 1122439) (lf 1122439)) (node (lf 925743) (lf 698139315229851656) (lf 925743) (lf 925743)) (node (lf 103367511432038939215151126) (lf 8707745989688981749780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135041812513849524)) (node (node (lf 11745222791) (lf 131951865233436) (lf 11745222791) (lf 11745222791)) (node (lf 516147) (lf 1062934734143586324) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 1062977062656868432) (lf 16980353237) (lf 16980353237)) (lf 3375385)) (node (node (lf 3825393673) (lf 8855247898978539700270) (lf 3825393673) (lf 3825393673)) (node (lf 97926681079912863791333380) (lf 127553751547984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944167) (lf 3195235)) (node (node (lf 1035923583015338118) (lf 8855446061760190873654) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 7969741112153366380552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13503584177088541540398) (lf 1134993975838007326))) (node (node (node (lf 109960827576454) (lf 112159850332176) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412517) (lf 1130531058946473992) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 7969822184643240591382) (lf 5973385289) (lf 5973385289)) (lf 1112522164304265398)) (node (node (lf 9731956877) (lf 7527091324072197799966) (lf 9731956877) (lf 9731956877)) (node (lf 1400987) (lf 1107970730551590934) (lf 1400987) (lf 1400987)) (lf 17114587351) (lf 3227943)) (node (node (lf 1269899) (lf 8265096203806836424750) (lf 1269899) (lf 1269899)) (node (lf 15503909065) (lf 1071984265065775208) (lf 15503909065) (lf 15503909065)) (lf 7584161865) (lf 3482023)) (node (node (lf 3825508361) (lf 9372026963314640552008) (lf 3825508361) (lf 3825508361)) (node (lf 1958031) (lf 1098953083654373384) (lf 1958031) (lf 1958031)) (lf 17114718383) (lf 1135002774548742190)))) (node (node (node (node (lf 1138823) (lf 1135023662652096579) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 117661971955796) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309182611) (lf 972854491232206860) (lf 16309182611) (lf 16309182611)) (lf 132507192107241)) (node (node (lf 95117487743109) (lf 8855211860285916020764) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772698647) (lf 137998105182220) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 882795692287361060) (lf 2056413) (lf 2056413)) (lf 8523800687)) (node (node (lf 117110136348821) (lf 8264925065921484406828) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 1130531060959739942) (lf 16980091037) (lf 16980091037)) (lf 1925351) (lf 3408201)) (node (node (lf 1843357) (lf 8265096207105371308084) (lf 1843357) (lf 1843357)) (node (lf 13490495625) (lf 6051171642093026263048) (lf 13490495625) (lf 13490495625)) (lf 110016824881924623630630956) (lf 774698305241579536))) (node (node (node (lf 10000375941) (lf 5829873768000938803216) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 138553498501216) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007239381) (lf 1044913185855504398) (lf 134705007239381) (lf 134705007239381)) (lf 68727329169461)) (node (node (lf 9961448974183116652550) (lf 8265060165114212745244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925158) (lf 1071941932995690510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 8707908129171172032550) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 118209782145171) (lf 8265105209906579554348) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 1130522266879852612) (lf 17114325167) (lf 17114325167)) (lf 15906709733) (lf 3473751)) (node (node (lf 125906229436549) (lf 8265042165009354391606) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710789) (lf 9076473698983914684424) (lf 59928551710789) (lf 59928551710789)) (lf 139104127590573) (lf 774708756574732316))) (node (node (node (lf 11208417415) (lf 9371720687753653223440) (lf 11208417415) (lf 11208417415)) (node (lf 7583670289) (lf 738675560167014408) (lf 7583670289) (lf 7583670289)) (node (lf 14967054551) (lf 1062930883168305172) (lf 14967054551) (lf 14967054551)) (lf 69826975031351)) (node (node (lf 9346855575561) (lf 7822194193255813709854) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564861) (lf 1107970730417373204) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9076861061328427384936) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 5972860937) (lf 8855256906177794457646) (lf 5972860937) (lf 5972860937)) (node (lf 125907840344261) (lf 130852286480464) (lf 125907840344261) (lf 125907840344261)) (lf 7986798631) (lf 3260777)) (node (node (lf 3825524773) (lf 131953610063926) (lf 3825524773) (lf 3825524773)) (node (lf 121509793800333) (lf 828737103596027912) (lf 121509793800333) (lf 121509793800333)) (lf 140203907735783) (lf 900814488306475052))) (node (node (node (lf 11476770955) (lf 117657408552976) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 1130534357481406472) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 8707745990788493377558) (lf 123709622509769) (lf 123709622509769)) (lf 1040507)) (node (node (lf 1204243) (lf 109961766567966) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 882795697320525860) (lf 1548349) (lf 1548349)) (lf 17114587295) (lf 3506485)) (node (node (lf 10478164998020038606868) (lf 117659421818926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 126458200129670) (lf 1130537662727225452) (lf 126458200129670) (lf 126458200129670)) (lf 1080992019110461640) (lf 3228023)) (node (node (lf 860217) (lf 8265096220299510841420) (lf 860217) (lf 860217)) (node (lf 44535388905489) (lf 9003056017858387312648) (lf 44535388905489) (lf 44535388905489)) (lf 62129856946257) (lf 918833285130903604)))) (node (node (node (node (lf 1335435) (lf 1135024762163740739) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 8560262104693537964044) (lf 48933972254741) (lf 48933972254741)) (lf 16175186156)) (node (node (lf 95118293049477) (lf 8264925057125391384604) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104703966975552176150) (lf 1044920335097200652) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056415) (lf 1071946878650286116) (lf 2056415) (lf 2056415)) (lf 1148555360443678942)) (node (node (lf 954862087519248530) (lf 8855247897879028072492) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341879) (lf 1130534359494672422) (lf 8523341879) (lf 8523341879)) (lf 1925283) (lf 3440973)) (node (node (lf 319523) (lf 8265105214304626065460) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 5534689829625983565832) (lf 128107668906181) (lf 128107668906181)) (lf 132507057873101) (lf 900799095143686160))) (node (node (node (lf 13221666949) (lf 8264843985735028801552) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 139654083887216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406084) (lf 7969669061156398088212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664576181)) (node (node (lf 9731956875) (lf 116558702215196) (lf 9731956875) (lf 9731956875)) (node (lf 3825655861) (lf 738675560972320788) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 1044942872669454404) (lf 8389369933) (lf 8389369933)) (lf 3178765)) (node (node (lf 819742003734659206) (lf 9298167914032467279916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752224440) (lf 1130533261996294212) (lf 12752224440) (lf 12752224440)) (lf 16443613413) (lf 3391835)) (node (node (lf 1026919682161262724) (lf 7896125297933001785398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162573) (lf 738665111048454152) (lf 59928820162573) (lf 59928820162573)) (lf 9298240007368016167084) (lf 918820090991370268))) (node (node (node (lf 139273) (lf 98965710602256) (lf 139273) (lf 139273)) (node (lf 12282405043) (lf 828747552714588168) (lf 12282405043) (lf 12282405043)) (node (lf 16577650839) (lf 9076770943156391444500) (lf 16577650839) (lf 16577650839)) (lf 140204310421687)) (node (node (lf 44531361898505) (lf 94568603549726) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056381) (lf 85222218137622) (lf 2056381) (lf 2056381)) (lf 6510338079) (lf 3522845)) (node (node (lf 1261056277933637652) (lf 8265042160611307880494) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1026937276964864197) (lf 138005219033168) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15638257831) (lf 3244397)) (node (node (lf 319497) (lf 7822338331533634011208) (lf 319497) (lf 319497)) (node (lf 1062962225558880396) (lf 7969876220142187741192) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203907735727) (lf 11544059948))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 1130538755527983112) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 8707836062781040951318) (lf 123159866687688) (lf 123159866687688)) (lf 2056427)) (node (node (lf 14161436819) (lf 116558836432926) (lf 14161436819) (lf 14161436819)) (node (lf 4094009373) (lf 1062939682415673380) (lf 4094009373) (lf 4094009373)) (lf 12986944728738600517712) (lf 3506487)) (node (node (lf 1302559) (lf 9371954891426951331886) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 5239505895649074839560) (lf 44535120437257) (lf 44535120437257)) (lf 131957033566408) (lf 3449251)) (node (node (lf 3154485291) (lf 117661435084876) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 7969633027961332547596) (lf 62128917192777) (lf 62128917192777)) (lf 925807) (lf 918844280247222339))))) (node (node (node (node (node (lf 90119) (lf 1144024264971190339) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 9298239989218691383372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 7969669056758351577100) (lf 1728595) (lf 1728595)) (lf 7584194641)) (node (node (lf 42333143932933) (lf 9372080975723843518480) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857885867424759972) (lf 1130493675819008012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 747687703466000420) (lf 778323) (lf 778323)) (lf 114852565098911132447113276)) (node (node (lf 5704687637) (lf 9298167906335885885470) (lf 5704687637) (lf 5704687637)) (node (lf 1548445) (lf 882796796832153638) (lf 1548445) (lf 1548445)) (lf 942183) (lf 3350935)) (node (node (lf 10671546511) (lf 8264961099116549947444) (lf 10671546511) (lf 10671546511)) (node (lf 48933703852041) (lf 630578719991365640) (lf 48933703852041) (lf 48933703852041)) (lf 9224444023324234301610) (lf 3506557))) (node (node (node (lf 4630618117) (lf 1135039055815114819) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 131955757547606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974708232082422267924) (lf 6124994650483552600078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16443662547)) (node (node (lf 7526974222789667537028) (lf 98966515908636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091751) (lf 1130537656284774412) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056395) (lf 8781695104366632828964) (lf 2056395) (lf 2056395)) (lf 8523849841)) (node (node (lf 3691241495) (lf 109962706092076) (lf 3691241495) (lf 3691241495)) (node (lf 1564847) (lf 138001057972280) (lf 1564847) (lf 1564847)) (lf 7852597349) (lf 3391829)) (node (node (lf 1400995) (lf 9298167918430513791028) (lf 1400995) (lf 1400995)) (node (lf 1679563) (lf 7969660047360073564168) (lf 1679563) (lf 1679563)) (lf 139104396091621) (lf 1080943082922860560))) (node (node (node (lf 9597689991) (lf 9297870661063897497616) (lf 9597689991) (lf 9597689991)) (node (lf 3154485265) (lf 1130480481410842632) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254295) (lf 9002839851673342902292) (lf 65426915254295) (lf 65426915254295)) (lf 134705544077493)) (node (node (lf 11745222795) (lf 123155772080156) (lf 11745222795) (lf 11745222795)) (node (lf 12416630964) (lf 137998642053140) (lf 12416630964) (lf 12416630964)) (node (lf 16980386013) (lf 9076861041537218084932) (lf 16980386013) (lf 16980386013)) (lf 3326223)) (node (node (lf 1543675913) (lf 138550008840236) (lf 1543675913) (lf 1543675913)) (node (lf 46734412161093) (lf 1130538759554515012) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3408225)) (node (node (lf 127005875364007) (lf 8265105215404137693238) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827885064449117683724) (lf 6789149491433807593480) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1957999) (lf 1144000075715338268))) (node (node (node (lf 79174032212100) (lf 7896125277042280857616) (lf 79174032212100) (lf 79174032212100)) (node (lf 16308920467) (lf 137997836746760) (lf 16308920467) (lf 16308920467)) (node (lf 6510288983) (lf 6789149499130388987926) (lf 6510288983) (lf 6510288983)) (lf 135805189939383)) (node (node (lf 5435957257) (lf 8264952079822667284510) (lf 5435957257) (lf 5435957257)) (node (lf 1466539) (lf 1130531059885998102) (lf 1466539) (lf 1466539)) (lf 1843423) (lf 3490079)) (node (node (lf 1286299) (lf 8265060175009817395246) (lf 1286299) (lf 1286299)) (node (lf 1761481) (lf 1130534362850115672) (lf 1761481) (lf 1761481)) (lf 16577781927) (lf 3244399)) (node (node (lf 466981) (lf 123158724870216) (lf 466981) (lf 466981)) (node (lf 1663119) (lf 1044909887320621064) (lf 1663119) (lf 1663119)) (lf 17114718439) (lf 1080959579020197934)))) (node (node (node (node (lf 1138821) (lf 1135019264605519939) (lf 1138821) (lf 1138821)) (node (lf 7315234829) (lf 9372081008709192351820) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 882782498147827724) (lf 14295916691) (lf 14295916691)) (lf 925801)) (node (node (lf 112709673787531) (lf 7527046286976412385308) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424645268) (lf 882790748511567884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 9002758795676143108132) (lf 1827037) (lf 1827037)) (lf 1139548160517701820)) (node (node (lf 117110136283283) (lf 139648580960286) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091061) (lf 972868789379727398) (lf 16980091061) (lf 16980091061)) (lf 1925349) (lf 3227973)) (node (node (lf 1302673) (lf 8265060178308352278580) (lf 1302673) (lf 1302673)) (node (lf 99135754527527676485861384) (lf 9002641686692668473352) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (node (lf 134704738771155) (lf 738668409583337486) (lf 134704738771155) (lf 134704738771155)) (lf 16309182643)) (node (node (lf 1171471) (lf 8855337961075482624028) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 85221681266702) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 972868784883367974) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 8855355984270085161004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292319) (lf 107762542051396) (lf 12819292319) (lf 12819292319)) (lf 7315693605) (lf 3359063)) (node (node (lf 88255274414894044026257412) (lf 139650057355316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 7969669054559328321544) (lf 1679437) (lf 1679437)) (lf 139104396091565) (lf 1134986279256612880))) (node (node (node (lf 10134610055) (lf 7895981161854204739600) (lf 10134610055) (lf 10134610055)) (node (lf 7583686673) (lf 1130484879457419272) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856315822102) (lf 9002893894868871446548) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1103514964915290292)) (node (node (lf 11745353871) (lf 138548935098396) (lf 11745353871) (lf 11745353871)) (node (lf 1007679) (lf 1071941933398343700) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 1108015258624950352) (lf 14832803997) (lf 14832803997)) (lf 3408153)) (node (node (lf 5972877321) (lf 98967723868206) (lf 5972877321) (lf 5972877321)) (node (lf 97926681115941660810297348) (lf 138004279394384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986815079) (lf 3178857)) (node (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 8560036922513145774088) (lf 130305886871749) (lf 130305886871749)) (lf 140203907735787) (lf 1144001175226966046))) (node (node (node (lf 109960827576452) (lf 9371864802941729341456) (lf 109960827576452) (lf 109960827576452)) (node (lf 93089501971846011145191444) (lf 1062934733338279944) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510288969) (lf 882787995705966614) (lf 6510288969) (lf 6510288969)) (lf 1144050110474928310)) (node (node (lf 9731956873) (lf 8264961087021922041886) (lf 9731956873) (lf 9731956873)) (node (lf 2056363) (lf 747687708499165220) (lf 2056363) (lf 2056363)) (lf 14967038111) (lf 3457325)) (node (node (lf 1286173) (lf 116559910174766) (lf 1286173) (lf 1286173)) (node (lf 14430052487) (lf 1130534363923857512) (lf 14430052487) (lf 14430052487)) (lf 13282160193960349040712) (lf 3195253)) (node (node (lf 7046897701) (lf 138551887888456) (lf 7046897701) (lf 7046897701)) (node (lf 130856783528078) (lf 8560262102494514708488) (lf 130856783528078) (lf 130856783528078)) (lf 9372026984762366017710) (lf 1135002771931029550)))) (node (node (node (node (lf 1204359) (lf 1144030862041055299) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 123159530176596) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089988771796639890) (lf 1044912086343876620) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507124990184)) (node (node (lf 112709673787525) (lf 94568469331996) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508519) (lf 972862741059141644) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 972867685371740196) (lf 1810587) (lf 1810587)) (lf 69826975227999)) (node (node (lf 117110136283269) (lf 95669054717996) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 1062940781927301158) (lf 1564735) (lf 1564735)) (lf 1990887) (lf 3457353)) (node (node (lf 1843345) (lf 8855392017465150701620) (lf 1843345) (lf 1843345)) (node (lf 15638143177) (lf 6124958618387998687240) (lf 15638143177) (lf 15638143177)) (lf 110016382146554406048989228) (lf 810727102260609040))) (node (node (node (lf 11074117765) (lf 6420169578360718196752) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 139653010145376) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237781) (lf 9076861011850404134926) (lf 121510599237781) (lf 121510599237781)) (lf 13724936101522781798484)) (node (node (lf 9961448981879765196810) (lf 112160655638556) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9076653869361651925142) (lf 1130534357884059662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 9076861025044543668262) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 100615985488007) (lf 117659287601196) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 1044942876092203076) (lf 17114325151) (lf 17114325151)) (lf 16443580645) (lf 3490135)) (node (node (lf 810742502000967812) (lf 8855337975369133785142) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 6125057697579801018376) (lf 42336231399437) (lf 42336231399437)) (lf 130307497500845) (lf 783715955829489692))) (node (node (node (lf 1237127) (lf 8855220860888101011472) (lf 1237127) (lf 1237127)) (node (lf 925713) (lf 1130493675550572552) (lf 925713) (lf 925713)) (node (lf 16577667287) (lf 1098959680724140052) (lf 16577667287) (lf 16577667287)) (lf 13798732086116386390070)) (node (node (lf 1140973581) (lf 7895981169550786134046) (lf 1140973581) (lf 1140973581)) (node (lf 1548467) (lf 738675561106538518) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 9076897092324469669996) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 5973155861) (lf 100067235512366) (lf 5973155861) (lf 5973155861)) (node (lf 125908377215173) (lf 138004682096720) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 3342697)) (node (node (lf 2617548809) (lf 138550679928886) (lf 2617548809) (lf 2617548809)) (node (lf 130305886822541) (lf 7969822176946659196936) (lf 130305886822541) (lf 130305886822541)) (lf 16175194343) (lf 918828892922937388))) (node (node (node (lf 13624254603) (lf 9371909838938003128336) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 1098963530357309448) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622493385) (lf 972859988790345750) (lf 123709622493385) (lf 123709622493385)) (lf 2072827)) (node (node (lf 1543675923) (lf 7896125284738862252062) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 972867689868099620) (lf 4094074925) (lf 4094074925)) (lf 1843297) (lf 3359031)) (node (node (lf 10478164998020038606860) (lf 8855446057362144362542) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1646665) (lf 1108015261108060268) (lf 1646665) (lf 1646665)) (lf 131957033582820) (lf 3252619)) (node (node (lf 860169) (lf 8855392030659290234956) (lf 860169) (lf 860169)) (node (lf 62128917192781) (lf 8781713103371979554824) (lf 62128917192781) (lf 62128917192781)) (lf 7584211053) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 1144031961552699459) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 8855446079352376918102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 8781623033578455236620) (lf 64327135043605) (lf 64327135043605)) (lf 16175186152)) (node (node (lf 112710479093893) (lf 95667980976156) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 1130531059214909452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826971) (lf 1098968476817162276) (lf 1826971) (lf 1826971)) (lf 1148555360443678910)) (node (node (lf 954862087049461892) (lf 98967589650476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228243487) (lf 1098969578946330662) (lf 4228243487) (lf 4228243487)) (lf 1990819) (lf 3457357)) (node (node (lf 352291) (lf 8855401024664405458996) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 6051198663690790535176) (lf 119310502109321) (lf 119310502109321)) (lf 132507057873069) (lf 918813493921603600))) (node (node (node (lf 13221798021) (lf 8855139796094808195088) (lf 13221798021) (lf 13221798021)) (node (lf 1071952929991475342) (lf 9372081028500401651824) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117540287063797563540) (lf 6789140490831622602772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134706483601589)) (node (node (lf 96216999387271) (lf 9371900838335818137628) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 747682760227078164) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 1062957271447371844) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 963857191810515078) (lf 9371954890327439704108) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 565315) (lf 1071964473856475204) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3490139)) (node (node (lf 1368103) (lf 8265060179407863906358) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 7969732104954111623176) (lf 59929625468997) (lf 59929625468997)) (lf 8855504637150434525356) (lf 954848888547205148))) (node (node (node (lf 4899086345) (lf 100065222246416) (lf 4899086345) (lf 4899086345)) (node (lf 12148170899) (lf 1130504670667014152) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8707908119275567382548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805995245751)) (node (node (lf 5435957263) (lf 7895990176750040891422) (lf 5435957263) (lf 5435957263)) (node (lf 1564851) (lf 137998776270870) (lf 1564851) (lf 1564851)) (lf 8523604055) (lf 3359007)) (node (node (lf 1261056277933637640) (lf 8855337970971087274030) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 954875284611965060) (lf 1130531064315183192) (lf 954875284611965060) (lf 954875284611965060)) (lf 16577847527) (lf 3309933)) (node (node (lf 860199) (lf 8855355999663247949896) (lf 860199) (lf 860199)) (node (lf 1062970472097464460) (lf 8560172030501967134728) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194287) (lf 11543273516))) (node (node (node (lf 1155085) (lf 9298239956233342550032) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 698136016963354636) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866671304) (lf 9076770944255903072278) (lf 123159866671304) (lf 123159866671304)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 117658348077086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 1130533259848810532) (lf 8389107757) (lf 8389107757)) (lf 15101321433) (lf 3359035)) (node (node (lf 10551816850382935736334) (lf 131953073193006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57730333745221) (lf 5460866824533992112136) (lf 57730333745221) (lf 57730333745221)) (lf 7449976939) (lf 3187075)) (node (node (lf 11745468587) (lf 123158993305676) (lf 11745468587) (lf 11745468587)) (node (lf 53331750363153) (lf 5534689831825006821388) (lf 53331750363153) (lf 53331750363153)) (lf 7584211025) (lf 954873077803057219))))) (node (node (node (node (node (lf 286731) (lf 954875276826345539) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 9372026965513663807564) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 738667310071709708) (lf 5839167571) (lf 5839167571)) (lf 925805)) (node (node (lf 42334217805837) (lf 8264852999531353325596) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 747682759690207244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 7969741127546529169444) (lf 778315) (lf 778315)) (lf 1139548161054703836)) (node (node (lf 46731190509573) (lf 9371954882630858309662) (lf 46731190509573) (lf 46731190509573)) (node (lf 2072765) (lf 1130511269750145062) (lf 2072765) (lf 2072765)) (lf 942115) (lf 3547567)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 7969624018563054534664) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 3539325))) (node (node (node (lf 4630683653) (lf 1144046255204073539) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 138552827412566) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726246480931749908) (lf 8781325797102559870990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443662515)) (node (node (lf 7527046286980976582794) (lf 9371756723147742019612) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802505339063) (lf 747682759824424974) (lf 135802505339063) (lf 135802505339063)) (node (lf 1663131) (lf 9076861023945032040484) (lf 1663131) (lf 1663131)) (lf 8523849825)) (node (node (lf 5838725143) (lf 7822338316140471222316) (lf 5838725143) (lf 5838725143)) (node (lf 1564831) (lf 1044936279022436408) (lf 1564831) (lf 1564831)) (lf 7047258181) (lf 3424597)) (node (node (lf 1466531) (lf 9371954894725486215220) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 6789077433839769534472) (lf 15772262603) (lf 15772262603)) (lf 132507057823949) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 9371657637358869921808) (lf 10134560903) (lf 10134560903)) (node (lf 7583686701) (lf 698136016694919176) (lf 7583686701) (lf 7583686701)) (node (lf 12618104422856315822162) (lf 882786896194338836) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1135041812513980628)) (node (node (lf 96217938911367) (lf 9298167905236374257692) (lf 96217938911367) (lf 96217938911367)) (node (lf 516157) (lf 1044920335634071572) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 1044953867785797712) (lf 15101304989) (lf 15101304989)) (lf 3457297)) (node (node (lf 3825393685) (lf 139649520484396) (lf 3825393685) (lf 3825393685)) (node (lf 97926681115943860034904130) (lf 118757658394704) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9003074085041038983332) (lf 3440993)) (node (node (lf 127005338427527) (lf 8855401025763917086774) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344827939109294114947084) (lf 7231871349203642138632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503521126143666995246) (lf 900806791725080606))) (node (node (node (lf 900799099506311300) (lf 8265060158517142978576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 972862740790706184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401673) (lf 8781397859094644441110) (lf 5973401673) (lf 5973401673)) (lf 1144050111280365782)) (node (node (lf 10035389073414974177288) (lf 98966650126366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466523) (lf 1062934734277804054) (lf 1466523) (lf 1466523)) (lf 17114603743) (lf 3522847)) (node (node (lf 1302683) (lf 8855355985369596788782) (lf 1302683) (lf 1302683)) (node (lf 1892553) (lf 1062977065811017832) (lf 1892553) (lf 1892553)) (lf 1892519) (lf 3285391)) (node (node (lf 303113) (lf 9371954905720602493000) (lf 303113) (lf 303113)) (node (lf 16040681615) (lf 1062924286098538504) (lf 16040681615) (lf 16040681615)) (lf 140203773452463) (lf 1080959575597277230)))) (node (node (node (node (lf 1204357) (lf 1144026463994478659) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 8265105231896812109908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309215443) (lf 7969876222341210996748) (lf 16309215443) (lf 16309215443)) (lf 7584161873)) (node (node (lf 95118293049483) (lf 7895981168451274506268) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 1130511268005314572) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 828752496758816804) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700)) (node (node (lf 99516339626117) (lf 6715398563727063498796) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 1130522264866586662) (lf 12684992669) (lf 12684992669)) (lf 1990885) (lf 3293509)) (node (node (lf 1843359) (lf 8855355988668131672116) (lf 1843359) (lf 1843359)) (node (lf 14564270277) (lf 5460875831733246869512) (lf 14564270277) (lf 14564270277)) (lf 62129722466349) (lf 702640711203520528))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (node (lf 7449468943) (lf 9298240000213807661152) (lf 7449468943) (lf 7449468943)) (node (lf 119311307530389) (lf 6789149494732342476814) (lf 119311307530389) (lf 119311307530389)) (lf 9224480056519836713138)) (node (node (lf 25840603766799) (lf 109961632350236) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968320663) (lf 1130522263255973902) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1044926379995037734) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 100615985488019) (lf 112161729380396) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325175) (lf 138001863278660) (lf 17114325175) (lf 17114325175)) (lf 7852564549) (lf 3408215)) (node (node (lf 99517413499013) (lf 9372080995515052818484) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 8559964864919107715080) (lf 44535388921925) (lf 44535388921925)) (lf 132507057627309) (lf 1143993478645571600))) (node (node (node (lf 11208351879) (lf 8855211853688846254096) (lf 11208351879) (lf 11208351879)) (node (lf 368657) (lf 698140414741495816) (lf 368657) (lf 368657)) (node (lf 12618104422856248672278) (lf 972858889278717972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1135041811574325428)) (node (node (lf 6420178585566483398790) (lf 139648446742556) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 417835) (lf 1098963531162615828) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 8707908156658962727000) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 5973155863) (lf 7527091332868290822190) (lf 5973155863) (lf 5973155863)) (node (lf 97926681115943859833552900) (lf 129752774836304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274535) (lf 3211625)) (node (node (lf 8486322024707295297670) (lf 9298167919530025418806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 8707610875103090622472) (lf 112713566560397) (lf 112713566560397)) (lf 16175194347) (lf 783720904101576748))) (node (node (node (lf 1006739467) (lf 8855391997673941401616) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 1130533257969762312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509781) (lf 7969876227838769135638) (lf 123709622509781) (lf 123709622509781)) (lf 2056315)) (node (node (lf 9731940489) (lf 100066161770526) (lf 9731940489) (lf 9731940489)) (node (lf 2056347) (lf 1130494776941264932) (lf 2056347) (lf 2056347)) (lf 2089183) (lf 3375413)) (node (node (lf 10478020865789331144716) (lf 9371900848231422787630) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1892567) (lf 1130537662458789992) (lf 1892567) (lf 1892567)) (lf 132506789404873) (lf 3309941)) (node (node (lf 7046733833) (lf 139651399532616) (lf 7046733833) (lf 7046733833)) (node (lf 53331750395977) (lf 8707836055084459556872) (lf 53331750395977) (lf 53331750395977)) (lf 1974385) (lf 1144009973803499566)))) (node (node (node (node (lf 1335431) (lf 1080981565829988419) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 131955623329876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1062926485121794060) (lf 1744981) (lf 1744981)) (lf 132507124990184)) (node (node (lf 112710479126669) (lf 9371720694350722990108) (lf 112710479126669) (lf 112710479126669)) (node (lf 93694038668630720082395158) (lf 972854493581082636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 1044925280483409956) (lf 1827027) (lf 1827027)) (lf 69826975227967)) (node (node (lf 810733704834072708) (lf 7527082324569524437036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309039) (lf 1130533259983028262) (lf 4228309039) (lf 4228309039)) (lf 1892515) (lf 3375437)) (node (node (lf 123155906789520) (lf 116560312827956) (lf 123155906789520) (lf 123155906789520)) (node (lf 14564270217) (lf 639585919246123016) (lf 14564270217) (lf 14564270217)) (lf 110016824881924623227781164) (lf 819734301515366416))) (node (node (node (lf 13221601413) (lf 6641530507245635469328) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 9372081019704308629600) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771141) (lf 6789077440436839301140) (lf 134704738771141) (lf 134704738771141)) (lf 13724904574675183108148)) (node (node (lf 9961448981879765196806) (lf 8265096193911231774748) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9076653868811560468630) (lf 1130537656418992142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 9076861034940148318264) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 118208171532423) (lf 8855446056262632734764) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564857) (lf 1130531062973005892) (lf 1564857) (lf 1564857)) (lf 15638241477) (lf 3539287)) (node (node (lf 1026919682631049378) (lf 109963377180726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928820162629) (lf 6789140484234552836104) (lf 59928820162629) (lf 59928820162629)) (lf 139104127393965) (lf 783712101566103580))) (node (node (node (lf 1368199) (lf 95667175669776) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 747682759421771784) (lf 1466419) (lf 1466419)) (node (lf 14564384919) (lf 8707836061681529323540) (lf 14564384919) (lf 14564384919)) (lf 13798700558169410289718)) (node (node (lf 44531361898509) (lf 8264916051025648255006) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548459) (lf 882790749182656534) (lf 1548459) (lf 1548459)) (lf 6510338135) (lf 3473693)) (node (node (lf 5973155849) (lf 9371765740242601426990) (lf 5973155849) (lf 5973155849)) (node (lf 125908377247941) (lf 138005084799056) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 3178861)) (node (node (lf 7046750245) (lf 139650191573046) (lf 7046750245) (lf 7046750245)) (node (lf 1062970472097464516) (lf 8560117987306438590472) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192058031) (lf 918828887084392492))) (node (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 1130537656016338952) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687700) (lf 1044917583902015510) (lf 123159866687700) (lf 123159866687700)) (lf 2089211)) (node (node (lf 10134659219) (lf 8265060166213724373022) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 1044925283906158628) (lf 4094074909) (lf 4094074909)) (lf 6510321745) (lf 3408183)) (node (node (lf 10537312397) (lf 123156980039726) (lf 10537312397) (lf 10537312397)) (node (lf 48933703852101) (lf 1130538762238869612) (lf 48933703852101) (lf 48933703852101)) (lf 128108541542600) (lf 3277175)) (node (node (lf 7046897673) (lf 116561923440716) (lf 7046897673) (lf 7046897673)) (node (lf 53331750395921) (lf 9076861008551869251592) (lf 53331750395921) (lf 53331750395921)) (lf 7584211049) (lf 12080144436)))) (node (node (node (node (lf 729663413244969092) (lf 15033720928) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1062952877763674276) (lf 123159664394326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632900) (lf 9076770938758344933388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175169768)) (node (node (lf 112711552835717) (lf 9371729701549977747484) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 1062934733606715404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 1107975676206120996) (lf 1728715) (lf 1728715)) (lf 1148555360443547838)) (node (node (lf 954862087519248516) (lf 9371756731943835041836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523341871) (lf 1130537658029604902) (lf 8523341871) (lf 8523341871)) (lf 1089999768121016482) (lf 3539277)) (node (node (lf 417827) (lf 117659824472116) (lf 417827) (lf 417827)) (node (lf 128107668906121) (lf 6124985639985762959368) (lf 128107668906121) (lf 128107668906121)) (lf 139104127639757) (lf 954842291477438480))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 139654889193596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406036) (lf 738671708118220820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461525)) (node (node (lf 9731956871) (lf 8855401011470265925660) (lf 9731956871) (lf 9731956871)) (node (lf 466999) (lf 1130494775867523092) (lf 466999) (lf 466999)) (node (lf 8389369885) (lf 8560262135479863541828) (lf 8389369885) (lf 8389369885)) (lf 3162383)) (node (node (lf 963870386419851410) (lf 131952938975276) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 614467) (lf 1130534361507938372) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3539291)) (node (node (lf 3691372583) (lf 112162400469046) (lf 3691372583) (lf 3691372583)) (node (lf 59928551661581) (lf 8560027915313891016712) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368015970476) (lf 1080949679992627228))) (node (node (node (lf 598025) (lf 7527172381168909221904) (lf 598025) (lf 598025)) (node (lf 16308936883) (lf 882790748243132424) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 9076861015148939018260) (lf 1777753) (lf 1777753)) (lf 140204310323415)) (node (node (lf 1140957193) (lf 8264925058224903012382) (lf 1140957193) (lf 1140957193)) (node (lf 1564843) (lf 972862741730230294) (lf 1564843) (lf 1564843)) (lf 6376054815) (lf 3408159)) (node (node (lf 1261056277933621256) (lf 109962840309806) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1026932878649892996) (lf 1062968269717995608) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1958119) (lf 3342701)) (node (node (lf 3825524745) (lf 112163608428616) (lf 3825524745) (lf 3825524745)) (node (lf 8707854107422429315212) (lf 8707745983091911983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718443) (lf 1144008871808360492))) (node (node (node (lf 24740957921293) (lf 9372026932528314974224) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025301) (lf 639588121155059724) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 8707908120375079010326) (lf 761939) (lf 761939)) (lf 8389566573)) (node (node (lf 1220629) (lf 9371909846634584522782) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1071946881670430756) (lf 8389107741) (lf 8389107741)) (lf 15101305049) (lf 3391803)) (node (node (lf 10551960965571011592206) (lf 138550143057966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933166948361) (lf 5534653800828964536328) (lf 48933166948361) (lf 48933166948361)) (lf 16040960235) (lf 3219847)) (node (node (lf 11611234443) (lf 9298167931624653324364) (lf 11611234443) (lf 11611234443)) (node (lf 62127843385361) (lf 666609716033650700) (lf 62127843385361) (lf 62127843385361)) (lf 7584194665) (lf 1080973869248479299))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080976068271767619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020201997) (lf 138552156323916) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 9002749775282748817420) (lf 14430150867) (lf 14430150867)) (lf 7584194641)) (node (node (lf 81000834017446539126980612) (lf 86871887822876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 1130494775330652172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 680011) (lf 8560036937906308562980) (lf 680011) (lf 680011)) (lf 1139548161054703804)) (node (node (lf 46732801187861) (lf 131951999451166) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 91269867634726) (lf 12685058221) (lf 12685058221)) (lf 106994141370981130044981282) (lf 3178821)) (node (node (lf 8191210140077751713934) (lf 109963242962996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745161) (lf 8559919828922833928200) (lf 57730333745161) (lf 57730333745161)) (lf 68726792478797) (lf 3359103))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 9076473702282449567758) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577880275)) (node (node (lf 7527046286980775231620) (lf 8264961085922410414108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 1130494775464869902) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 8560118003799113007142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523751521)) (node (node (lf 5838921751) (lf 7896125292435443646508) (lf 5838921751) (lf 5838921751)) (node (lf 2089151) (lf 1130531062167699512) (lf 2089151) (lf 2089151)) (lf 7852630117) (lf 3473749)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 1925323) (lf 7231799291609604079624) (lf 1925323) (lf 1925323)) (lf 132507057823917) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 6420241635954756255760) (lf 11208302727) (lf 11208302727)) (node (lf 385041) (lf 1130481580922486792) (lf 385041) (lf 385041)) (node (lf 12617996333166656897046) (lf 7969876226739257507860) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1135041812513980596)) (node (node (lf 10671480967) (lf 9371954881531346681884) (lf 10671480967) (lf 10671480967)) (node (lf 1007677) (lf 1130531059751780372) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 1062968266563715152) (lf 14832804045) (lf 14832804045)) (lf 3227927)) (node (node (lf 5972877333) (lf 9372080991117006307372) (lf 5972877333) (lf 5972877333)) (node (lf 97926090784102505085681668) (lf 138003205521488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892455) (lf 3514795)) (node (node (lf 1035927981531652258) (lf 117659958689846) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939107644646129676) (lf 747672310303211528) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13503584177088541573166) (lf 10603749406))) (node (node (node (lf 109960357789828) (lf 8855355968876922372112) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 1044920334828765192) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 9076545764274534137878) (lf 6510288981) (lf 6510288981)) (lf 1144050111280234678)) (node (node (lf 79724190736521) (lf 7379517371482252951582) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056371) (lf 1071941933532561430) (lf 2056371) (lf 2056371)) (lf 1827031) (lf 3326245)) (node (node (lf 1269907) (lf 112161863598126) (lf 1269907) (lf 1269907)) (node (lf 1646727) (lf 1130533264412213352) (lf 1646727) (lf 1646727)) (lf 1908841) (lf 3342703)) (node (node (lf 860197) (lf 131954818023496) (lf 860197) (lf 860197)) (node (lf 1826959) (lf 1071931485487497224) (lf 1826959) (lf 1826959)) (lf 16040911023) (lf 11678277678)))) (node (node (node (node (lf 1335429) (lf 14227767363) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 8855401042256591503444) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 8560172032700990390284) (lf 14430134419) (lf 14430134419)) (lf 925777)) (node (node (lf 112711552835723) (lf 8264916049926136627228) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508531) (lf 85221547048972) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810635) (lf 8560118002699601379364) (lf 1810635) (lf 1810635)) (lf 2089087)) (node (node (lf 117108525670533) (lf 7527055302971760164908) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091053) (lf 1044926383417786406) (lf 16980091053) (lf 16980091053)) (lf 1876131) (lf 3375433)) (node (node (lf 1286289) (lf 112162266251316) (lf 1286289) (lf 1286289)) (node (lf 15638012101) (lf 5534662808028219293704) (lf 15638012101) (lf 15638012101)) (lf 68726792233005) (lf 711647910458277904))) (node (node (node (lf 13221568645) (lf 1144052852273938499) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 9372026976508780085344) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319253) (lf 972855590743834638) (lf 134704470319253) (lf 134704470319253)) (lf 2007157)) (node (node (lf 81604190059559036492267526) (lf 7822338307344378200092) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010591510958326464662) (lf 1130531059349127182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 8560262118987189125158) (lf 8389402717) (lf 8389402717)) (lf 3227907)) (node (node (lf 118208171532435) (lf 116559775957036) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 972885282054144068) (lf 12819226783) (lf 12819226783)) (lf 6778560549) (lf 3424599)) (node (node (lf 125906229502117) (lf 7896107283534492270646) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 8781325793804024987656) (lf 44535388921869) (lf 44535388921869)) (lf 139104127590605) (lf 711654507528044572))) (node (node (node (lf 1171591) (lf 94567664025616) (lf 1171591) (lf 1171591)) (node (lf 925741) (lf 1130485978969063432) (lf 925741) (lf 925741)) (node (lf 14564384979) (lf 1044916484390387732) (lf 14564384979) (lf 14564384979)) (lf 2023543)) (node (node (lf 1187857) (lf 6641602572536254922782) (lf 1187857) (lf 1187857)) (node (lf 94905178124558540946620442) (lf 1130537656821645332) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 9076861052532334362712) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 3825377289) (lf 8264961095818015064110) (lf 3825377289) (lf 3825377289)) (node (lf 117111747322053) (lf 138004547862608) (lf 117111747322053) (lf 117111747322053)) (lf 7986864231) (lf 3228009)) (node (node (lf 319525) (lf 9371954895824997842998) (lf 319525) (lf 319525)) (node (lf 130306960629957) (lf 9002758780282980319240) (lf 130306960629957) (lf 130306960629957)) (lf 132507192090799) (lf 810742501865848876))) (node (node (node (lf 9597722763) (lf 116557896908816) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 1071941932593037320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441764553) (lf 8560172038198548529174) (lf 119311441764553) (lf 119311441764553)) (lf 1024123)) (node (node (lf 79724123619464) (lf 7896107270340352737310) (lf 79724123619464) (lf 79724123619464)) (node (lf 9224227824150015983770) (lf 828752501791981604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1826975) (lf 3424565)) (node (node (lf 10478164980977407000588) (lf 8855401021365870575662) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1761415) (lf 1130534364192292972) (lf 1761415) (lf 1761415)) (lf 132506789388489) (lf 3162487)) (node (node (lf 466953) (lf 9372081006510169096264) (lf 466953) (lf 466953)) (node (lf 62127843418185) (lf 8707908112678497615880) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946281) (lf 1144009971319988270)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 138552693194836) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 1098955282677628940) (lf 64327403610181) (lf 64327403610181)) (lf 132507124990184)) (node (node (lf 112711552868493) (lf 6715398554930970476572) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855638) (lf 1130522263121756172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 1062939679261327396) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718)) (node (node (lf 954848892909928580) (lf 8264952087519248678956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309023) (lf 1071947981182058534) (lf 4228309023) (lf 4228309023)) (lf 1990891) (lf 3391821)) (node (node (lf 303139) (lf 9371900851529957670964) (lf 303139) (lf 303139)) (node (lf 15638012041) (lf 7969633025762309292040) (lf 15638012041) (lf 15638012041)) (lf 139104396091627) (lf 900799095143424016))) (node (node (node (lf 11074183301) (lf 7822122127965194256400) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 138554572243056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 675621313334919188) (lf 119311307415701) (lf 119311307415701)) (lf 139104664576213)) (node (node (lf 96216999387275) (lf 8855392004271011168284) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 1130485979774369812) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 972885277557784644) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 118209782210711) (lf 123156845821996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548473) (lf 1062957274601717828) (lf 1548473) (lf 1548473)) (lf 15638241445) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 7822338321638029361206) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 7231862342004387381256) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007368016167116) (lf 900805692213452828))) (node (node (node (lf 1122313) (lf 7822230214356251344912) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1130494775062216712) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 9002983966861419020308) (lf 14430134423) (lf 14430134423)) (lf 140204310421719)) (node (node (lf 1140973577) (lf 8855211861385427648542) (lf 1140973577) (lf 1140973577)) (node (lf 1548443) (lf 1130511268676403222) (lf 1548443) (lf 1548443)) (lf 8523620447) (lf 3490077)) (node (node (lf 1261038683465875464) (lf 7527172397661583638574) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 117111747289221) (lf 135250333057104) (lf 117111747289221) (lf 117111747289221)) (lf 1908967) (lf 3195245)) (node (node (lf 466983) (lf 9372080996614564446262) (lf 466983) (lf 466983)) (node (lf 990904631520952460) (lf 882780299124572168) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114734831) (lf 1080958476085649452))) (node (node (node (lf 13624500363) (lf 9298167898639304491024) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447589) (lf 1107970729612066824) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374647496) (lf 8560262110191096102934) (lf 119311374647496) (lf 119311374647496)) (lf 2056435)) (node (node (lf 14161207443) (lf 112160789856286) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 1130531060825522212) (lf 8389107765) (lf 8389107765)) (lf 6510288977) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 9298167915131978907694) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874309) (lf 1130537662861443182) (lf 57729796874309) (lf 57729796874309)) (lf 131957033582792) (lf 3342711)) (node (node (lf 1400875) (lf 9298113888429124780108) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 639588118269378572) (lf 62127843418129) (lf 62127843418129)) (lf 62129856913489) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 9298167937122211463254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 9076861010750892507148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986913395)) (node (node (lf 112711552966797) (lf 7527082315773431414812) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 1130533258238197772) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056403) (lf 8560262117887677497380) (lf 2056403) (lf 2056403)) (lf 1148555359906676926)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 882806692436803640) (lf 8523341855) (lf 8523341855)) (lf 1876069) (lf 3244369)) (node (node (lf 1351843) (lf 8855446060660679245876) (lf 1351843) (lf 1351843)) (node (lf 1044953874296242312) (lf 6789068426640514777096) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127639725) (lf 963849490866397200))) (node (node (node (lf 1543626759) (lf 9371648630159615164432) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 16844980251) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 7969732111551181389844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 11745239183) (lf 117658213859356) (lf 11745239183) (lf 11745239183)) (node (lf 466997) (lf 828747553519894548) (lf 466997) (lf 466997)) (node (lf 15101305045) (lf 8707836088069808390212) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 963870385950048390) (lf 9298239971626505338924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 1130537660042870852) (lf 680003) (lf 680003)) (lf 16443547845) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 8265096208204882935862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 8707601867903835865096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298226494919463764140) (lf 10469531676))) (node (node (node (lf 110510650499207) (lf 8855337954478412857360) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282388627) (lf 1130511267736879112) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 738672807629848598) (lf 53332287348821) (lf 53332287348821)) (lf 140204310323383)) (node (node (lf 44531361882121) (lf 8855220868584682405918) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564827) (lf 972859991139221526) (lf 1564827) (lf 1564827)) (lf 8523603999) (lf 3440927)) (node (node (lf 237595) (lf 7822338317239982850094) (lf 237595) (lf 237595)) (node (lf 1026937276696404100) (lf 1130533263338471512) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040911015) (lf 3162479)) (node (node (lf 7046897703) (lf 116561655005256) (lf 7046897703) (lf 7046897703)) (node (lf 1062970472097415308) (lf 9002893888271801679880) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140203773485231) (lf 918829992434565166))) (node (node (node (lf 42333143965709) (lf 138548129792016) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322458773) (lf 698140415009931276) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 9076861016248450646038) (lf 761931) (lf 761931)) (lf 8389566525)) (node (node (lf 3557007381) (lf 8855446048566051340318) (lf 3557007381) (lf 3557007381)) (node (lf 1548469) (lf 1107975678689460260) (lf 1548469) (lf 1548469)) (lf 123709958095064) (lf 3440955)) (node (node (lf 10551960982613777399830) (lf 139649654702126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 6789032397843495747592) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 3391869)) (node (node (lf 15772000427) (lf 9371954907919625748556) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192721) (lf 7969660049559096819724) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695761) (lf 13422362691))))))
set_option maxRecDepth 524288 in
private def p22971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155c0cc8c93191a01241b884590ead06666cc8049033136666468bb91b322ee46468db5192936660298d989b53323400283731b66324c6d48dbf00aa37326d9cc95000a0dcc02a8c8d1aee317c6e18db31929066664a800506e632346bb81989b5336a45dc4db380aa36d26d4cc9500aa36d46464757829a317a39fc77d0ead18d6296841b0c691af63bd86bc8e1b082c29483bd1b6516560028373192a15dc2f685751afe147c2988c9b192e082c1de8da90e1a1cfc3ad867d0b29373601580669b5314d4648851f1b5200941a64dcb830604ea6e4c0291809010606780409b8f07246e2c0bf00d1370e6e18bb88df71e2437d82ce9b5b0dcc0334005800a01245dc80551b5915c62ab85709b57138c27f4da98a6a14cc6d58c908d7714c42be86110b75001664a800517721aec067839700d11ba601580648d7700145dc86bb192906fe0d08cf28333370c62f4041833203b40758c05185601b41148041037e1ba405846bb8aae0e5c6bf87970aee15d464d8c910bda147c298833b192e019c00f802b005230f4602841b077a0d2c386870b0e7e1dcc3ad86bb0416164c043857b00da36a26e1c0670056051461e4dc18056018a6dfc153187936f617182369b7715cc28e82010b9e08f26dcc02901da018a6dbc0291b4303b4032400580b200121e8c03507a10a4e155813c85230a4c1488da1193936d60a4815518be35dc6494db38af6164a6bbc557072635da6d8c5ad0c310f461e9835c879b0f441e684a68ae314d42b84daf89ce129a6d5c41b193536460ba80310145001664a80051b5a147c2ac857503de32346968c5f072636aa3a4c62505dd001664a80050a62155c2ba8393192607bc0ec8c8d1b22320a283c77d0e92141a6cfc1a103951ac6358870c9b131dec3b740059b5a0014649855702aa367a3cbc557071e1d8629a8574807b1a4444040058aae325c1c983710aea15dc6bf845508a6143c29a8c9b18be3274648861f007a0cec00281c91b5900162f682270bb632642bd854f0b8a1d843b3877d0e061d243618507000a1e5c0588d889b5b07646414dab8296324a6d4cc9907d230aa6d3c57d0b7515c61c785709b4b0aa40e54da3867600841a54da188b2317a6cfcd911919367636886dc9b3708041774d998292317a6cbc5591a5936563c0874309f1364e30288789b2334b40a58c5e823709f408d4d8f8a2e17aa6c6c5170c89362e19d852d082e0d2a6c4c0bf1855361e29f84351ab9361601881751acd360e02280669b03158402483709aff14cc2ba4d7d807e01b40034d7b805a012403346e98dd235e63b986c09aef11541b84d75801a002409c4d73801204ea145c39d00d10a1e14582d3050d33ce02a8cf299ff0cc467f41418922122c196869c827b0504009813c8ca7152c291861f0ad61d2c3bd876f0ca519360cf80330365192631888b88b83193428686488b7b170428585bc8dd71da43754d7180de0282152c2a505420bba07ac0f5027535be284850b0bd535b62be85be8cd701bc06646678cce144c3354d6b8646341237bc7790ded35a610e822503fa028a6b3c06f01453596204862c8ed71df43b54d6384b20bba6b0c1a10abe14726afc1fb046d1c963bc87249abb0e6c017835e9ab7154c2b9434986760d226acc493094a0f5a6abc04500c9353e33b8d4e9aab09cc1774d53867614941bb83489aa307ec1774d4f8c46129a6a6c1fb00ea03326a5c6410d111a7e07a8116815313c4199869e814b029400580a89a93131c1a783d69a8f19d427486610d39351634d82a9047d350e0b08317024605fa6a0c63d0c6e1472345c675064e139434e855b060a130c3458d3f8afa04621e4c4e51a790f0e1e1847f079134f633a83270d3d11262248d3b8d6a1b7a69cca2b1a6f1a8c519411d899a1a2a08cc6730d121a2c31085390a3901ae08c800d023901a6035800900d134d601c835a9a671d14366c7790d9934c619886a09a5f14d41ac4d2d83420a9c0e54d2b865a1a6a694c26105dd349e26383da856309641584d258306033400b813a9a470e4c30d4d1b82c6346a690ccd71166020444946a18cea1a82559c19f007600723b6c4c7094d1d7e3bd875e8d631ac43b6445788ae129a558cab31562129a68fc54300760d7268ec73f0e191b9e0c18139002e0332359c6b30dcd01e60b48078912301fc04088909a37129c16c81769a3315742b282389a2f1304684c3a307ad24fe35386a5127d1b6e68486da9a2b19d434f4d138ac6072a688c5e91a19343e07a81389a1b0e8c1f54d0b819608f2684c7890e81042608781090039341e17786290cd134160fd823c9a07131c21d4d01856e0ce267fc67509da17a434f41cd834215940e64cfd8e161dcc35d47598ee61d6267dccfb145a16b449c4cfb8b5216d449a4cf989860c2c67bc6730d1533d63be870899e715940e54cf18e821cae3c4872a8e671b443a1472f8e8e1cca35ac6b50e5d33be1808ce899db1bbc3bc86d28d3719d434d457983f608e22bbc5770a1215e23c1c6b70f0533ae0d181a505dd33a60fd822099cf0b5411c46d18f021b42672c4050891338e1388cde99c3096466fc1fb060e0bba66ec15f097a05c266dc40708791dfe3c0877e99b31e2436d46e38e8e1b8a3c3c7890f0d1ade35b86d699af335c496807f109d335e03e808510d133562c182e9094d) (q (ReplayFast.packedGroup 6 0x1d8c0df81c9086631fc14e82a3044e07ec619803f05de08540588c1e9b2f01240138ca5005a019a6c5c30719d1361e0248027194a00b46bec39700cd35e60248027194a00b46d64d658a6e06da615c4071b5d009e0138c2b009200bc0334c2b8722009a297c4c71b29009e66180270a5e344c0678ccf01d603b46198ccb183e0dd410383b700da30aa6abc1e7039e078c6688cb3044a32d2689cd13005a3294034839703ce3342689cd131aae0e5c66881db19661d8c6a5c1f11969351e01480629a8b076c6684d2580520192689cccf19e601246e04cf399e631fa670cd9f039206e467081b699fb150c0dc4cf3828e317266ac2dd0441328e2a181b6993b139c686471b805a018a1efc0e700c50f661ec848f07bd10ce2b280bf039108d611a871a839710cc0e54747876e1d1c39c4071842615fc03840b180da008c1db80b099370c8419c475184b20a02363c56b0caa1b1c3a84c9384c21a6205ac2010a3902ce24a849d07d5000e05a8003016532463a6856a991b14442db4c8389de061a038c0710405317e39c83b70e1530f6294806d0046082c615c08719fa0d22602c46314452ee62a985310c2215ca385c70b0801276626084fe935f0e8c1ea48ef865a0bba473c4f303291e2602280628f0314842ff856a868f1afc36740f18bb61862058c0b101e20d1a39cc0230e7114b62968c968efb1df44778123135d1df6093812511cd1dee277832b030d001e00380b08ef314d41ae477784b20a0a3bac5550ae901ce03980a28ee7068400e471f8e3e323c0ed8c808edf106c4ec40079af2001a385c6c10e151da629d8d948ecb13c40c347478e161b0430684008e7b0ea41f5473b8aba0dc22fdc60d0bf6328a39cc3b71aa51cde29d835c8e3f07c40eb8c868e37157c0e447178aca0dc2389c55706e11c361968d448dcf012c373470980963492383c67919a91c162f9870c8e0719cc6a5468b8d160f220b8c15f02e105ee0b0817a830305840c046838cde1a0a0d5c197035505ce0af817282db057c0b6416f82be05ba1a2c33b06890d1e19d8346869b0cec1a6417f82c205fa0bec16102f91a5e33886968dcb1c1437246d98e0a1b62361c7030d851c063b4871a8dff1da438946c58ed21b12377c7790ddd1af63c086bc8d5b1e0435646fd8f021c5a35fc7890d7d1bce3c486f28d8f1d943ba46c18ee61c7a355c77b0d55122639e84888d7f1cdc24446bd8e721222167c701059d1abe37f82ce8d5b1bf416740078d5e001a355c6ab000d1a7628b85b88d3319dc6b2411d8ce6047207dc16701f518b633b862c8407068c101468d8cea1a62344c6750d3907260d081c8838f06840e3417782c605da0dcc19f037106d60cf81b4836f067c0db45838cf2160a343c6730d111a1633986868a4719cc3424265834a09920d9c19f0365061e0b281868a0b19cc346441580a2344a020c4ed008108960288d96843f0cb46a340a98cea02a208dc05503990016002811b0ec636ca078c6bd0e0d00165dc8c5f0236011c0028c8d028a30f46e68005191a317c0a68c93072a2ee2057c21f05aa0892002cbb90236011c0d08c5f000a369464e854b015e324c20a856519e60e540e4828d1b9a019c0348371044e371461e801f005e00a40678441185603cc6488c0500da0cec05886bf0d861df438186ad0eee03c46be4415977202bc649811b008e068462f803f185615941ca8dc6815f2ee408d804718be02bc01f8c2b028e30f40758dc0815f2ee408d804718be051c61e8dcd06e60e44057411b8236320a1a5c5ef0ad504ae24482cf0e8e1cea08dc1db000902be0028c910a4a0cec0d08bb91b7e33cc14685231926317c6d28c9d0886152c0248147187a00ac6dc8063180a03ac0118c2b00da02bc0908d870e9a1d2c3be877b0d5a1dbc00380f18a0a1952057c5231926317c5dc80491b7e051c61e8db9180a00ac03180eb185601b401180cf000a149419d81a10aca07241138cf3051a369464e8443015e1afc360877d0ee61c24363834b1b1604ac20a8c9b01e2046a6dfc5231926317c0a68c8c9b6b00bc1c880669b03176c30d4753802e0282291c00503b62ee40028d81193a152c1ca8049190606842b281c900ce01a41138029019e02fc6028c2b00da02c436187030ea6148a6d9cc8d03e200126c0c39508a636026d4c57d0b6d0f4629d83d099c30ca467046d78dae0b3c3a3c7470e01148e00285231b0f15ac30580048a472ee400285230a4a326c6c38c909b4b011c2ca4d99853a0bba6cac3a307b535de017839b1b05344e0d082ad1a2532660d082a90ac6071a2cac1a10b291c8e3c0872281ef353c25380f70825325e19d834a992b0f842534bb9977207cc002476383421d8a3b8c0c300391d8e1538cf28eaf365439145958ac636922a8c21305dd10b63488a3887cf19f451b40418bd234c2002c00506e601045dc8049192a373461e879719220cec2ab85951b92019a020c1d900810a460298d76839710b4253419987ce129a020cc83008232542ab800506e635fc64d80550342072c1548c9d0c3e0a340e4822706e211042bb85750bda176c2988c99192e153c2bd85c50ec61dcc3b88654808336a46418757193a15446cc8199187a00ac6468da9190632542ab800506e6366402483710522010403241998332324c0a98c8c8eaf366464a800506e6) (ReplayFast.packedGroup 6 0x6aa043c773001e0b5c1748221094a126c16f849309421c1c2958239010e07940f981ef02720b942508a8115322a2429b85590b2a0a2a09cc493094a1dcc17482df0a5608e404381e502720f7411e82d704420374704820b017e21221a6c75b1a3a0d22145c51d035706d43164139807604e2043c2e905be14ac11c84930936129425087070ee6003c17281ab05160d0455c81e703c6299c52c85590a6a165428e80870c590a2e0d58a4104160b5c174822105be14ac11e84a509260f7452e83bd017e35d442441ab85d20b7c295823d01d61dcc0168aa50926129401783dd05ae0ba411082df0a5608f411c8acb02c6126c25081ab15722a2c0f381e316662c7c6d2822505162d0456a8b2f08b6110c446892700fe212a0d5c2e905be14ac3b9802d154a124c252802f07ba00ac11c8227003e0b5c11081ab15020ef458b8848835717cc0f18e090a5215ec0b1888b0b261d543ad875d0ebe347435985c5069a06ac2a3854f020e367c55f82a915a12b2e5378aeb0056079c0f18acb16d22ca41128ae701d60a2c0a38b609aeb29040708a60962f03840024aeb94de00b457e4ab9957200ec0178a50957329740168af09563038c06e8a8e921f0a9c6ba413980722ae40b38165029e050c5778ad3054e04e2295cab10a56243c5288e0703e607242ac8af4921f14ac5588e0703ca079c0e4855914cd14ae558852b1502079c0e78a99160e2a12295c493094a1dcc01783dd05ae0ba41108ab1162e2a9401785f30a562bc41de890f125608ac7018aea8a5700bc0f381cf0a560ef45998b07160514ae0e7852b005617cc2bd801f02c6222c2c9892b0eba1acc70181ab01fe2aea58bcafd03ce073c58b4ab18ee600b45588a6f03b207cc58bcb1716d22c1e2ac81c89563124c252816902ce2acc1ee8773005a007c16b82e904422ac452081d9150a07242ac81f315312ac62f9820b15620ef42948705121e24ac3ad822b1a3a0d247018a5506f22c1a701c1c91c03156430b4ab194ba07640798b02954b2a947008a9c954b081c1058af88fa71f4c1168229162d1f4e252849b09261284552822b15611dce16b82e90442380c3b984a5092638341ed87d29c17059c0b48e0a9c1b2a140e781db1502359454c47d382ce05a410587d31c120ee45598b07039e0012705c19f00391f4e0b381690fa60072704ce0907720ed45454e09951e0ef45954e079c0e073c0f28a549c0f2bac0ec8a509c0b38140f381db15d5381657a81cf161d380e3b9816702d22c4c00e819f039e2be23b9c16702d21dca700c209150137fe092817c8e07132418587029867159402a8c32836b09ec0da4dfd810a05ca2ccc5990b4a147209ac4b119a504be0978135003937ee26b867102be12c435e4df98b46165c28e4df78c7218fc28e4df58a2614243254df3896237c204dc09b02ed37c617c807d02e537be18886869bab10142308420994313446ea43ad977e32840f08c88847f121c1d6841e847708fc16e823a9bdb02fc2ed823c9bd317646f44deb89ca37a61988d149bcf130c67b4de58ac6071a6f1c63104d9378620780fa9bbf0c1467b4ddd809a073203cc3a900f1363e2898d8e9bb707041614dd989da34f26ebc53d036927be338866f13dd37561888cf69ba7176c05f83ea9b4f14e46d340b9875202e403c4dd18b4e373e2cd851c9a5b0c3c6964dc78122371a6e4c1fb017e17a4198823c9b8f022400e4dc3875a10726e0c3d71b7f14ec1af4db38dee1b7a696c4c31a5936b629f835c9b2f157c0e34d87809a08f26c1c55b023135e60e080bb046d35de36c87289aaf086c6a5c53d03713516026801c9a5b16ac67b4d13817e35aa679c27d0b8133866a7864a99a703fc0b84cd185120b8c10e4ccf85ba0872665c42b094d09a6134820c996732cc1e04cc38ab2071a65ac6cb02ad32ce38086d48e5f1cbc3c54ca58a8206d2365c6d10d9531fe676826e8dc31b14370412b880a04aa296c41b0a5908d6026823488a3150c22845c7806e171a62ec4ed0d1130ce2a1803b19c1307e0288d2c84ff00dc2a0827f03712fd601a835a96eb150c01d836096e7157c02a85db03911ae62c0820288a300ec1af444f88a2113c2534437886e34d20ccc3e3033117260ba80e91ae1171e29b850184f206e21c7c5c70a0217220cbc3a50b0502c612c82b2810f155c1c78d7e804f02c40cb8cd1004e2fd40ec81ef03ca32cc65a8ca5044a00dc0438c7e8d57155c1cec3930ae9065e01381f317e903ce2b281c88163009c5fa80b103ca3292058c02717ea03cc65a80b103b232ca079c02703de2fd2058c02717ea07cc6688537044a06e463f8279010f050c62e4027804e021c02483951b6d021e0438cca80cf0e540334087804e021c017839b00ce011c65981cf03b6329466885370aee15d42a98618810f307c070839d18fe330c19d8023076e02c45b98c3300da00fc024839d18fe307c6e6806718ba00b40798ca5032e081c35586b9010d2dce0758068873b307c0138d7719862dcc1b9839d199633443a3c0e10e8d2dce6c1802d1aae329210ac541037102c61ca80279b0e33446a58ccf004e32940588215196609e43b18cf2842b361c6a241b38916116a058cd970722330c6678027194a00b40dc854119a6105c6c38cd10a1206cc6658d131af201240678b7516e607c40ed8cb51966))) (q (ReplayFast.packedGroup 6 0x7c0048d650a6206e40cf82e509421d1c13d862d0ebd1ece298839c8ebf373c2b946b380661d7a358c5310eb6126c16f8e070d6629440f18a59044a2ee453787b31a2a1aac53b8a4d0936128422d86b114c91ace3ad8e0703ca1acc1128ad30a62126c16f84a117721ecc57e8d1515fe1aac22d86b115e51ece17482df1932361c2ca46b188861a4451346358d6218d23afc53d043206da3adc75b001200a400f475b8092018c076801e8d770ba416b816302d2028c0528033043901863af8061153a1aec17482d7043a03b43ad475f8ebe29aa3b9c16702d2068402a801c8ebf1aec0f28af88ebb08743adc4a502c6124c0b480a5014200d41ea46bb80c22a740b38169033e00cc00e804914d61aec02a8061153a1d560198e0a80c31d54535807b009201823aac07b0d761c1e02a801e8d77076458945fb89be0602079c1290ca22ba206fc05501e5036666b883c81a3037c06c80d101aa298206cca4101b22a3a06fca4514f6037c55545c783b207cc5874571803e015452a857103b6299a2b8c01f00aa014c17486bb149a002416b85fb0a6215c42e3821a8d7729540eb8a588b8f1aac2e38a65028e29222fdc01f00aa0ba400482d7044215c66b28e068a9f0ecc35f441982c605940ca4087810e10645588a408833021c07080dd14c1021e00f8043010e29ec0708aaa810f034c06d8a8e803f018400f854f010e2ee45a44087883215c40d0816702d21d6c043854f8d761834030857108320684424801f177217ec070816702d20074016870718be00b42a7470786ee153a35dc0610ae212942498419034221241eb801f177217ec174816705ae05a459983b7003a00b410d8af5040e24b22fdc01f00c217ec5dc8a988bf715c420c81a102ce05a43ad81e71501007e35d84190ae206840b38169003e2d2400e802d010f079c002401f883215c40d0816702d21d6c20c85710d76007c2528493034221241eb82e905ae0b7c10d80f3047a1d742a780bf010d153e59981e715e1007e2a7875503422124383801f06ee2a641038af4803f0684424870702ce05a400e801f0eba038410383b715ea17ec3858d528ebb2a040f38a988d7710642b882e905be15640e486bb04791d56547820700091c1e3af8a8a8d770e5c6e245718ae21c1c2b880eb083115c616b82e90eba086c03087550fa6381435d86110ae11d563b982df05d208dc16b875d0436018425281630936211c3e687b3010a1f7c6ac83eb0eaa3812423c419108e21260b38169005e0072423c2e905ae1d7410d8061094a126c24983d71c0a1aec1f547738eba2a140e78a808ebf081c578475d8a9e10623adc02d00391c1e17482df02d2059406683e90471153e0168e0a886715642b944198a9e10cc533816902ce10640d0801d03ca2bd401b8ac50e0e050c570470782d2059c0d0801d03ca2bd401b8ac50ec61c1a219c061177210ca2b8c5711ab110ce030853108321294174849b05be124c250879707ae1d1c3b180f30d56165411e86a108b610cc3ad8ab10ebe2d445a28ad90eba2d5a3afc49b0942116c16f86a10ebe2cec5978b410eba2b523afc49b0942116c3af8a93076e21a23afc2df09361a843af814b15d11d7e43483b7154229fc3aec4430d2221ca3adc49b0942116c252849307ae29045308a5d149a35d45328a77076e110c431474785ae0b7c19c44198eb629545308a410e8e018429884a505d2059c16f8493094205a40eb8e0714b22acc2e386ab07ae2974524843b14ca0edc20c8bb9047229bc115895e8eb701843a3853103b207bc7038b010b8e1aac55d815116151d5630885708e8f153c53381d9161d1c1e0a78b248d6707940f78aee8a9f153c0b381690d662acc383837f070a2caa383ca6106ee2972359c1f30a8d17ce04288468a9f07cc2a745c58a2e16fa2a7ca410a9e29743a38a608a9f059c0b48ab30a8f079c528452b8afa3582294c1ad04350f7628885be83570e642ba408781c20edc424406180c20b5c17482210ee606ac59b808714d600b45528493094a0f7454e8b4d076e24b2043c0610ee6079457c8037010e07cc5b24087959205440a1808716b906ae017803914d62b240a88b5d02862b9409cc16702ca115409d408785222b92030c2d705d208843b98087027214a410584a5092601841ed8a61077203840d540618a521294249802f07ba151c55c802f00562b041058e091656038442481e700c214ac59945478926129401783dd04160ef4496452b805e00b4015852b0aa635fa295c16311160b5c24982e509420a2421f8915020e2492294c4a509262904017802d07ba2a94704892c827304e43b9801f02ce05a4547860701c614ac5598a8b1c1214a41bc870b069114ae09c81e5150104e609c852b077207cc5a4452b894a124c1ed80dd0416015c04382d705d208840d5c1ab109104e60f2813883570fa407741398272015c703820b0ee60b5c1748221094a059c24984a102d22acc01b853707ba06ac29581b5087e07645818abb16360ef420d89248a57076458041ab85ae0b7c680413983de021c2a980dd04161dcc00782d705d2088416f8235039206ac29b81390a2e36ea145c3bd187906ae11a805705ae0ba411084a509260f6c07780050772212209cc2350aa6059c0b48ab30a6e358409c8aa9163e0ef461e83730ae904e617284a10b2a) (q (ReplayFast.packedGroup 6 0x4b6099812d00391ae60658a410d72014411b4d9f85fe3512569c67715a51ae611e82370abe367a03ac0750d712b9e67584d119422b9c2be80a88137133c184809a9c13101c21f843d08de0f42702c40f094d380e36f8dff8d9a05626fec2810a820a12545c259151537be66c8a768a53137423085289bcf1b7c36681569b9f0ce419281949b970a0c16d83388217042c1424dc5806a35c26ddc4eb030d03de1d180f69b4b131c1ea4045808a24da673c6d919cd361e18d831d120936161938afe83d72f0c5d981eb1795360e24f8491087535d6367831d19b21512671c405089313742244cd38d9605725c9c4b71725333e33580091acd2d966a3802916c91d663ac874e972704040b8427585c609d410e4ae790c6360c05441c5999e0ce2022c04519a62b9c0e24b618ce60c1c558821d092609ec2824ae78646033c20c8551019e065419182c116c22e4c2af8ae68aa319cc18384d114a2328413e82730aa205da597c30704e2338a0e2c1c519a6011418385ab12e61a145978639034607fc28e85d31ac316ac30c4d5382023752597c307165e1a12669c30719a63516191833899cb0c9c19c4cdf857a272a669c30719a60c9419c4cd3808a033c0ca8ca10b560712575c4ed1a2a1a242ee8aa092e70c1c31f85b10d09073600881cc91bb16ac30a469180fe05ba0e2c24704a625ca022c1c5064601122b1c2fd0fbd011e17e8cdc808b071419a81c5064201140e6804700a20c841928563048e334c46e4045838a0c840228563848e253a022c1c5064a0b6c2b18247019e237415e80590246318c0228bc28b9f3744575851c8ac706f44ba4529880a11220e2cce5146235d466f8d4502c6173c2b1855f038a156434d8d390c2a161406781fb0a521a6c6b581a1018601646a98a7914e21a445194d53821a2c0455d45cf858206840fd8ae10b9e354a6a2cd45019e06526a2c18919ca35d466f82c1019e2b9c2af8b6095cf05940fd8c1f15aa367c57081871a8a2b9c24c857d15612b9e5738d609aeb33942bc85db19ca28c46a9ccff1a7135160048011060e06bc10e821b0b66028a294c3070a512e4e0fd8b929a3b14cc30e4d0b99b22d12673c7850d053396123897499c7084417746b18d62086a66fc3070671296e52d81f114d1334e02c82bd02462e9265acd4d0cd60882651c563009a072264cc043187a018a62fc5731ab6155434d4c3d8016033259bc2fd196a3372022c307008a018c0d68b368a5314a40314b93819608da5c8c04b1a992da66cb8de50d3514a66dc85288b9f29fc2e785d5111a2b9e33b8ae696cb00440514b61819635aa58dc33116352d760fd8b2894ff169c53f4b29865e2ca25abc46119c92d460918296969b11a45094111899604425a2c4df1a852d0600481cc9677027c2678d94966f00ac1404b3385c60a22597c27b04392ca62ed8d0a964b0c2c5874b1f8b0a1a1258dc5e50bbe2b9a58bc5ad015d2c4e03d8172961f16a408e4b0b89de176c0658d0c96070b6c1404af38cf207fc177454589be1512572c09f15c91dc618d818084b703243b8410d82ce096c66f40c5818a2bca04dc10d01352a76056831b15392c0604c801c95ff13b42eb8d149573131c55c4afd869e0f6257cc2e305aa0ba405a4af585c60b541414af381820072578c25d0c5918d631a802495df12e425e88b095d70e9c2c14ae984b60072573c30719be33ac12e851c95cb133c0bb4aa18cbe2a82570c23915aa08f205acceb016a0bba56cc0331ae12b560268d9e95a709741774545815a06021a9c3530c861512568c50d0a1219a2565c2ef19d607fc28e4ab1860e2ac2564c03506c12b1600b813e8c4f189c28e4ac18156047c6414abf89da1a32023c04703992aee0fd83070942338c10d4ab9869e0f52559c07504052ac610e8aab84e20bba554c4f106661a82088c11102ed2a962f2851c9543196428e4a9d89ba060254cc30d013e0882549c0ad10692a3e2ef819695170cac1774a89825213740bf4a8594b206dc016839e950317342e9851c94ff0c1c0d78a7b83f60872446c5cf0baa1472439c4e3111911fe1918872847f11fc11f476987461da21a5c549069529de26e8dfe8517034c14541ab8a6a06aa537c2f519a529ae0258dca94930be45244a6589c6343252ec4e313b1211e17e88468a5b13046ca41b58a8206d2012c0250a5929062778a4094b300ec6514a55860a379a528c4d11bdd1c5e02a8716949312ec6fe410f821e05da522c4b502020bf40b847df89761f7a520c32f0196061a3b4c76907ad249e2ec80a8924b2a5c54984a6922b04dc3bd4449889205fa446c3eb091e13fa445c4dd024a05fa439cce70671218e27883330d11212e2eb80a8909308e411e806f1a89211e25e8172906b048c0bd47d38fa60faa2dac5b502391f7e03f81728fa7013c33547658662176434d43cf86661d921e5c3cb079e129a14dc0e91b090a6614d82c905310d2e290834a8f9b131c1d18c2a8ebf2e4c0e78b908eb7049409388ec8273014c09c474780920192383c0970b6d1ac62d680a285bf126c16f8d148b8f040c08088348a8f067c019801c894301841b5c2e506d6171c25086b30e0d12860f981e515e90dae172875b0ae2299c359854685cb1d1c17285310d621acc00f80090372126c16f8bb90eea3454160836b0ccd0b962ab86b10d66) (ReplayFast.packedGroup 6 0x384c4244cad83ce073c6564e6382ce398a5f5c4551d252f665ec837717d53a5617c817291fb07c40f781e3177903d626b84d909aa23f2028c05101e91dc6056877081a7035c06980db17052de607180e116f13a4e02983709d23004400480a0985f159428e4b9788d627b23bdc77b172e03745fc427787a609da4e7c9cf185e038c5cb45cf8a3a07fc2e74c2f939e30ba6f2c50906e11dee06980d7170910561858504865710543bd8de48267365c0e4832b0266320a747c1cf03ca2f1a71bc19f1c6d0c26268850482230c240884e8d88d62182729c05b02b51a6612e86989ca30dfc65b4a8b82ca2a2a320c5ab0c81296e52d81ef03e62c9a71bc1a3043938b629e85be9bdf11441ec4d8d8a7236342df42838a6614dc1414da781c22e1266eccdd10c12f46080815896ff2dfc0708bd092ab0c6c4aa4275860e09d26b4cbe5077a2f5a5e4c30b1bee14122e2c50d0b892eee6b48bc9039e2eea6b4c1e503b2321266ec3ed10d133466f787409997024c00e43dd8a120f7234cc63b0d31321e231846b13c12b2e0058009019910c62188cca821718ec0854ac9860e2b2a555c30719a123be29d835884ef14ec56441eb8db605fa0f4c2771555077633a825911dd07460e881e903ba07540f681ea83d307440fa81df03d507765da81e1190107460ee8c8703a207a40f54c87994e074c5ea41dd991e321c0ee8bbc96770dc42898412966714dc2998d69015e08740188b3295d3119c23589de958b0c240b18ceb15d20bba4e7c0d701b62f824e4c5130a1219124bcc5ad1675241623388f88deb118c2338a10888b1354222448180222b120bdc31b02c205ea0dcc1b9145633fc748426d8636222a117ca511b4e32820dcc1b9031e3a320dcc9a103723a340c589c9045e231c48289cf1cf20ae424083010dea095c091826d05291bd60dd81bd12f20c8c05f8d5e84db03fc17a86f50de61b441368cdd1469120649d81a9139e095c15c818b120a39e446382f51d0e38dc19180bf01fe048c1358e690dda1204728422f918606e4746818b1ca638b411789009ca706e44e54e378492093c48849c983723a340c58a2f118223fc4e48e2f857208ba0dcc1b91341296652c8dd70c9a0f620dcce37118606e45194d398926394c25041b99d1a062c1908a2b1a720c1471785b50ce6240440e89fb063e12ec53781b90d9e33644458a1d1d1e07ec748c24912e938be515824f126d06e61828673034e06e40198e2f1cd200241088255003e0bba747c21b043a161425082ef04be0dbc6e34e81899235043434e2f860a03fc17a86851bbe18bc2548e6b04dd08be12b80ff1c5e08bc0e98e809c5f095c17a80ff168a38bc135422f863e048c117426d8d9e1bb417a80ff14de09b4254862f0d0d37f63678cd91a8508be6fe8b4482f7336437986fb02f608bc14a4e8d9d0a21d273bc2571ced3176177829d046d0466268811896a30c5c5a84c3d864e3172032c5410c8d010e0218c3d00c92b9e19981630cea0c445734e8b970630440a88bfc837308540dc853d0d091896312864a9d13005c00980cc8c4f189c2534ca5994a375c2914db384ae0c5c6d94e8782be05844424ae5861a2b926ffc1231bfd043e265830d0132043a742c25314553a0e0bb827f0435366e18c8d9a8a8b0c742a248b581fe22d249ac1a912693a0618c84df0246379e6f3817e9c8f0cbc7234e7f82c61f3273ec137148139ee0818dd496a31b7c37b8b509cf30c5c18f89ce9cef07e417986ac953316b454c4b5184ae0aec5a84e7585ee1a0a739c2bb04d939c618782ee9cdf14f42db4e2b85ea38ac0b84e6d8b3e16c4550429785760a5a735cced14dd39a617a80ff1c6338c45374de385ea05c46768de29ccf16ac71386849ccb10443164e638cee098c1774e61802e00340514e5f802e028a72ec2bb04d5366e26d8d9a9cb718bc34148b5820622d22dac30f0b6939661928e5785860ce2715c1071c55395601480a29c3704940ac4a2189ba2882153c3051a8a290470a82a71c35394e2c28dde9ca31bcc37d829503ee06ec11b4e4f99da05b2726c3050d0d392e2ab851c9c930c1419c46af8dde1aba36bc6d702d937fe18b86f319b20a540bd81bb015608da119cdff0da501d611980749c8f1bcc37d81f71482032c08f823703760a52722c1f71651390e12f82ee9c8308740198e3f8a6e06e271ecd9d0bf538ee07f8b369c7314dc0574e37857e26826f1c1071bc538d625e8a6e82e30bd425b810702e12a2618b8a889c67142432346b983f60cbc35c4cfd807633f2718c6d30dde09aa6d9c12909ba0a5c6d9817e9c5f1bbc36f4e2d857a0afc4c14e2b99da09b2714c00d0026018a673c4bd05fa339c4234e278442087401982149c4b272c51986511439388e5a28aa59b3a29222efc5df15493886004811685031a7c1404e1f850a00dc1414e1d89be0c7c0bf46418616190426485048bf70c7c2fd4e1b8196340a5a6cb4d13c538662ed8d0c9c2f29d433e8a6c9a7334e45184e158196176c11d4d038bb606fc11d45b98a2e1444334446f8d9a1b7a1a7c46f080e0d3c6814045849a0112143c5390b7106c60d882869c27068c0d082389c230e9c61546a189d21a826fecdb305290a061408dfd036d366e32886968bcf19e46cd45e18bc2179c28e4e0f880e11bc706c4c7069e10e2705c5110b71)))) (q (q (ReplayFast.packedGroup 6 0xa1213cc25905820c8415741f582023a7a0f8c1e7039e32ba0f0c3231abd077e26181b589c213fa0cec56300fe32ca0cdc6d30e4a107a095c2a31b3103ae2be857f0479019628485110b7500ee2618e4c805b00ec0008773186500964f686a513d5008e2fe83e68003008c00083911af5008e00080231d6a07cc011c0010a86067c757402187ea2802000c19f005a30bc28f80251d52008c00081e100ca2cd401083b50692038c303870a80cb07cc011402d80463aa40f98eb2804b3aa401183730cee067c0f981d916ce2c4431983d50aca3742011cea9033e008c012802d14da14f46178eac805b0124075812b0b0e03ac0cd802d02562d7c0cf86770cf22dbc2ae851d0a822dc420b80650a4a00041b983b70e7233d43a6860d03c215ac2a681b5162904ae33c8677033e14f4617851d0aba04aa0cdc6790cee067c59c8b3d0a7a03ee2ae851c81d7067c0758b390a7a30bc0ef40eb83c2152400085f70a4a15ac3a68cf50e7201240cf85870d6614f461781db150d0196248849f1b0609fc21c402d809200b40334025804600041b981e10cf20bac33b82e10922127c0cf8b67166a29a4359853d153630bc28e83b7162215745b582390456255c1ca836903ae2d6c4b08b2708c2019421c895e804707840118025005a012407d8b3500c603ac55780ed05162a6a07dc049005a03ec59e806703be067c33b86790aba14742a08b31167e00042ff8521009207840df828d03361d8c2ca8ad71686152c30f84430d8d066e0f88b2081f700b407d819f033a30bc2a0804903c2066c5bb8235156a0a2c6dc8aa28337067c0ce8c2f0a82127c248843900020ed42ff858506e607d430b819b16c507d602481e109461264248849f046a06d420b8aad051636e449241b581be176c4f9419d80020ed42ff858506e6078433c86770922127c0cf812b0aba14742a081db163a06745868439082e18744f9419d963a0124248849f072a373455e843f0edd04ae0ed8b1881f701240334025804600040f08a6914e2297c2ff83b5004a1e043a786c11d5a08d452380db08010096534854d0a96295c53c80550b2a296a011c001004a297c1da833b14d2152429085f10b8616141b981e105d60b8433982e7093e008c1a6861712ca290c50181f5047200cc52d804f0ec61654424806501f629e453a8279068a18c44c64025800217c42e1858506e6078401680490256148430b81b5076a0d344ed839503ea0f7c0ce8a970a82009455141f58b860bac170823d01be2594116876a836b01242f885c305d60b840da83df047a037c0efc1db160906d62c282eb05b2088454683b9041624aa012c0250a4d067601681b7040a148400081e1033a2a341dc834b0eb2164a0cec02d036e08142a48521000207841da85930e7e1d343c0412b800217c42c28b35076a2cd42e1837303c2124424f861713b60e545ad812b0a822db421c819b882e27ca095c1e106e6276c2e182e1033e30bc5428b110af208ac4b2402599ea1d341a54023844e08ac06f8a568003067c7548b4b00022d3c29e8c2f03b62c22000cea9169607d47548b4b004a2d540118205165a149451f81e10cda06d458481bf00aa1d8c14682a915b62d6430f854b00022d4c300856b0e96362432a844108861cec5a3839503e6298a000c54b0c3e149419d857b0bde0d2c329874d0e961a54349873f19ea141c6c485930b22066c000819d0caa0ec41dd86810256325a0dacea903b62d2a012cea91696067c2a08c2f00ca2c240ef8b2280473aa45a5837303c2009454883d5169e008c0da8b5487ab19e43398e2c80472cb429283bd004633d43a6867d0a0615845ac854b07a9140e3178b2d092219cc24f8b470872105c4fb40259d522d2c59681e10d6600cc3268b4f036e099c2a08b550a0609e456185fd0049140e75481f51695009629280250c6a33d42818c9083eb07c459141b58a8206dc0da802d164607d4531476b955e076c55346338cf219cc737402380463a9a2c3cdb9153d140667884f887ab17f42b543458a4a187c2b5874d19ea1dac6d18c97068a18cc2c38a6c806f00dc2804373894612441eb86b307a907861b981e11af63ac20f0ceab1d52078459a8eb59d52067c2a18c2f1d67076458841e19d560e140f08b2d033e150c6178b088b2715ec2f785929d63067c7558a5f0a863abe6178a571d52076c5344ead83b6295a755ceab06ee0dfc1b98d7b14c53aae7548eab14d20dcc6bd4c2f8cf219dc61745878b0e000428345618cee19d42b084530cc9368e292837f1b45019633b867304f60192755c37916952b1e0a18ac69d53067c29b8e4b8cf219dc7254ea7877a0d22322c4350c89149e2938417076a0d1266dc53f19b53a9638e86d914913a8e080823317252c6e33a8b1a933f0c9c344476d8246350c15d8e028e0b0e8c3b6434d877a008c1a68704926b24d44cf4867892a13fa42fcea310be0fb44334ea387f60fd44ed4dcb85fe372a750c2bf133d21761fc83ff10b938860098e20838b0c040e24e9f82de3a7639984f89d370c143424757895613543ab8dd499b712fc2368cda9d33011c6ce817e9ccb29bc6ce888a99470c145874b0786621a6a0cbc59d032d01360268b068657328c195469189761a42547c201151d2bbe2578aee826b0bd409a426384c6399274bc2e90942161416b82209093) (q (ReplayFast.packedGroup 6 0xc60188e5f022d1fce2d68cee8f4314c42ba46a1864e0c1426686c6801f003c3504773801e1fca363c00f0d8d1d2e007874a8eb3003c3ac4763801e1d8a0cbc00f032d1dae007876a8e67003c39940fb801e03ea10bc00f042d1b0600786c08ccb003c33245f1801e17c2045c00f01151d7e0078e4a8b9f003c2e74749801e2f22313c00f0c4d1ac60078e808233003c08c468b801e39b2096c00f0259178600785e08bbf003c2ef460d801e2a02303c00f0ee5096e007825a818b003c0624599801e2a8228ec00f1ba11466007888c825f003c0974515801e37e2287c00f0b310eb60078df68213003c084436b801e371a0f1c00f1a81068e007868a8343003c28e401d801e00720cfc211036d00563a48686801f003c00a86730a2a143c0d0819f06d60cd42b98560801f0054303800e803303a411b4015801e0c0471b85850942068c00c8191002907563af81d903ca30a200ac00f060238dc2c284a1034600540ea85190c1a091c12487a083af075c0f18bb283db072c23b41d583261ac20e9c3ad03aa32c40e98bee83ab07b40ea8bcc80db0c2c325403f897e36aa003c03f00da001a424c25f1bc120ae29b8557072e15d2413c4090e090c261888308903b14cc2988522842b09ec10a413f801a002409f47f382ce371c74b47ed99fa0f62350c32903f608dc0e08673061e1a846e381671c851a861878673065207ec74b8d290d411e26620814317a5195622f86548423000410845ff896e17fa099c2350265006e25f801a805700ac3c447e986023512158c32105611dbe16e876e8fcf068461747e380022bb23ecc00114a51f3e0008af68f630ca462e47a7861a3a0a099c55f0265173e54085ce8aa3058c2a8478180022cba085c25d021507a600081e88ee70cb4575476f85d62be23b5c7cd02d2059c1b7808b003a0d5c6ac419789d234c40cb86c08ec713a436086888eb313a43a5c305064e1b1a39fc2610c591b1e3638d3c8e0f19cc73f464783f62a62303c30f0c0d069604b8b168347068c0d28675064e0bba322c6731ce118363f487e30d461fb228cc5190a1e068c0cf821b0e0e38da293c527039e07945e1436b86d6003a303c5ab1c6d0d1618783448a370bd43ef4015860206842c383231c6e0dac5dc8014879b1014088420b89b2350a0dac46d036905de2688176801f003c19187e704821f62104cd0b0d9d029e21483cc8033207400c8826803711cc6d540198d4a20aa007c0190a2a143c2b9800f0fb206840d1824d04821e9c3f382370472184407486068033003c00ac1a1033e19143068af6801f003c0d18015034a006400d83050e960bbc250801f0b0a0474053401b8fb2006c10481a3002a069417781630ec6007a104c30305fe006c39f87630a1e146c0cf86470eb2082c1044763801e006407680a084130824603401b803606840d181a5033e381c17747598cfa209a39fc4a10e7e33aa3a7c1db17790a363a7828c8eab32140ed8c9e8e7f06840078015033e0cdc2b08d7d00370bfc3f9833706060bfc0d0819f0036149c0eb81ef1765006e00d800f022a06840d481cf03ca1cfc5ce436b834606941808e3706d60bba3a7c1e5039e2f3a358c301001e068c0cf80190d6238da14bc651052d1d3612b8de2836b12fc0da474b82c619cc1888cea8e7f1f3c07f87b089cb13946f4429784ae0a5a39cc5970e723454245849719ee0b542c1473985a20b7467b848f0b051cce5508d2a8e3f19742fb45f1865207ec11e8163061a0bbc12f82610be20234580471981a62de45ca80dd17ed1c2e040807f112914ae11e852b046d1b6e11e8e130189004600880090145110e26c84b108d6110a243c66f096a1af2100c3c1090e107a0cbc201032d1b1e33286888d83197432b851c8d5f13643b845f183f617c2350c1fb1a0a17c611b8ce90be2086a03cc1fb011a030c03c469589ca267a349ccff12a11a06701817e8cdb0c2c3434111896e041c0884529824a14a210bc5e30bba1472108c211042e0bba332c55b1a7e33da07dc57d01f5195620284d5088d07ae26c81eb09f1077633481dd0cc90f5617f83d48b9300c42e44653805e0d6a326c6790ce614c42db46458002079c0ed8aec8c6b00040f381f314a518ce33b86730a7e191230fc0fd166d18360f381cf1621152e2a58b4e8c0f0004306860715f518361048207153d012601480491b41181e1058a828c03073c0f28a568bff04040b745f7864e1a82045c08b199517c629e852a8bdf1d5400f45a9801a35ca2c9c7250e3115ee190857a85630b041584591864e39222c3c3230af115fe17c8b928af70b04058456b863e222a2b0c71f03c6079c0e78ca68a9b02fc11d454b8002082400245499d1e00122a1c1e5039e079c5e54527990207645da423f880a040411f86be85470bfc15141f588ce07d2292c4d708851486074801e8a3f000417582d90439053e0a78c388a0f12c4221450390be0fcc42e449997260404669434986620d22248c2d519c9110e27c8733026910e636d84f8882f0c6c7324401857a06a412b8e6887cf01ec74a43df866a0bba1eacb0306710eee2d48ca087630c3c2d58684822305c46bb8420812b0254088437389920d362d58dde86971abc13543498bb208f21a2c5ab14f505de188817685470b0464d428b85fe0a2a146cc8b03b22f02145c2590582) (ReplayFast.packedGroup 6 0x168c2c947078e0e20a2280c7070a0220a2383c2990d4a361441645938ffe15bc30e45018a16142401f833f060a328c22286b10c5e0eb440281110fe1113626685af19ed11162d18e9a884b00fc14c84b102be0cfc19e867109ae12221dfcea5077d0c2601f829909620cfc280844482530a6426a833f0251041e14c803f02e2041c369872506110f1e1d18d4882fb05f439486d902e10f062068af0830f172c39c417d807e0cec19f8107084900fe01f817d103d04be275812f030d04a60948a891a7611320bec7bf02fa11241e0882902fa0f04387859309ae19c419d833f067a1c1c40484ad09ee32842c28189077e1f1c1e387148e1f118c40b459388c620a44168593102d1126233880e87831a941e084d90cde12bc0b0888d0dba1aa422486af105a361467f87e48bd3205c22f880e82fb05f414c86a502fa0a643df882903121f1c2f48ca30dff1a9c41045e99012058426b8671067e0cf425686bf0e8213e41fa8449831e1ea2184c33b067e12ac20f410982c630ac1b783a9021105de0bb84d11c120c220bec7bf089205f4414882d0ba313443ac459389961d6225cc5d10e3d05f60be8816890f13441a34449905a0a643548d8510410f1e0b086be82fb1efc0be8125078105f614c817d0f7e0f060c487c6859713243a5417f89e21a820bec33f09aa111c39a86e502c205fc1658965095212b4257817c871313b4350417d82fe0c6c70e817d105a02ac1a387eb101613b4688434789da1d2a14cc03f103d06760de829881ab0cec19f833d068d00fe06a803f090e0cfc0c8819d1036200c0c681930f961eb426e812508ca111c39887350dfe1b94523817d153a0fc41fe80ab0fde203441284e31c3106760c687c70d2a193c0d1803f090e0cfc0ce881914f20494224831b19fe1faa0cec193079200fc0ce879f1b0a17a440a824b0fc106760c986950c9e13743378161067e0cf4092844d0e5a1cd435e86e5097a1dc206ac03f090e1ffc40b8a57124a06343e3403f832606741c484bb02be035401f846d08ba0cec19f833d0f3a0634080878f083e1c8439486d9148a2e4c3d582c714061d521c4c19d01aa00fc236845d06760cfc0c9879b0f3a12dc080841f0e521b64522857f0f5616d43c8434789660f042c9841e833b03540c881930f19035601f846d08ba03540ce83c70972201452387110e460d1c1c444b9878e067401f846d08ba12e452387110dfa255c19d833d00fe12ec1e044b989721c9c0c883470f7d12e61e3819d007e117452d43c7833a035401f846d08ba121c3fc87fb078e1c3c40043c7896600fc22e833b067e0cf452a803b0b0a18bc4ed419d81aa033c243819d078e1fe43cc87fc878f0fc41fe8806833b121c01f846d01aa06742f684b9078e0fc440581911a5a1ee43ea83471aee15fa1e3c0d5007e1174243833b067e0cf43fc880113e612cc52a803b01021614317899f078d12e6243803f08da03540ce845d09721c3e4b081910f6d12e6243803f08da03540ce845d07e225841c4c1910f71067651f880481ab00fc236880f007e11740ce8961033a00fc22e8487068e1c9c39486ff0db220a43ff8ca3148e16d42bf80d4868f12dc01f845d102106760c887be81ab1f5c1fe87d0807f29c42708487067e0cf43d18191007e13fc0c981b50952130c0c6819d02be03543c787ad0f3a1eac26f8671068e291206ac3f10f8a200440189ef09be0c7c17e80d4833b294c3db403f8f4629c419f833d007e06340c9878d0f1e1eb40af84bb09be0c7c33886bf0f6a1b3c0918a6f0f2a0a8c3c9403f8f4629c4270818d0756263425c803f0f860674417403f875612e419d833f067a19c401f815f00fe0f0438a871d0d7e1b6426f88470f9100fe338848706760cfc19e87af0f6e058426f805b0d7e1c3c1c4803f08d21eea3d1ca710756121c0d18193032212e43d187990f5220a40ce87be8f47121c3de87c11b0a1e8a3e0c3f11b0a1ff23dec1a3075612e46c288230f461ef40cec33b067a06721d2c3a5034112e625c87c10976202a4b2c33f12c929e640c8465100129c652e880894b71bfc5234a5788ca205a529c3f10f19291e19d805b071128fe1f887fa9407137c35f49f786b60d640048de493e7121c3fe88011a5a1f423a3c02f0e8d276e1df899f8b2610723ccc3ef07ee1e624c6c4c309fd2596446872d088d258625e833b067e04040cd8a4492bf1c8420e492b9aee2e4a408c33b067e24aa243c18d090e1f1a3d7c18d03221eba3aac1a30f59121e24384c31021121e1b188290036205c40784dd02c20cfc19e8461090e1d523dac161067e0cf424486e502fd1d5639687548ee31e343b887b50bd237aa06ac161067e0cf424486e50db2060406a8172897312f425c87b8902320446d54951867e04a422387350dca2a22408c47108ba205c4088925034620b2495c101083d249626e87550e6a1b942b5481188e211cc492881708ba13744958951102212f44abc1910f7525460b0833f067a121c25b81910f8124ae26e87550e6a1b940b0888d0596222a492c471124a137440b49258e5a117440b8755867e0494223447d80b20afc0ae442785fe358a211c42308fa109a0f8c1f10ea9083e10781e8912b18ec0d04547808a21da169c1fb05a6097c10e854719d1223619e833f0d79217e027871290bb268450986311461))) (q (ReplayFast.packedGroup 6 0x70c0be4801838207823ffc1e904351f4633987fe85430a843e847ff899230aa3fecdf50ae512ae25684ab13e91b9e25881f48cd714c471c418383062b2c18086e71722012c2138cb50cd6355a097c915168204ba3fdcbe301ae30c239fc40d0e7d04c648a81950e5a05d409888488e7f196c39f47f987ea0fec4ee47bd99de1ef410e47f79c8208823facbe101ba30423f8c5a115711ae673e86b88fdf07ec1808d5719dd1fae2848c8c8fcb24540ca47e1830606522dbc32303f60c0467787d701d616da3a7c0111a49150e02c85428873136421c86ae8c6b18d453445438a861d3c5d947dd989a2f840a18c728fb701640edcbc703b62f8a01bc21b006e1f5e110853d04351f5601f85a08fa32bcc0d047cb84ae03fc739474b8206119c3a584f88f930e1c1bd8bd68f8f11ac0f547c588ce0c223e1c4e91bd11ee63dc825a86a706bc2b783528e9313343a447c18bbe065a3dfc451015d1ef60198d668f6b1ed443747bb87c2113a3dcc1671c09171e2e3883701fe215a0bbc1e302ed1ede0258d0e8f2b1e5447c402187fe00823d6c2350f5906ce24681b28f6b21fc31888588f5f119c43747ad84b20ad22d0c5b30b4206823d5c40d0c591cb6046872c8f5316ac67447a388ce28623cfca0713d60d0c50b479d83f6086a3cdc12b03861e6628e851e8f2b18c4472479390fe1aa443c479192121aa4483478f91021c76352887e8dff242c312c6a51211150643483f310f10d161a288830d5221f21a2c6a50d4e21ea152c78f06a20a941a684c909260ec42d583050ce60c9419c871d03f60d145b082ef0a821892152c6c711ce1d4c192816506a20c1433988630152156c37f81fb054a1fa23c7c4f30d8e06523b8c13513391b1e1a886c709a20d343b888708f1b04ac01f82398a3208e23b8c24d12651d962cc8764868f0d1c3a9475583f61e9a363c19110e21b1c19387531d091b1e0c8835109a21b1c50e875394461a9c513474b9a6611f2363c30509da1b1a39ccdc5135d1cd630687338ada186a20dcc171816106c5fe473186ca0eb2009c01306e11cb604c801c8e3f016415f815a8e2b16c42cf81a08d3b143434e470f933a18c4508470786622bfa370cd750ac5189e3548e8486a30d44512459b8bb618642bdc59b0c3500fe33b8d28800f00fc003451780f614b21a8c2990af61c3c1a885170c4e1b6e2ed8d2314b903c62d680f08c4f0d4414c85170c4e1c3a34ac7530275189e27186da8a2f1c3c14c835110e2189c28b86948c4f0a64387835110e2189c34ac71f1265189e2d686190c3a154c2608a5d135e11dc1aa85748a2f16b430e84c114ba0e644d743c988521c121a8c7070a2e0a643878871117e0634260867507921a542f185dd0dc223ec313860706a226bc2d98a2312e2091449946278746138c2608ad10c4e021c03d88470d9e33644b88715138d1b8614c83c90e1e21c445f818d14ba130423b88fb0dc2181c3b48355135e16cc39646e1879217742f186950cea0e8c27184c115a2189c043807b108e1b3c66c86e112de1c544e2472d9d221cea387c9f90e1e0a6445f871d10e2158c3678cd9031a139419185db0c36186429888fb0b3616fc07580ab0bf6289a2cdc585094214c418087e903f635ac2c3859b0ab22b540d0867702551c7638e88708e3f090c4b8471d848e25c238ac31715251c3e37f870799fe145a37fc87114461b861258970896b12d43188e748db7176c70c885f0c350a961528d068d7f0cbc0b285ad060e07ec53f8d8b15a6147c04e8519021a1b6a2f4c3170b27048c2c1c1011d3115ee0c882988a2f288c3518a268a0317ec37080e4889316b457e4425813e0f1a0eecad303b910763528a26867f266c09a88bc842f085c5144299867e21c414c8e84867f0a6419eca2506771aa45114309824607aa14cc2991b0a289a169c5db0b0d0a6650e82178d4a2892028c57b00a20ac20bec51d05a50506268834c825337f4524410796a2350a06ac4ed059500fe01f829909620cf419f80d5105a135c0af86710d7e1c8421286d9020e14046518809067629243ed834d07621324317880f0892107206ac12901aa175c41040d5864e04a408380d505320c243e384d9042e144c28b83bf0ec6203c2f4881702fa254472687f70b320502184c3270252041c06a829909e205fc43182cb1012193c2c983f30612113440b430985321354184444d8bba1d8a094c0d5089a160c280832701522afc3b187330c9e1f1c40b81290fed160e6c28107194600fc4168809084a1b645248d610fb511362268dd90a0320b437f8298889b144428b81070532328c28a87391d36377c317848f0992160c0ff8593089a135c280459388920a62280c03f053212c40af833b067e0cf422686710d7e257c407444d807e0a64258833b067e203440987dd083a35dc52443bf860a1ac206ac29901aa13dc2858509007e12c419d833d020e0c14358880f02fa3a6c2c285b10b5e1f6c1df880882fb00fc14c84b10c5e0eb40be87f4820f1c1c2c940d581aa1c1c06a850b0a120c1422286b1075a041c40740d58a1614242c983050d62203c06a8e9b075a041e08387f481ab142c2c98509060a1ac4407844d007e16c42d787db1012021408080d4889b14042268593853220a43548820889b140414c830510420fcc22688088a030a6428083ed0e0e) (q (ReplayFast.packedGroup 6 0x1a940ba8525031e1c721eac31d0ce239da0bac18f054904660ba8119042a135c3e5881107aa20941218892904b0fd43738243125d0f56182816507a9204608c86a50a491f2e06788e68a4b090c4a14215810201fc44941b383661b3a0bac31d09ae1a3c33884f302ea1e3c046884f107a19cc18281f914920be40af86d10d6e0b3c3a18255042a21040b2832505de14943d784f90c4b0d8c66e452589921f4411a8076842b05e40ca417589ae062c0ba8625110e149448288f9042a0fb41b188f08a4b0dcc12088d882eb0c742928305102205d445c846710460fb43e5481189e62044412882307da209c12083631245209e1a683b10b5618bc30c861d0ba6173429983ad0c9618840d986cf0e4229bc4ca81010bfe0edc21141b399b20d8c70e847b023e06ca412c36315d1208e26b84f309f21d0466c83630bf611ec1b7836d045207246554811860a05d62648cf70d0e165c0ba45258d4a1a3c408852507da20861b1802490231a3c1b1844c8a4b14940f582a30246274a10ac50703061b9c47288d900f616ac05781ad0429202e3178e9a9007282410f89bc8ffb063c45947f1831623da3f2cd8511991f2e1b188ac8363119c49741138c86044c0d847a9912e292448647a787da0fcc4f4479b9076292442645f38be601fc04088888be717cc419470b8e1620fc04288508eaf090c12589408eab119c4b5892f048a285201bc30d006d15061d187f0804300842a0419f8a7a067a04ccd8f01310d4e2d383528e8f0bd43e544278642109a398c677104d0a5e18c82968233033c08c472d861e1ea2313c5ed0c4d0a9604682a487230e443a346bb819e200a35cc4630ead0a5e093829687f327741fc8a0080ef01dc1014685830e0c2c20c83ad091a1a142d185150d822bc22f5c0ff1d31172e65085970e6229422b0c0df0569106618583ad0d0d09861b189e682ef27443e28a148213058c26882350ce604241b6817683eb25cc3604183895a02140fa417d861618fc34240c389ce1f4467040999ade03ea046c08d060207ec04c817d0f86030c1518e670f1d030e046817d09e610641808323067207ec2ed8ae10a26030c161417d811a026467f82d2825f07ec0be40f189421aec74b408d811a03c41b980991b0a1e3a078c0f1011a026427982610132060c3d7808d054613cc20c80f106020c940c4812f06721e3c33985b50b560ec44b9855f04e618e40578ac916ca2eec1b4847a830703c4046809909e6060c130c19502821e3a0c1c4f301e2023404c830103121e3c2d583b1100e060c13087e51afe0fa446e4261860239620c1c301064a0ce40c48419058604dc3f2826103061872097cddd025d03c66c2808d81be13cc20c830101e202341eac4c90d0e08d40bac36d03c5023607885b5060213cc0ba83391b9e0b7465084d114a21e9c2d88219011a36442b083d50ff905d60788099066a05d4169457b8d4e21e22afc78104f61a120bac4e7043e05d468a41cd995a00120bac2c312e605d2097c915039a04ba169c8790d4e220211ac6791c2103c604c8792813f21f41f9886a8133046404c80f10232200c18083230fd202640fd809f01860b0c3cd811905a60262061c32303f629fc28185190af5027e01f8ad30585026608c87e903f60c0427980990186065401bcae5013e00da061c6b90231026608c855f0192032c0618cff100613cc11a81950fd20c8c0fd867309a229443228755032a02643968ac504be0b0a2afc11903c235ac2af86b919fe200c19181fb060213cc0ca82350ce6328426885ea846b094c408420f8b96083a08cc363104201a408c85b5101616b46c28db10ba6187411a85750a6e15241fd802490430d8c0348119101616b427983a31b62174c30e857501be1e5c29b8da50a9211ec27b89ce901704642da880a903f071c6cb8e00842b0c042d583b1044202bc16e82150671206e5048a3d0ac6233240cc9070d4e242a40bc97f0d4a25f2130c301064a0ce472c861b0c320134298856d0542098428e47db8d4a149208cc7db0232204e30d86190a620d8c1b68574902328dc3528a388fb720443ed42a18cb6198c15047f9935639a446647db8042037c1b185770fb517ae00a87148afb15f42a986110bd5060e1908235177215bc28f860d0306196c130c261056904661f481188a4b232c4d4852514791d8e4f386a913d5140e28f830115620ce2107c3270ec504ce3528a068263119c4fa4119860213cc08c8dcf0fca0b0c098855317722ccc1b185748263204427983010232373c40187190022065419a81310266396410785d30c3a14741098ad2841f13cc1808dcf0e32200c0088131032a396419a820f06c6140c2a4444d88d600920bac3270899046e03f8c0a823313cc08c85d3023618443fc817506c615d429b8533038a2aac161836f02611fe638c882b015d046e40981190ba6200c180861d0a3a084c40a87f902352056190803e8237046430e881302360d8c10c80690a91204e38c881186c601a2257c4af095a281a3fcc3630ff1203e3d186a508ce285a08cc1191b1e35bc40580fb1941046627383270d120c042f185dd0232202a406c46703d5202e123880992fa1aa44bd480799ee1a142648df4900b285c3548a1482fb07040be85ef05dd17c60f081c10be11ef60fd83010f79200e25080870d77161435d417d84c2) (ReplayFast.packedGroup 6 0xefc0e182c28bab1754399475589a232840328418825f000409742fb949224f2083c18f020d07d60d488d8823302fc68141078162041c2f9811919fe242a08cc68f1031041e05881070be60c2467f88cc820f1d5405885f3020e0bec08c84d9016207d467f8128863b24f40c18a1483eb087c51c824f1289046605882fb09b212b418e81190fe21e9c6a181f50e06336451c87a30e820fcc27c411989b204d43678cd91a8627544e884e905960fcc08c89c08f4f12b44d589a7130a13a416583f302460c5c4068994863b07ec191830506720adc10f82a3001e02ec0748521043619140d382550ff10bee191830506720adc25686a70f4e274415182fb134e16c449e82f501fe1b54369808503521bac377831c8f4f2d1409186dd0dbe1b443668a6f134e1c0c50a846717a10bee151800f134e02ac71e8134820f041c67f844283ff0c1409489450f4e0a8c17c80850daa1b4c4d586eb0dde03fc0d482fb0ff106c60d881fe8b6329bc524891a86d70c146a2832303f60ec42d587a91c4d04360868b610b0a16c42508abb15a60dac05d852a8fe327540fa89848f8b29bc52488ce8f5316ac5b047a785461e9a396c00f01d21cb23d3ca6f149224722f5c123062e17aa3c6c2d51bd91d560588cff0dce19ec35284428dcf02c42f9c5db1025163e26c84f90a0e1d044d58cd9054620a2281c2c11b3d126619181fb1bd911160fd879d1d2e1f5c000878c86131a9c46441078d4e28da058c0b112ce041c27480b1095a140c3ac82cb09a2163c222808d0eaa17cc24c889b061225aa24cc3f307ea214a222c0b1020e163c281875909a213a4165821f088a1b9c3aa84990316238224cc4ad09b2126427c46e78b1e02c41f683f306c6256a222c1f50889163e6c281068a07041c0588d85101112663a0874319b21b446a187a8820f02c44b384ad01621214083808d10aa0934489448592f61a9c4bf41078162062c0c78817060a25fc44d88e1020e244c0428a4905f21b3c36a86d319b21bac3778b4512a60c84151833912960adc0d480ff063b09ac17dc26f059a18bc58f820c820f0c7c26b84f306e625ac233882703d6141c091894b0546254a058c0b1095a041c046892d048612b44344175895a12c44594107816212b425887fc8163041c04680b102e909a66c282fa8163041c0588269063a090c3ac84d109d20b2c0468483836224bc44983f987ea01fc184c1010dce17fc24284830daa1b4c380872506110c7608380b104d202341218d850ac109a61348d85048a21e2184c3c510161082134c08d109d02c605881070612090c13443098162041c4404269811a2512107c58f147505de4a386271281041e058810702ee09a41078803062a1fc427482cb024604c40f5836307f109a60588a0902ef05dc18e810704d20c24122844503ea1262184c18b120d05de18e84e9020e1d64268821f059609a418d817706120fb41f9836311550c2645487c5117105de18e84d9043e09a4083817707da0fcc22281f5127a29243678cd91a860d8c4d9417789d20b2c22281f50636087c0bb82450eaa07fe184891e83eb13a419386890cba195c3ac849303ea1c540ff8502888b0c9c10f83051cad0c76058831d0316242a18ec269020e02c418e831b088a1c0c15187a313aa048c0f583f31471111626c89ab088a141c1b18b96888b0d8c3d34269820e09a4107c4e91a7a083c2d18d1d0889202e2c2880a84d302c413488248253275409489449053350c4ea482584822512134c10706e60ec42d58269104725cc408c6390c1a18623e5c9970f8f040434042699bea18741b18d7e820f041c13482fb940e1aa45004269820e02c46c28a0883670bec2c7866f1492021436786d519ce1bec3758268820f06cc083876d83161e422b0c9430d5224f2083c0b10366110c27483270d12193c10f81070eda0bfc26c856113a51db617f84d90d5227442b0cd4302461b7c19c86f7056e0672083c4d90ac226a408389d28ac3136435489d1020e269a221ca390d5228f20d9c1b31b0a110a24cc18b11b1110e0c586fe84c313644ea8129119906ce05881b31b0a0c6c4ea812304c2208218ec18f119906ce10f82a3031e23344d584d906c62e5c01283ed0a0d056617c84988163056404680b102eb21a4121892c82b302c43538a0102ea062c05888f7088613dc18e8159048224b20acc9f5060a05041a683b10b5622cc30e81010a6606cc4de8b4502461b7c36682bd02b106ce24984f306420a8c19c898f054206cc09a431d831623dc0b08305063a135c338870306e613244c7818f125a33dc34382f3116607e42cb80ff026a078c3b686cf137a336437d83210cc6387412a811f0ac1110e0588175031623dc22189f508ce208a221c18b11ee1c0c4c7818f1166110c1b189dc82eb1a9450380b1816205d404686a70d1e172e1698525848624f21d4c6a70d4a28da130c3ed0f8d05d6058831d09ae1a9c3528a3704c205d40c788c882eb0fb42358507134e1c0c0c582a302ee241a08cc4670a0d030e15e819c816304640c48119063a135c22081750282063c08480b10a4a0fd412181b1087102c665085a30b2e294426881410606058c42087af0186106405881eb0b963372058c11f0246216c19082c10cc602c2061c86f0186192c42c83a90206080c3b6881510b5149612188d882eb))))) (q (q (q (ReplayFast.packedGroup 6 0x62c05281ff0e0611d424181f50546199c60e8651049a216a0ffc46309ae07fc449824d107907fe052800300ca12b427985b119ae1b443a184f907ea337442c81e301fe11d40358bfe825324cc0c5824d10e102f6001804d00ca0d8405e806501ea04a446641e3860a078a094c4ad060a242c09481ff0642340205ec003017907d604080d8817b118c07a806509e607d438182a308ea06b43ad8667017a31ec2b586510a061b720fac30508c612b41d984f907da07d444388a3115a15ac36f86cd0dee0a5c454832106720adc18e81031172078e2648ddf0d0e168c2cb86370e6a078a0fac305095a16c436786d50da6336437986eb0dde15ac46c88e505f2021407f829711da0c8419c81f5056e09821d9c7410e863364368856b0c490d8651384ad126623ec45f8a49010a1b3c36a86d319b21bac3778b45138e0c8417c830505460ce44ce82b7035203fc130ce6904de0b34317820d0b0a3a6a032c3bf042e118c13084d5031201921a9c8cb0d4a2332032c4ad06a601944664353895a1a94465806594921b443a1806509f109861df821701ea09840c7824d0f1d098637f835306c20a8c13043618d4a15ac55288ca86a7118c2568353119a09844d58a6f01fe0c8420b85070da6205c1fa86cd0f1e0c746f682b705ab0b5419c43538d4a0c7c4658e651351085e20e8216809b01341b0835302ca062c192830f0b5632842798dcf00060d3426484750dea0ec431783b305461ea42af81fb015e207c5b28bba87670ecc1fa883d10de0f3442c43b389aa12b427c83af11720ecc45143af8e861c8c368874114de0b1c4ca436183160a921a9c4ad0006062c1a8878f0312135423183f509f21d0c368881b08c613543c784f90e8a1b3435287db054608d622189d2812312b462a8c47076a13e2026c04d00060d4c1a684c9000613cc23a86f5075e242c2d58ca1069a13241d8800301ea12b42798125080604f463c819506d608d466c874109f20ee41da861d180631b4299809106c1100e092834d099216ac650830f032a1cb419082a306720adc20188bb113a229418d81030d01100e0928403058a0c6c751896c8807049473287ca875f0ec4317834d099216ac65083af11f2221c2028111104623921d7c3b10c5e0d3426485ab194215ac36e86e30f1618642e18d9b075e0a8c29f43af8ad61b7439184ad075e22e473d88a2875f15ac36e831f095a39941d3899486a716ac1a684c9076203d465084f308ea1bd431788bf1422040430c85cd0ba60eb42a7899d00d61b4c2838c550e4a0ed4211404d8006013211acd4312aa222a026c0f5095a1bfc1a9821708c60134465858f06a6013446586ff075e085a026c6ff06a6085c092846301ea12b411a83f50f1e126437f8217024a205c18d841711161b8c3c589a9054604f43338a3d13a619446cd85c3045608b430d8c67009a309a11ac1eb0a0e0c6c18f8317046a275a1a9c6ff01ea12b420e86a508c60d4c3f284030b1f0c8c0fd818f0bb608f43c780ab07ea334427c440381ea1bfc20e86a506a61f941d7c12508c612b440b831b03d60fd40c7878e86a710743528463095a163c1fa878f06a612644bf4353895a1a9420e84630b1e0fb401282fd024a19bc0b0831b082e222c74c89ab0dba040415186d10efe2864333817306a60ee41d786830d7a18bc2018af10e6a173a240c5b9160d0f3e38188d080eb077403a820309020f3a140c301025a0b043a84237860204b41608776835b0bfc09e85a904b20b04140412d8cea0c1c54581fd065a09640b28af3035e06b42cc812d15521eb41e741c1860207ec11b87b103821dca163c15f080a2e4c2ff8101058d18964438a6f11c9153e3b888be8a7f1904281c8a9074e2702221c1270161107e1298a38858f107c163854e8767040c35c43a78e461b4423184ad080a04042ff8dfb0766107a1c7cd6b0b0e1ef40e18714863b118c70d4235935a140c4c040bd92161d6c476865118f5017e05e805f01dd02c602c82bd02b5000e0588003046a33fc50442358dce000c112c6a71401041e4598a6f131d000e083818b0886000a032c18b07ea1e3a001c0b1020e062467f818b011a000c0b284ad05a606c40328225119a1e8c1fc8a18844b135c353831d0611019618287d109920e9c6ef80650d61000e08380b11482047c1b185db019614fc04687c30bda0cbc0bc822709e6062459480a505aa0ce415b82250e162e5c312823508f6306c5fc838f0ece1b0c00180690ef518965cb83bf119a1e3c0128a490d96394a112c4d70162176c0838e1514820cbc59482d50672089430a82b70312047c1b1853f011a12b4312823515d2120c27c87430e8a1b443668a4902b620f402d88ac8c4b0f7460f4483895a120c427453f8316041a221c3f50c4908d60b284c9046a1ccc70a41098a7614fc74d41078212041c04688d9049a2102084c0b119fe04220bbc4f3127e05da1d4c24d06d32514353893c83630ea4221410986d202c408387af049a02344a283051a8a0fd404684ad063e04240d88703058504262798195060a35141fa84d9011a12b4160891b0e96042449747af86d2041c04687a7849a0efe4a286a512850da608382d3020e1894256808d09e61e3c0ca8ca1109e165c440831f0f4e216c09181eb0f5e3a341b483be8f4f02341518dd710b206a400247338e06) (q (ReplayFast.packedGroup 6 0x49c3288c7b18b204fc34f40d580ca035402688b30316118c083898f10d21b4c07f86cd08f90356032804d02ea024445988f701aa1c0c50481250ad61b7c4fa86b50ca90356504831f1cca263a048c1331411019600189f9009b003c0c4806507e6000c007809101aa062c0268109014a13c416584f30dea11d424181f51821060e3958b5680cb000c007809101aa062c0268109014a13c416584f3180a11d4032883d07ea2244608406589e611d4602819d09aa01941fa848305f20cfa032c4d5095a21b4426879b010a060c36786d3152a01920cec4ad10e20fe45074109831613c416580a902ca12b415284d508c604241f984f9033a094c41e419d8e861c8c3688741075e0b1c4b98b1b10de092c4b541099192062c152846309e20b2c256810907f22852084c18b10f10356001804d079a003c06a84ad0ea60da404f84d514921b443a184f907ea062c16940d580060134048800f03160354353841f05a503561e680d481eb1b3c03286d281ab062c15284d5095a0b4c1fa84f90e821d0c3688723013e29bc16383ec813f0c244664091801e0624007804d095a000c04f809107e61aa407a80d509aa118c27c87430da2158452488ca81eb1aa41f984ad09e6062c14c84d508c613e43a187450da21b34231818b095a232c3c98a6f0d2226a407e828104690246007804d0006024406a84d508c612b42b088c914921b443a184f907ea062c3c940d583160d42048c00f009a062c04884f30006003c0c5829908c6135425684f90e8a1b343a184f30006003c0c5829908c60c0404f80a910c6156c1928165009a12b41d9879303ba0b8c0fd844313a20cac3038281025a0b041578283005700ac0e8409f809a06c2007c09f001e121c026809f001e1e4406a83f5031e1e4a06ac003062602f2048c3f50f25003e04f804d01ea000c007809101aa221c1f984ad0212135423184f90e821d0c36887230f8a292416383ce8213234c1228cff11b5035646b8cff0482237a048c003001e12b426c809108c6049406a83f309f207ac3a182c50da204241278892821312b452485b1172607fa06ac003001e0244092846309b2035408482a3033a1b7436882fa821304241d3c2b70b210cfe25684f90e861b4420e8b93149207fe381892e8123000c0078a231266091467f8970801f12b400788fb09aa118c48383f309f21d043a186d10e4602443818887058e23e2048c463095a135427c87430da21892007c4f30b220adc25684d90122118c092833f07e613e40f587410e860b1418d831719b21b4453b80ab001e07fc38188a91d4627020ffc8a90a0e2612007c2c1001e07fa19fc4f30b2202440928463056e0c1419380d502121c0c4b982c108ea317c09e8add18ee157c18ec1e718c1035619384ed19fe0b2c344889b01aa22da084c1090d9e1b4c66c86cd11160c7418d80ff19fe2522084c12508c60c9c2568a6f09da33fc16586891292264c06ac64f0636338a007c00f03290246256809107e6136445f80d5138e082c18b81230dba07ac36886f50e061dc206ac8bf0b220b044ce850701aa1bd2048c591180a22f426c82b7064e13cc2768cff05961a244b78475141e0c6c08086810246271c16086070d160cfc03581090da21d0c04840f5809a027c07a8003074e0cf220ec4ad09f21d0c3688507149224621d3c5610f220c4c1f98cff10120c6c44586dd0da229244644313824a118c256831303d506766a1888b06361a4a07ac30100060cf41938675095a1e4409280f507e60ce415b83a70dba1b7c37b83b3054627442768cff0d1225ec327819c87671b444648a6f134d0e9e44583138636070667f880881eb1e44092846309aa12b427981eb09f20b1418d83170e821d0c4048cd90da21fa453b8195015607042db8b131151027e02683a70766107407a83f5013d03d600181b1017a328452885390b760f3407a84ad09f21d0466c8819111629dc189831b015603ac242441d809a0e9c00180bd079a12b420e818f00410ece02681b1074e000c1e680f5095a02f41d983f50912027e0c7809e8913063c2bd43b3883a13e43a08cd9103219cc4458a771a860c6c05589d50be212121d3c003009a06c41e680f507661d4c24483f3147220641f983a6891312b424484f90e861b444668a4906d11226256841d9032100e092831f03d50ece0268819000601340d883cd0766000c0d883f30ea60e9c51c423381fe08ca1d3c56b0dba0c7c25688c9074e39941f6ca150e06269a1e6c4630ea50ece07a8753103212b409284f903d61d043a182c506360c7c18b8cd90da229dc05589d5119a12143ef800f05a50d861808ce486930c6c3e3404d9b0a0132130c2c30b21061e0c385d91bd21d9424585a3103a185211fc3490e1a12420ffc94b14de226a094c1270ca22d5a05ec18f0d8d0196392815f047d013605e8189009a02f4032818f128a09344404065809a02f400180f500ca294431784ad031e1b1c23181290e0607fc2318671095a21044378161024a0c7c2b5840503d61b7437284890e46370a094c463000603d403284ad025207fe1fa84f90e8233642b5824d11b104a623184ad10822164092831f0ad607ac36e8cdd0e4639ec0f1886e817b02f4001804d0252289c0c584d508c612b44a288cd110229241fa8e9c825302f4001804d0252118c001806509e6) (ReplayFast.packedGroup 6 0xd1412181768503000c13c8311067d09e600184e90d4202341b5416f805605bc0018ca30056361437f416f82de1e420d2c6750ed505be00184cd0eb22062082c1a50549020e041810502dd08de6518106846b00ac11a81071946361440b4235846a003c4b3423590120e24242402b805608d42428237009a259a11bc4f10d42202211ac84b0056024465188168057062c01541878a2638ca099c6a9135100ae0158859031204cc278802b09e6008442586a11352189c4d34133805604cc0c1c9ab0d4e269a099c02b017a04b64d586a5135102f665180908057062c015407582662e4a015c187031200ac42584f100421a843c9402b831201d40c3884b09e219d40b28021005604b4140823701fa0ccc31786a1054a28dc05e8a16825b212c0c4802109e21a84152846309aa02340b280a910c6178c32786690e6220144e98235024e060c364402b830e212c03a8189004213c435082a5011a0bfc0b284f30c4e02a443188c90bc60cac17e82bd058204b41408283005609e215ec46313a219a409382bd0e623a8c4024333885e1c1203ac18710960bfc27880a910c6177419982c100ea000c350836b8f260d5612185608667061c17f833306710d2e22e8e0d190d01d62ad833302ca01d21a4c65110b5061e0c58186867f0c2c2da8b0f06d1061e048833f0d4e061c18585b5161e172a188c24305a5061e19f871d067e06c4352816509de0c4c04682a50b5a0c441518db1142e274c2e18186867f0cfc18585b5161e1d5c169433f848e1e3a18ac2a50627090c1df431187460c2455c8d0d10be185a0d2c0970b5a37bc0d243098ba60e8c398860d05f7143c1aa8da485bf00845738090858f00a46b842b587760242158c0970b5a1fb40d242af8bb211fa150c257062a0d2a14cc2c91cd109ae34e841284d30f646938355074909861048245848a1f24032424586ea0e041c18bda84132f645f0405380a604ea0c3c1290e5e366a086c209030e0c3c339824503f6367c191810c848b08240c38973048a16ac40883b0848b25d41248a2a847f124c24d823f05bd0826104818706d606e2104c1b912ea26840c383b10b560c3c403861d1afe0d34254818b031e0d8c48088c3082e28720fec2b50a660a820c3c245030e0c2c58781fd126d04a626d812883fb061c381818b0546063c0fe89010412272a0fec187048a09840fe8a3284c3061c0c782a303161c0c48088c30532367413442098412230a0c3c187126d08261048298830f0abc1228ca3060a062c0c3818f05621324343862f04c209ac45088e31316388c4d2426b84d6230c3a386ed0de2336435b8b45149223d2135c8c704d633b43a342b1831e328c0c582611466230c14c86cf19b22d1448042af830e272a135c8c7149227fa0c3c2450316328c0c782af030e09ac48b88d51252223c49d84bb063e39942f9893084d7061c0c5818f194609ac45088e313162694524831f0d9e336444585f3133109ae1828321067209ac2648ddf0d0e14e42cb86370e6614642a6426b83520bcc182832106720adc0c78ca3116a230c14c86d50da61bac377826b04de0b343178e9b0b0a083404289fa855f24dc1208974848b09145154275817e139c13a4283858209641418573086615541584245831624dc48082af037209140c789cb168a1b743688703142615fc4614245848a28ca157c2a303710a662bf8a4913e109d61d18c9d094e10342f0427389be28820cbc1970b3a16bc3e086c10c720f020cbc4cd082a2a3c3a4863f0bca065a134c9cb15122872132c5af0e91091649b824519fe25d211fc6650d1108ce6de82b483fb12e434240b983fa02e2112c85f07d508460fc81b2822318c408841f58c7214520f5c2570632391a0f1ce470d9d056601d8a550a720c14261867303260c8c0fd87e901e2191400a819104e617841c78265001a39843f7413184ea389a032ccb9198a0df45f14021809a22cc03284630006013404881d103c6041c0f5802109e2218c054855b0596059418283270cea13cc23a8ad10b7219a431086291d360bbc2dd81fb04222da462f81f0804313c4165815913f204c44c784d50042141a0bec463024a05f20f5c8e703c7000c04881d10316013408388b313f207d467f846311ee04942588225131e1c0c26a83a711ee12c40f183171402183c0f54225833a26f20fac003009a27e404881d1031623dc23188b3096207d4151898e83eb04941d3817c83c723a44a68349136d077615f817c83a301341348090833b0aec0bec23314dd05d6093812511d1056633a830b151602a416088630b02197c2cc83ad02fa14f457a413f827e227c08188ae827f03fc0808988820f361404840d58bb208fa048c04d0122282205ec3ff0d710246048804d044902460268a0901aa062406a80bd0122013400189f908c612ac47b8703031e263c43481250ad61b7c366871e817b12bc048c091009a2822048c0d5009a000c04884d106221a1c67b8597020e02f41d6818908c623dc0c7840310d20fec1b289dc820f03540c4809101aa1344083846306221a1c317804d11ee063c4c784030ad621a41fd86dd13ba1c8c73d81e313e9041e06a800301790246026809081ab05d4032810701a904ce0c186ce820f01340838a08821301640ac4107800613cc02680910e0611d4459846313ea04041518667137a))) (q (ReplayFast.packedGroup 6 0xc15f813501fe0ac407b86d3077e1b3437781a9029e001461d862f09ee01ac707815d00ba00920b7c267056e05bc1618197836e0c140cb8091031e16d4266809f06d21a1c17a813501fe06a43178c7e832f06dc10f818f032e008409a80ff0b6a1334369819d1c9a1bbc317814e836f06c410f817c835b275435389d0833b003c4994197801e22fa0bec00f0676003c512416f856e099c0b780030586063c65182b101ee087c1a983bf035204d407f80050da613dc366815d00ba20820b7c00f02dd053e17981a9057e09ba007c18f029e003c0cb809f03620c8c25883050672062c15b802f103205f40c1419799fe003a04dc44109e611d404d82670b82201407f8c570c6228da007c14f031e003c0cb809f030612c40d686a7033a25fa0d6c197029e063c04f800f030612c44bd819d882e062c40c4197831e05dc007814f031e069440481330962105c3b641338266269a0bbc3890041049e0c281a50962118c093414f831e053c0c784631b0a0d4c258802f025a062c37f812503b9053e65180208263143c30c4127824e0672088c405022104a61718130823b1aa469b4107896e354a041c4b30105041622e824481ef0ac452c40ef95d22d3206cc3051a8902e626c8272801f099c0074089811202e200ac677002902c637e87230401026e22f8a14812f162c5054095813202ca049cd2101b102361d18dd2809b10a41e5402f805e0234133800f09e60c8c6cf804d03a21544010404d860e07ec1918d9f006e065404b8e970ffd00be0178107005e099c0078093164a025404d87c31bd2321c24a849715721754026834a8137118c5928217089a0bfc07b8d44812b203c3e186f48127026c04a802f164a099c00783230546063c57f831101261e3a04dc4f3005e0234133800f054604640ca4095805e2c940468267001e1c1c37f40938246082c23780b0805f00bc0e8802f04ce003c185809101260964198823f0bce1d540104093805e02440018267001e00843aa822f090100be133800f005e024c17f83230672118c233846b100a1d8c07b833c81271c0c37a8197050100be0468267001e0254017879105fe0c8c19c82a3056e0614091820b0dbe1b340ad805d0ec500be049818f0126133418580950e06047404d83a3005d026e133800f06160474266809509e61c0c23d8687011a024c151857706460ce413d827d013606b405f80ef07a61f74082820906f20e1465e41058efa04a204dc30b023a161425084cd020a19cc1338275001d024e04a84f30e0611ec082808d04ce003c0ca82a3013601a42bb81b701261b1c09e875b02530c7463b409389e6065426686730ba20b4c04989ce812b0234094814f012a1c0c3c882a3030a082c36e86d1078e05dc0d2c8c90d52232a0a7c129031e0234133800f05fe0c8c151814f0f2220141418317030b274435489d2829f0bfc08e84cd029d04a6279808d032a0bfc133800f099e04a408e814f8b3a0d9420c410981761482082c5090a16099207bce0f04fa0d3a049c4e707461ee201bc1fb006d00be0768dc1012600ba046c267001e023407b892702121c0c0c5818908c602443c782a306a61afc18883bf020a110a084c0f7020e099c00780f7124e1afc592818b05fe35140c482b7021103de0c480f68227387c089889481ef099c0078cff03620084133800f14820bfc0b28673099a1a1c04684410e06061407b408d811a053c0c5823706a1053e133800f011a2c2c00141098f1e0efc1a982bd101e0422046c18b011a000c3638020811b02341a8817f0ea502360468267001e04a667f81b0811b099c00780cb099a19cc2758267001e0cbc0b2808d1b7504163658df2811b0e8c22b404d8c76143a017c02f07ad00ae0a78baa801f0a8c00782350056013418d888b0dbe1b3436e86d1024a118c22084f3027a02340e881a50362199c1888129098e09e40c78353020a11e463d8651147a211c03d8d950b5a09041df4105896206c408283c707ce0efa13cc0b10f1d04a60d881d10636222c36f86b50dba1b4415e8129147a29141a9818f12f209e20d2c327009a0c6c44586df0d6a049423184d509da1a24327844a82ef12c40bb408d8056003c220813d046a013418d888b0dbe1b3436e86d1024a058423182ff09e619cc381847515ba2b7c11b81a50122199c19f811d0b6a31ec0fc859d04860b4c0c7809f096215fc17c8e950d5a01ec12a828f18d2056c19a8057011a0bba147c28f138106961c484870041013602686ff1b0a1e42026c04d19460e2440c404d809a23da046cab301dd003e046800f02df08dc6c28216820b025c224400f805604141d5800e820b023419e89f9099a0d1a046c00302de02340c781a519460a8c6c2835306220414258820b0dba1b44195807b012e3a541df432b898e139c29787690b0a12843b583090ebe186a082c2a30006328c0c784d906a60af41b18105077e15fc3678cd91a860c464ea86a513a50af650b86a51431069611a82ff0636069400182ff036213346ef86870b3a0db41d641a589ce000c0c783270d42087c0d2880508ce0a0e26c82830d5223242c989d08507232c4e9810109b2048c68086808503119c3d186a7142905de03d80971d2a1582046c23502ee023411a4279877e090c3c7408d80063614651878f00063614651808d062505de13c808d0502) (q (ReplayFast.packedGroup 6 0xfd406c832f00ae05fc11a40d980ae0cac06c85b50665036602b83f501b201f40c140d980ae0fd406c8183848a08fc0bfcca300f103661fa83eb01b104de080826481b30fd406c807907ea2c2c65182430679036617c815f00ae0fe4500833104ce03fc0b686cf109606b433883f904ce0fd412182011cfa036418582b703d5015e1fa807900ae031a094c30f1cb1031e1fc809e80af0ecc063812906660eac1fa80cf014a0bd43ef86d30d9a1b5436284bb00fe05fc42580ff07ea0bd402b8a41019603641b1811f056e055c02d80d7030a0c1c53e831903c5015e1fa80cf064a0c146e782b7026e047c3f0815700ae1c6209bc3f5190602ac072805b026d05fe1fa83f1054e04de1b1817f0486060a094c3f5018e39f40dd40c782520ccc18083f5019e0fe42d583b11b9e201c063412987ea0ecc19982f50fbe1b4c37783b10c5e1d1c16f40c796ba0c940b28915026e031c30e8129039207f21ffc10d011d0fee08683ac87f301141fac18b011d0fce338866f03490fb615d874c87d717b403c41e382be0aec12b81e314dd0f9e5f7860317c50f8e1b7836708ed0f662278b3a87af05d409188f287ab269c08188b6879f130c33643cd91de1efa1e3c31f1cc90f0649e89450d46250a1dfc23d0352027a1ddc0f70767062410b43af81fe393c1d743038746138c181433f889e104a181c09907d50bce26087390a590ba62848e0a841f13044d7402b841e00ac0aa81531731083e5d28c6902a230d204bc20f0b1a025a107c20f140904260b3810904b6002411c42d78b0a124c16b850514ce008c5394239803e17bc17482d7094216143ae41bb848e093419f40bd811e0ecc12b8123062e0aec6a186df0dee0a540dd86dd09a20c0c03c80bd19ee1a1c2d1831702c2095c15c819d047a18dc33882f307aa1ab409381f7064608e21d9c123062e0aec08180591bcd0ebe12b80ff1cb90eb6022808e875314d429d861c874f27246bf43a583820924093438f87d2186a1c4c4dd024a160a001c00311690436001810c86d7000c42e436980063a821aac003126906e600181b886a7000c743434f800639e21a5c00319bd0d260018d86868f000c67d43458006270a19fc00312210cf600189768677000c5164333800628c2198c00313f90cbe00188c48657000c4fd431d8006219218ac00314190c4e001894e8623000c453430d8006260a185c00313750c1e00189b085bf000c4e542d380062732168c003137d0af600189688573000c50942b5800624c2152c00314390a3e0018a1a8507000c50f42818006221213ec00311d509e600188e284eb000c47f42738006245a133c00313150996001899084c3000c4cc425f8006268a12cc003134909160018938847f000c494423d800624da11bc003118d08d600188b0845f000c45042178006230a105c0031071082600188768403000c4b141dd800622620e8c003118107060018a2a836f000c48141b1800628ba0d6c00313fd06960018a34833b000c5194197800624ea0c2c00313c9060e001895882ff000c490417d83ce0794534417780de039c72a400f8b0a169c250800e82df14643b7823c82bb14c46d441358cee19e40d0413385a23352082c3e3089d01961308105026601941bc8cbc82670e14728412f8006278a096c7951211049e001897481ef000c48040bd800602f2062c4e3094d02f61a68e848153000c2a3409f80062682022c0030089026e1a488808123000c712408f800621d203cc0031d0900de3118412805f147c0b2832903f60c0467782ef013a023c12f80c510020072012c3a31b5d008618681630041003e0fd8329007e1464007402180f2176c007c1fb065200fc2bc81c3025e147410e400583f60c046778e970fa9000e01780250006003c00288e50042060a001c00f000a060c67f8037004a00140018235012216d4152898f07ea12b42318438812300dc00282350d5e1b74368800f030600940488df3090e228a048c005123500de002800310b1009600780050265003e6c280bd005e36140968005801e00140d8809100060b4c00780050b6a0ea2007c00f000a0ad401b400f806e0094002800f0c8e0242007c00f000a1e9a01bc0050122009400184f316160652012c005012200146518037004a205a01bc979006d00960128ca3000a0c4a01bcca3004a00140018353102e0c5409a86d30d9a03fc231847c804b00140488ca3001f0014001878e800b0014007802182fe0b7a007ccff000a06246c280030f26202400782430ac2049c152400f800a06246c281a500061e4c43180a90ab6087c32c835103a2118c26a850707f61d8c007854106a9003e001879308c6069426a850707fe099c035809a800b0014243800311cd00161938d8500061e4c3c88005054a074400784f507f61d8c2768cff0d122024327831b082e14a40d284251009003e0018793054a118c0e884d90a0e06941238809006e1fa2002cd850ac2070400182430f25000e007802f000600140998183031e008435084e91339000e002802f1b0a04b46518003001e2672002c005004a03dc048818f0b6a0afc04f8369032e12c420081ac81ef00940c78176804b00140b781b102fa06dc19384e9030a1a2412b82b90cba195c001818f034a12c47348401034e15842d081c4800b08dc0b7818f04ce003c6c2821706a6) (ReplayFast.packedGroup 6 0x5bc0b889eb02da279c0cb817513da04bc03e8923031a23c42cd895d0a8a1b8436e813113b901f60cb807d02e227ac17e84bd02da279c0ba89ed025e138c07589dd031a23c40b986cf19b217ec2a280ab1c322572075c12f03660eac0b689e7040a05c44f584bd032e05d44f68df10dc21b3c4ae8cd90646176c2fd861b0c3202ac29880eb0b7d05c60d288ad02ea27b40978197031a23c4261816d13ce0d344918ca313ba29243678cd90bf615145a280ab12ba26d42ed817082db065c09781b113d6064445681b70b6a248c17c807d02da1b3c66c81b882db05b42ff80ff030106e609781b113d606dc0c688f102ea27b452e83a3098619cc2b589e11a72113a0dbc12f032e06c44f5824b12ba056412889228367063447841b182ea1a8c4f64197832e21820bac1751b0a279a0d2c191025d05d60cb8861049605d20cbc193025d06064c3870313bd05d667f895c82e308ec30d81c3103a15d20b7c191115905862468866826f07745ff4003800604dc1174141877a0ee462241318da216b428b884682530d7466d835a823b169c0d78643155503a60b887830969031e05e836b018e18c40c888cb05ea2e4c3678cd901d225f42cd824d128503a62a28d851479031e1b580c7032222e2063ca1701d21c3c06385f312d5031e6c28a1906d602f450b84bd14de1b3c66c8545018d03a650b811d117212f40748a19017a0dac0c683c7025904760c8836a81d30dac05e8a1701d2064432440e986d613944b58a17097a02f41b5818d082e04b2063c18d025902f61b581911146031c1b589a90cfe265405e8b93025a1b3c66c8d85032626ac42c856b0a8a1c3c2f9894a818f26a44d380c710b21a8c4d58cff0496252a063c19306d502f60c6836a8153011404f4081817a070404082d3036e062c4258209038202a412f825703120cbc17a80ff02be06941f98319018e0cf407482cf0d6e05b4348807b00fa0cc43f9824481d30704054825f0412031c722833c818f069418c83f30576095c0c4832f05ea03fc0e080c7048a0c0407481f7023a05b436786f3052e015c141411d848a01ec03f8221068e0cc2074c2f504ae0fcc0d28319018e09140af82cf05421adc0d3816d0d2201ec58b8330818f057c03e81f90dad02a60c580a881030fec0e080bd010205041d8834d0c5e12a40638129050209e47358746818f07040408141069a12a41b983b10c5e328c05e83ff04fa0c2c186831105a2146c07f86d30e4a375402b83448103020405e83ba810304340b5819505be07041ff8ca3010209cc11f851b0d9e1bcc6c28057032e0a5c15a4081818e0be408681c1194605ac04081a9075d02f60e0816f06660eb407484df0d1e05e40ca82df017a027a074cd850339035618b81610df607dc6ff40b587ae05d44dc403f92161a8c48440058326001200cc135016900160c5818f037200140d8816f007e0a8c06a8019042e0d4c32784bd047a067407b83bf09be0c7c71a8e691cca1b3c16682a50f0e06cc32d86630d2e0cac2e18130803307ec3f481eb00310356151809e810b04740e04005800a1fa4042823d049e0702042c00506460ce417887e9031e00fc330865f0cb2062c0d8816f05460abc2ec8d3d01aa0ab409884d3015603a45778217047a060413c826104ce04940428c00830303fc53781a91c621b3c1648cd9030203da002c10d007e0aa4002818f02de08d410b41b1854602de15f809e800b00fc191830103f607842bc80e9016e156c67787d7000a003c6d4416f821a0cca05dc7e303b21f6201fc193021a02ec1994019866e0c8c0fd803f003211120a7c4c3021902ee0c582a303a2027c08e820b1c6a1b3c66c80f7033a0c7c70e85fb023e02ac05d81e30382070c0d882b704160bf425e82a3013e03fc71a86d30dde1b54375823302be0ca401f823d077e053c734862f0cfa0b34649820d036605bc03d832b0b4a09a201fc1c3065207ec1808773007e1e6409541b9854606e20e8c20b0362074411ac21f031612f415b82a3013e03dc15283bf05323992119c20b0362064c15c82a30cf60dac2e0816b00d60bf415b832902022b345678a45066e1b4c377809f1c5609bc12a8d51077d082e0c981fc830f061c6bf41fd831e085a0e8c1fb06020ca40f58773007e06c433a8abf0f62177c07487d6817706c41518ddb0176078a0d8c2a30326043410581b104be269c351804104b106c61058193021a062c0fe82a303a2344c194823306760d5413a8369097a38d473486cf04aa0b2466c82b31116047c1478e1d0bee06c2119c32904661a8c34d824f032d08ce127824483a3082c0c981fd031e07441198abf046d08ce0c78193021a1a8c197420b86521e3419c41fd8546176c0fe42018f56098c09d41fd832606e2062c4c1074603120f5c3291af1078e19482328103020418e808504150206040807d046907760ee8151028e2df20eecbfb02962dea0e4c5310c3106ee07f8103117106b64d380ff07a905fe25f8c2a81cb170403585c70f6a310a02bc18900ae39f41fa80d9848e049a02bc1790776036419580c700ae0b7c1fa82bb064a03941b1812e81cb01fc71a86d50d8a0fc402d80e5158238ea06cc3f500f2031c02b8b0b02fe03640ee831307da0af20c2ce3f0c39060e1b6850e82ff0e8c27581650f9a1cc41b682fb0269036612383f480af)))) (q (q (ReplayFast.packedGroup 6 0x11407b82df0bda020404f80910152085a057cbbf03b23222054c0f30bd500be001800f011e00bc023c119024d00be007808f000636140c7821701520cd42f68081005e0bfc1a582df008a03dc091834f0c3618641138cc3008e02ac10e88130279011e0de84bd05fa048c2c284a104c61b7436f86d10efe1bdc023868304820a5407e862f047a09543c082888153000c6c285ed010200bc17f834b05be011407b8123001e023c30c85850c360ce46a2818f05b6049c6618217037a0bf425e8c63195208b41318c2d0dba1edc3bf8e5b050900be16f804501ee003c047809f031e085c717819c80070a8c007808f0152063c10b84bd013e00140938045000603dc20b82a480070704054800f011e0014093802f047a063c10b80450692027c0af832b1c6a1b3c06a819d09ce3364007808f07fe17ec1b180028153003c1ff83328007000c055876b193a0bb4184402f83820a8c022800f07fe023c00281270692024410b82b1016e00bc04f80a9033a0dac05785c301ee105c40982a4815f29bc367878719b2011407b84df1c3a105c34b811f054a193c273840706c6116c02e845d026102a604f800f011e024410b82b1005e001409380b701fe0bd453786d30dde09bc0d386d90f0a003c1ff833305ea003c04780450d0603dc2c28417015e187415280ed0151035602280f68153003c1ff836301be061c1464091801e043203cc53b00c9015e38980090ef101161fa800f849a003c11e40219a960612007c079008a033c007819500420362022c0791b0a015c07b80790bda02040228057013e033c0ca897905be095c04886c705ee0164077812301521b240ab815b01fa040c22e82b90996043c203843d08760d8c6d640a9824619bc0bd812706460352048c045013e03bc220809101ee36cc16f405780f217b404081890152085c71a819d05be1b3c379829700ae0a9201fc03f120d04b60a880d781ae038c61040f389be0672059c0b3049e21e2074c16902ce0072063c1c303022edc0e78bc481371ed4063812c80f703a4434807b04ce023a03dc08f0d1e05e426f885b0bd217ac5a2812310de216436e86df036a1b4437b8871027a026c3338a49108e03cc427807b0316030c42a40e98d4621e40e28841063e023c1518869097605ac42c8e6501fe21c40da886f0f6a170403580e90e7e314c2c283b50c32187462585350c19099e0c6884084cb38843744263862e20d20f4c1431805062e18081fb1b3e0c8c0f4879c818311c46d5400f810a062c0c48217011e003c0c580c1011d0986230840509b604942b586df0d6a111a12fc31f0711080e1018ab30e790966230886e82770044730813a849f078c0f58a0084430884292897a848f19d4339851f0a960f020f6c3e10f7607b2122c1b7045634bc666423f989e314c0118c50846f31d40f08c6e843f087c4e841ff83fe246a11ac1d103f22fa2119ccc903c22fba117c1d103f22f92115c1e1038632fa114c15310dd07061968aff010905ce0e0805b02b502ee30080ba81931814250408d89c61304046859b1c32176c6d586db01920424179861b0b4a1d7c0b94145828a2ea20dccc11170606e460941f79816304c0fb8c1084430944125891283eb07d40d2421d843a08b41148c64843b308c1158c24842301740348211043a2f5c1dc8bdc843b0edc1de8be484230174034821117060ed45c0421180d201745c441c5831a023a0d7c5a91d221a52099cc99072a21ca03bc06903d62e0a00acd4f00ee005205cc2a303160c046a283610672064c0e2818f026606bc03d861d0c32154c2ba80f7042e17b40408127108e1b3c66c826d0c1a084434c8363062a02e42f4834484230d8c33341df88e2077a058c55d1d2501f6075807d01621c42102c20514450836102887884170814483407d871601f2104c37d00f908162b4807c83f30dfc03e41f786f601f20f5c3f100f9078e1fe807c83c30de403e41d186ee01f20e1c38300f90706232807c83730e1c03e41b7870a01f20d9c38100f9057e0af821083632fd41e640e781ce0b1a0aec61102b9053e0a78418834b0f3c1fd40f5896603d20a0cc5102822ff20cbc1a306a106061ba807c82a711a403e406d99ee01b42914085810a07020a5c1fb06020c8c177405b80b601f2058c4b3016100ae015814a828b036c5c7412f828a04bc5bf4145828a038c06e8e8a828b05140a98180828b2e840708b7a8057051401541819b4e1fd20bac4fd020905ce2ab8171820a0dc20b7cba101b62e320a5c02b0f12051c0a58b9e829b1f740a6814702a22ea20a6cc4d186e052c5d0406580ca0e7c03e403783320414215803681670fbc03e4095812a17840594149942a04044644145828a05340a48ba282db102c21f414f829e130c1d641158a763572042c0850bda01e404781151b920e9208ac24f047904360c7808e810b17b403c808f021a021419940c1849a08f2007c16b019e003c0ca402f895212f425d834d0661003e06c816506020c8405480ff008a05ac06781fb102a02dc017800f00b20452007c1fb0b4e003c060852a822b07ec1808cef0a3e08743de8b651cc200cc3d88115173d00be2d6802e8137026c438408d89c60232098ca6f01fe334a077c2df0576027a001c0ef08f61704035836b0006315a097c0e301ba302202ec05d00f903ae1a1807d825e) (q (ReplayFast.packedGroup 6 0x28643518a1682a7035409e414385ba0b5209dc40f02fd04e605c8d1a826f0b9c16c8633051103f60ee80fc823711840f840fd826e07a45c240f783ee054c0d98181181d03d60f580eb0235039623080f481a707d40ba40b1958e2b8a057c3d9018902a620281010bfe12dc0cd40a78286313c0fc8c44811f0e8c0768224809b0134440407b84b2023c3da8c5680c3039415f8858807b008c23b4027804e29a40e88a5e804f06dc0f08b34804703dc04880a706a203cc034803d00f6011c06a80a901b2008c00980af00c2186c1c7873b016236140088719004e0494064c17b046e07e40db8c6a815f02bc74980c90fd502be02e83510e2e05ec09280af1081032638b8e9301620e8c68482e90b0e1f4a057c05b015e04e4029c6b30a85008e06480f3012200f403d804701aa03dc06c85850046127425181990006161430e80690102014c02d87190ff604ec057814480a7161430e8d92804701ec2c2861d0192029c079809100d200f406a80f7015203646d28081048e10c40e5816d047e014c011805b0286083411b402382f2008c5f140c980f600f404884a50942161430e8da501921aec43c40a781e60244034807b007618dc31e810b01f6161421580a901ee036416586730e2e186c2508199047601740ed8155010101ee079804701ee00f404880d90d5614c4034885f0e2626bc008871900e70844434404d907a01ec43f403d812203cc03480a901aa00f43cb80fd01ee016c0268357006a16a40408139015e2ea2026c09101e601a405480d5007a1e5c07e805b008e10d401d804d07a2004c16b807301a629a2039c42901b2129c053807281a7008c53a404d812203cc03480a901aa00f43cb80fd01ee016c21a803b06a2034c06e8571027202bc011820b002629dc36f87370d9a01340b982d9056e0b8419c413997c603845c340fd81e618741d4861b0b0a0f44250871901fa0c241ae40fd8bb62b2a01ec0d5015203dc048843500760d44079806901fa056409c85770a6a1d843ba85530c321a342c283d1094200f42d48779009a36c40c6403d975e00f45d84139812210d407b803b06a2035407e815901e601a40c48139175a186c106413981aa03dc2d4813903090626048843501ee00ec1a880d501fa0564054842901e601a406c80b10311061607e80a9012210a40798069030a083443c8be314d20f9c1e58080830b18740c283d10b5a01340c6c84f0fb2081c5214189949e293464a4159824a210207ec0f300b901de10a8076815f0814092820a80c3187430d858509420c2202bc3990c39009e422884300f620c2009c027002608bc11940278026015c013806117ca060405e8bec80c3004c02b80270412078405e8cc680af29b40f08b4e804f009c38b871300c2021407685570aee0f8c30c83e10b9a129c20481a10a6e02ba013c08500c21eec0ac401380c2009c07e8057021e000c1d180ed01660f24227801280af009c02b80fd96ce2ce429a875e80af009c02b8cc101fa0f840acc6190aed03f602b80fd197608ac0138cc1052231c4076806102b208940c4814303da31220c4c0fd197602f4115415980c2062a02bc0ed01fa009c030818900ae05646978cc9038609140c5c0bd089d015e03089f700ae036466484a7038610a466641899a3e062438b805703a5062624780fd004e0db40428beb01ee10dc6978c5b028631f207ec02717ba2fbc29a818906b20d7406c80090e2603f407b80c2831314d45368061021a031401a835f0852043a013c05d17ba009c5f681b317c9009e536856700c206242298027017a2f943dd860917e6184c55f842c831329b42b3806103121c5c68f81d28313004c21480c480270434062803506be143428480130825061e1cd8652830b0ea41ae417f881611da0bdcba9174e07445d6417997e208d45ef4171809e05c20a9cc0d03a23062071c0eb02a632da057c0af03ca073c5e640c78a92031c5dd40dd81c6305c06e8be881c7038c0708b8a8007083c001417599f2000a060c0c100050236046800282d7077c00141338266000a0b0c1750005057e0cb800282b7058400141298252000a0acc17f00050316062800282af0bcc00141558606000a0a8c98d0005049e0ac800282471b6c001411f836a000a00dc01b000500ee01d8002823b2994001411990e6000a089c9d90005043e52e8002821b14b4001410b94aa000a081cd2d000503fe0d1800281fb138400140f788da000a079c473000503be238800281db138c00140d9897e000a06ac18d0005030e27f8002817b13f400140b9898a000a05bc4c3000502ce2608002815313ec001409f81da0192048c193000501360268dbe811f000c0c882c10b8d022633985c114ea292c0dd80bc810b36ac0014081849e02cc434405f9a2e000a023c1910005011617f82888007000c042402f8a4e07bc0eb400f987630fc0aa8b9a800700bc2eb800f011e07f42f68003010200bc2ed8127008e0b7c02280f70122048c04f805f056e022434c864f01861be43718e1d033902262e9851d0c1a18742b7811d00ba187a02fc0030bda0204007808f0122027c0238089005e174c2e682df008a03dc09182ff01720ce428e82db0c76042c0898dcb050a007410c80fd00be0d2c02e8b36813f0b7c02280f7033a137c2f482b8808f08f4001800f011e090402340918006) (ReplayFast.packedGroup 6 0x36400780650c3a037c1f488ef04ee2dd41b1871906a209645dd400f812203b406180d902b6008c01085d70602011c0198015003615f4018856f0b9e0fa41b18351001e170403587f705c6050c31682c300f6007c09689cf028a051c06b400f8122005400d8023006600842eb80ed01860364018836306a20fa42b785cf02b60a8c12e81c70cce04f43168037001e09fc0154037812233cc13d814d1776075406d8258806306c42ba853701be031a010c0910062008c30d80f10726024430c80230602186c023811901820d9c5658d4d00b2086c19a802104e2067a018c0230066186c2ba85a70c31008e00a80230053174c289861b0c3215b41ee8183011d008e0028091008e005400d80a50046021424980d9005200dc08c861915963a242988117006215d41b18018806f006c0188091008e02941f487188063024402640298c3600dc30e40238122011c052801b00460e3c38c804c8047024400a80230052173402080470f6600c42b7813503420114026c84f04822152022c0910046011c0528015003603b4043871915960f9474480bd022e35946a784a701ba18ac022809a80630244052804d00b601dc018404d812201ca014c0290c3501061d483590b7e015a01bcd6d0c2201e200ac01b002a00cc05b810301a6329400740338ba6155c30d401581da054401181030066005428985090a22080c05b806d0b0a19cc01d8305066a12846aa864a802b040c05b80ed021600ec18283350b0a165c00a4033820602dc07685cd0ba6042c01d8305066a161400ac5150942005200dc09100d20e5400d402f8122013200dc09100d20d8c076815106a20e5c1c8836701be1c6c6a3805f008e006c018802f04b207c2017cd8501220d4408d802d917225ac47c8a190dc2285a014c1c90739007e22c8292803b28e41308a14802f24ac083400f801e2dcc017400f805e00cc2ac80df0c3214c41728135073a06fc04281190172036405f82310022166c213806b025e171c007884f03522162006c09100d10016059810f004600140b48167094216146ca8003006a0f8c00e4005821e008c1f18005074602cc00b800d1b6a0e3405d80ae801b005c048810f00460f8c00283a30166000c68481731b7200bc2a480bb018a113c1ec8413072618ac307800d1b0201c419b83de802f024408780051c5202ec062841102760e341c98365000605cc0e6850f0c1e00362a18878800b03b40598055001a0014061400d82ce007c0458238800b01540028db50aca00b41d180b3071a00dc2278716800b02cc0768055005215940168d09001a000c2c284a1074600143f3844f0e2e031406f8595008206fc14e8123002e353c0a5803b0d39005e0088094801b36e40324005800616cc28680b31a12037c0df804f002e003402380050141013e01180030b0a12840598d090aca00b402a83a30116351c01b833f018900de0be863503e61f3a016c10f0d5606ac2988002805315940598029005a14d41ce8084805b00a42b280ed0166000c298839d018500a60168055016600cc6da8d090052018c05980551b6a34240148067013d00b60168172806723f40198bb503e6323a019c1e503ce2f52008c06f0122011c06a8037014a05dc051829b199e04fc180812703f600d401987bd0fd60fa42c3801100ca02f43f4890f011a14e4027849f05ce10fc022808903e602c2027c10903f60c04027408d821204d4027c12b15a90046008803787d2033c1e983a301660354023809101da1f4c0468109009e35c4073800d013a029c298875f033200dc0ad40a78166033c1e9804701aa03b41d180910fa60234084804f01ce35c4006809d0b922b646ec8065006e127c17386730cf20a1c21f804501c20d8c22a80270192029c04440e18ce603540238091035e0d4404480b101c22b6c55b8609035903863398125007d00de0b0819902e200dc00d803b04d5027617485570ce600ec01b8064809f0c8c02782131a320272067c3a301aa011c04880ed0006055c01a80cf07d21f4a067c1090a3e096c0a580f90189027619180d501220c0404e8d4d0b42398c12d40c181da00441c98112802303540238091014a0044667813f060203c40938d4d0f7a1fa4326815d0b0e04ac0df40b5816e006c06088e112fe25ac130897080b30464099801b06c63a245658a6b022e00aa025c04b00b202d402380cf006228040bc816f1bb2356c5b2866a816b03840678031140205bc1808179187a0c9c19c80d511ee0d8c0af80b5024a0aac0bd40b581aa054c05a817a82df00c450080fd84a224b2070c059019e01a202cc04b0062280407080590c1e18142fc8be502ba2f9a070c03114020164307860b17c500c606a8030809702444344019819e04bc0708335066e054c0258709053e0a8c155801b0032170410040e1829a038407e403180620d8c018801b008e36140bf40d781ae05ba0bfca07116627d450488f704be27e2018c09110d201a4018861b0c3a0e3c2ed871901be014a018c06910d2011c2ab803106e2217c0bf40318aae00c41f487a10c3104fe02380a50b36333a018c11f0aae21a402d8069008e1c64052803102de04fc1d385750a6214dc555418181b2008c061417f80221c620bdc60f0c1631d20bcca090d46281a096c12d139d05ce00186b300bd05b62c488ca82b3232c35188cc82ab))) (q (q (ReplayFast.packedGroup 5 0x2cc032c0111b29006e22a800f86c600840878079008a021405b80b90096003c03288ef17ea004c0dc805b02da00f2007c10f010a02dc02580b906de01e402286531b6e03dc02d80e31171001e003800f0035006600c8006805b00b40034083801e0522040c0ed027101fe048826480fb03d4003403f801e00fa03dc0910e9d01e6007824f000d01de10a800680e7003c04b4071801e0f02037c00f013101b6048835080d31404003406781222b2a021c0910085018e0488e8880c30344003405b80fe001a02cc00f146d015e0078a2280ab02440524053801e16f2027c091019901360078a148083003c483403d801e232201dc00f140100de0038091001e03fc67f8a3712f6158c056831b0d9e33644458263043e0d42018c253000d00be1258006803b003c00e8906800f024402080d5008e01340178841021600ec2c2862f006221c40b5811f001e024400280810f4a21a4020886f006e03ac08084230e421c9c3948cd90e021b6470e85fb0786020c090803d000d00c60488041063e001443484bb1cca0984018404d812220f2020c09100822202022c0ed030100f6007809100790106007809119fe215401ec24910f100de048822880670e8c059844e80632164381886e805f003c04888790d4621fa015c3a301660424227402981220e42012c065004a2d2c5a4844e804b00942278a6103f22caa012ca6303f22cb2011c5b5024d00860078576803f0244049401b812216f42c280a508ba024c00d8a01119224f425d8a490daa1b4c3808725048625ec67f80ed147219c401080ef01e6288c50a80a9080a136c1a080e5003d00860488a010ce602041e183c501d60e8450a84a1086200ea00dc5bd0042006c15b83051a8a0882010c091012616f4052845d01de03cc07e83f704a2224c499892f097602a420285ff06821b4c392801f88ba0404210862f034a01ac20d401b8122024c04080fd00b611741288893097604c40ff81010c1601f200cc091074602cc076836306de016c0f180191a4a2984531844f0185006608e855d074602cc1ed87690b0a03ec09a84a1081a0092007c00f0bb6186c00c800f0bb6186429886aa8033024400d80ed02a2003c2ed81810226030c08c84930172360406580110b360c8c30c85c51b1a14c43b7857515c20d8c1cb82a306a201ac00c807b00c1006e0768151001e166c01440159196040450b400f81aa02440768023001e02cc1d185ad135e36543e9861d0ba61d841cc810e801f024401180210bae03c400780150afa147c1f08393031600f200ac02107d2037c00a861d0bae011c00d802f00a61c62007c0910042005400d80ed0186) (ReplayFast.packedGroup 4 0x2402f800b094200ca005c049004e0092004c3a301de04546df83d30072002c0048011001a00ca008c451093e04dc040805d011100360b280610056013a001c047001e03bc006800f01de00840018001001e001c01180ff0b3e03bc02e804500f22f8c1b6806f029e2f9c03585f501062e82001c00f01de0174000804511de01e40258053017a03542298c3d000629845318bd70f7604140758d6b0059000e00780ef00190006023800f017a03bc022800100060174008801300f601fc00a810b0095005600c8079008a05040dd80151172265402d8175181630542c4879e802b01140dd80eb00fa32ec451858902ea005200cc0450076013403e803c802701e4022801317ae006401d80eb009900662fe802117c5004600780ef00ba01e402281871a6a34bc0098ba117c617f404140038746000c6ca844f006a0f8c07440018002003c077867300ba147c00880190006016431980291c2d004603c8055003e2a42000c00f01de006c33982d905d600040238087002201e40258a91044601da00dc00f017a03bc021806500f2017400d4043817a058c082401b8036042c00780ef008a0354008804300ce018c0868b83022e04a46b4804a8037006c055800f01de33fc52080470022042c677802b007e007c038807900ba01a40398c14810f)) (q (ReplayFast.packedGroup 2 0x42c003802308ee00bc05a4003808e000c06a800100da011400e800b02b200040368461007e137400482610c9e28f408882fd0bd226ac00b89d50c5e0144145400b808a0552001c0d5000600140254009824a137429482c500e9000e018803d006e0102000c00f01de0114000800300420e8c059858501de) (ReplayFast.packedGroup 0 0x28001000600c402b40038002000c07f804501aa02dc023801d010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22971 : (runProg 6 (evenMask 217) (s22971,get4 s22971 0) p22971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h60 h64 h76 h80 h88 h96 h99 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s22971 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4583,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1083 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2053 u39 39),Z6921,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u24 Z2853 24)⟩,⟨⟨Z263,(R (R Z4902 u60 60) u124 124),Z263,Z263⟩,⟨Z1354,Z6046,Z1354,Z1354⟩,⟨(R u45 Z2300 45),Z7490,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3176⟩,⟨⟨(R u12 Z472 12),(R (R Z5304 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6406,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u49 Z2495 49),Z3595⟩,⟨⟨(R Z748 u16 16),Z5586,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1835,Z6721,Z1835,Z1835⟩,(R u113 Z2720 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4711 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),Z5856,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2159,(R Z7045 u104 104),Z2159,Z2159⟩,(R u113 Z2921 113)⟩,⟨⟨Z294,Z5122,Z294,Z294⟩,⟨Z1390,Z6086,Z1390,Z1390⟩,⟨(R u109 Z2324 109),Z7552,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨(R u12 Z513 12),Z5468,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6496,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u49 Z2523 49),Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5644 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,(R Z6756 u104 104),Z1871,Z1871⟩,Z2770,Z4034⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4781 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5954,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2189,Z7241,Z2189,Z2189⟩,Z2991⟩,⟨⟨Z340,Z5183,Z340,Z340⟩,⟨(R u96 Z1440 96),Z6194,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2357 109),Z7754,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3385⟩,⟨⟨(R Z563 u76 76),Z5505,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1712,Z6562,Z1712,Z1712⟩,(R u113 Z2557 113),Z3758⟩,⟨⟨Z979,(R (R Z5690 u60 60) u124 124),Z979,Z979⟩,⟨Z1946,Z6803,Z1946,Z1946⟩,Z2786,Z4183⟩⟩,⟨⟨⟨Z180,(R (R Z4865 u60 60) u124 124),Z180,Z180⟩,⟨(R u93 Z1293 93),(R Z5998 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2246 12),Z7313,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3044⟩,⟨⟨(R u24 Z369 24),(R (R Z5232 u60 60) u124 124),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1492 93),Z6270,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2409 109),Z3464⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5553,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1763 u97 97),Z6638,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 (R u99 Z2615 99) 113),Z3820⟩,⟨⟨(R u20 Z999 20),(R (R Z5776 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6856 u104 104),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R u103 Z2829 103),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4611 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1108 24),(R (R Z5815 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2115 109),(R Z6984 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u64 Z2857 64)⟩,⟨⟨Z276,Z5088,Z276,Z276⟩,⟨Z1358,Z6058,Z1358,Z1358⟩,⟨(R u45 Z2312 45),Z7496,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z492,(R (R Z5310 u60 60) u124 124),Z492,Z492⟩,⟨(R u93 Z1532 93),(R Z6420 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2506 113),Z3633⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z5618,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R Z1840 u35 35),Z6726,(R Z1840 u35 35),(R Z1840 u35 35)⟩,Z2748,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4723 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1154 24),Z5862,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2164,Z7082,Z2164,Z2164⟩,(R u113 Z2934 113)⟩,⟨⟨Z299,(R (R Z5135 u60 60) u124 124),Z299,Z299⟩,⟨Z1395,Z6126,Z1395,Z1395⟩,⟨Z2329,Z7584,Z2329,Z2329⟩,(R u64 Z3278 64)⟩,⟨⟨Z531,Z5476,Z531,Z531⟩,⟨(R u93 Z1590 93),Z6518,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2528 49),Z3715⟩,⟨⟨(R u20 Z894 20),(R (R Z5650 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6771 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2774,(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4804,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5962,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2212,Z7252,Z2212,Z2212⟩,(R Z2995 u124 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5187 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1473 29),Z6214,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R Z7803 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3432⟩,⟨⟨(R u12 Z573 12),Z5517,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1735,(R Z6606 u104 104),Z1735,Z1735⟩,(R u49 Z2576 49),Z3767⟩,⟨⟨(R Z985 u84 84),Z5698,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1950,Z6811,Z1950,Z1950⟩,(R Z2812 u39 39),Z4247⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4873 u60 60) u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1316,Z6008,Z1316,Z1316⟩,⟨(R u12 Z2257 12),Z7346,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 Z381 80),Z5249,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1496 93),Z6286,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2420 109),Z3501⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5567,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u99 Z1799 99),Z6658,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u20 Z2647 20),Z3830⟩,⟨⟨(R u20 Z1003 20),Z5785,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6860 u104 104),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R u103 Z2833 103),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4667,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z5840 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u109 Z2128 109),(R Z7009 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2867⟩,⟨⟨Z285,Z5098,Z285,Z285⟩,⟨Z1368,(R Z6072 u104 104),Z1368,Z1368⟩,⟨(R u109 Z2316 109),(R Z7523 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3216 64)⟩,⟨⟨Z504,Z5426,Z504,Z504⟩,⟨(R u93 Z1536 93),Z6428,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2511 113),Z3653⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z5633,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u99 Z1848 99),Z6734,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2756,Z3991⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4751,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,(R (R Z5866 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2174,(R Z7146 u104 104),Z2174,Z2174⟩,Z2965⟩,⟨⟨(R Z323 u39 39),Z5160,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1408,Z6154,Z1408,Z1408⟩,⟨(R u45 Z2333 45),Z7618,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3326⟩,⟨⟨Z554,Z5494,Z554,Z554⟩,⟨(R u93 Z1594 93),Z6544,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2549 113),Z3721⟩,⟨⟨Z929,Z5667,Z929,Z929⟩,⟨Z1930,Z6777,Z1930,Z1930⟩,Z2778,Z4130⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4812,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1217 24),Z5974,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u99 Z2220 99),(R Z7267 u104 104),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3018⟩,⟨⟨Z354,Z5215,Z354,Z354⟩,⟨(R u93 Z1484 93),Z6226,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),Z7835,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3452⟩,⟨⟨(R u12 Z580 12),Z5528,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1750,(R Z6614 u104 104),Z1750,Z1750⟩,(R u49 Z2590 49),Z3797⟩,⟨⟨(R u20 Z991 20),(R (R Z5702 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1968,(R Z6831 u104 104),Z1968,Z1968⟩,Z2818,Z4331⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4891 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,Z6016,Z1335,Z1335⟩,⟨Z2273,Z7357,Z2273,Z2273⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z406,(R (R Z5274 u60 60) u124 124),Z406,Z406⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,(R u109 Z2424 109),Z3569⟩,⟨⟨(R Z694 u16 16),(R (R Z5574 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6680,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R Z2675 u124 124),Z3853⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z5797,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z2043,Z6871,Z2043,Z2043⟩,Z2843,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4687,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,(R (R Z5851 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2151,Z7016,Z2151,Z2151⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨Z290,Z5110,Z290,Z290⟩,⟨Z1384,Z6078,Z1384,Z1384⟩,⟨(R u109 Z2320 109),(R Z7542 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z508 u76 76),Z5439,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1566 29),Z6436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2517 113),Z3674⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5638,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,Z6748,Z1858,Z1858⟩,Z2763,Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),(R (R Z5870 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2183,Z7181,Z2183,Z2183⟩,Z2979⟩,⟨⟨(R u103 Z330 103),(R (R Z5175 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u20 Z1415 20),Z6178,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2337 45),(R Z7742 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3372⟩,⟨⟨(R Z559 u76 76),Z5501,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6552,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R u113 Z2553 113),Z3735⟩,⟨⟨(R Z933 u84 84),Z5674,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1940,(R Z6798 u104 104),Z1940,Z1940⟩,Z2782,Z4155⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4835 u60 60) u124 124),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u93 Z1281 93),Z5986,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u99 Z2235 99),Z7276,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3038⟩,⟨⟨Z360,(R (R Z5219 u60 60) u124 124),Z360,Z360⟩,⟨(R u93 Z1488 93),(R Z6262 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2386 45),Z3458⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5546,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1759 u97 97),(R Z6624 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2605 113),Z3813⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5754,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1973 u104 104),Z6841,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2822,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,(R (R Z4898 u60 60) u124 124),Z244,Z244⟩,⟨Z1347,Z6024,Z1347,Z1347⟩,⟨(R (R Z2293 u76 76) u124 124),Z7378,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z452 65),(R (R Z5295 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1508 29),Z6382,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2457 u16 16),Z3578⟩,⟨⟨Z724,Z5580,Z724,Z724⟩,⟨Z1831,Z6713,Z1831,Z1831⟩,(R (R Z2680 u84 84) u124 124),Z3861⟩,⟨⟨(R u29 Z1044 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2047,Z6894,Z2047,Z2047⟩,(R u64 (R u24 Z2849 24) 64),Z4555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4587,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1091,Z5812,Z1091,Z1091⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,(R u64 Z2854 64)⟩,⟨⟨Z265,Z4903,Z265,Z265⟩,⟨Z1355,Z6048,Z1355,Z1355⟩,⟨(R u45 Z2302 45),(R Z7493 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3183⟩,⟨⟨(R u12 Z475 12),Z5305,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6410,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u49 Z2496 49),Z3613⟩,⟨⟨(R u80 Z755 80),Z5593,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1836,(R Z6723 u104 104),Z1836,Z1836⟩,Z2731,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,(R (R Z5857 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2160,Z7055,Z2160,Z2160⟩,(R u113 Z2927 113)⟩,⟨⟨Z295,(R (R Z5124 u60 60) u124 124),Z295,Z295⟩,⟨Z1391,Z6092,Z1391,Z1391⟩,⟨(R u109 Z2325 109),Z7553,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u12 Z518 12),(R (R Z5470 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6504 u104 104),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u49 Z2524 49),Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5645,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6757,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2771,Z4035⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4782,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1204 24),Z5956,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2199,Z7245,Z2199,Z2199⟩,Z2992⟩,⟨⟨(R u103 Z342 103),(R (R Z5184 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z6204 u104 104),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z7761,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3390⟩,⟨⟨(R u12 Z567 12),(R (R Z5506 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1723,Z6564,Z1723,Z1723⟩,(R u113 Z2558 113),Z3759⟩,⟨⟨Z980,Z5693,Z980,Z980⟩,⟨Z1947,Z6807,Z1947,Z1947⟩,Z2787,Z4187⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4870,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1299 93),(R Z6000 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2249 12),Z7321,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3045⟩,⟨⟨(R u24 Z372 24),Z5242,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1493 93),Z6272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3465⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5554,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6640,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u113 Z2616 113),Z3821⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5780 u60 60) u124 124),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6857 u104 104),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R u103 Z2830 103),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1111 24),Z5816,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2116 109),(R Z6993 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 (R u24 Z2858 24) 64)⟩,⟨⟨Z277,Z5093,Z277,Z277⟩,⟨Z1359,Z6062,Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z7498,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z495,(R (R Z5311 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1533 93),Z6422,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2507 113),Z3635⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z5620,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1844,Z6728,Z1844,Z1844⟩,Z2749,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4726 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1155 24),(R (R Z5863 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2165,(R Z7087 u104 104),Z2165,Z2165⟩,(R u113 Z2939 113)⟩,⟨⟨Z300,Z5153,Z300,Z300⟩,⟨Z1396,(R Z6138 u104 104),Z1396,Z1396⟩,⟨(R u45 Z2330 45),(R Z7605 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨Z538,Z5477,Z538,Z538⟩,⟨(R u93 Z1591 93),(R Z6538 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2529 49),Z3716⟩,⟨⟨Z908,(R (R Z5651 u60 60) u124 124),Z908,Z908⟩,⟨Z1924,Z6772,Z1924,Z1924⟩,Z2775,Z4043⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4807,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1211 24),Z5964,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2214 u35 35),Z7254,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z5190 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1476 29),Z6218,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R Z7810 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3433⟩,⟨⟨(R u12 Z574 12),(R (R Z5518 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1736,(R Z6608 u104 104),Z1736,Z1736⟩,(R u49 Z2577 49),Z3793⟩,⟨⟨(R Z986 u84 84),(R (R Z5699 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1956,Z6812,Z1956,Z1956⟩,Z2815,Z4251⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4875,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1328,Z6010,Z1328,Z1328⟩,⟨(R u12 Z2260 12),(R Z7354 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 Z384 80),Z5253,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1497 93),Z6350,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2421 109),Z3531⟩,⟨⟨Z671,(R (R Z5569 u60 60) u124 124),Z671,Z671⟩,⟨(R u99 Z1800 99),Z6660,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R Z2649 u60 60),Z3843⟩,⟨⟨(R u20 Z1004 20),(R (R Z5786 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6863,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2835,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R (R Z5844 u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z2133 u97 97),(R Z7010 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z286,(R (R Z5099 u60 60) u124 124),Z286,Z286⟩,⟨Z1369,Z6074,Z1369,Z1369⟩,⟨(R u109 Z2317 109),(R Z7539 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3228⟩,⟨⟨Z505,(R (R Z5428 u60 60) u124 124),Z505,Z505⟩,⟨Z1553,Z6430,Z1553,Z1553⟩,(R u113 Z2512 113),Z3656⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z5634,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u99 Z1852 99),Z6735,(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2757,Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R (R Z5867 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2175,Z7165,Z2175,Z2175⟩,(R Z2967 u60 60)⟩,⟨⟨(R Z324 u39 39),(R (R Z5162 u60 60) u124 124),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1409,Z6156,Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z7625,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨Z555,(R (R Z5496 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1595 93),Z6546,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2550 113),Z3722⟩,⟨⟨(R Z930 u84 84),Z5668,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1931,Z6793,Z1931,Z1931⟩,Z2779,Z4134⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4822,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z5976,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R u99 Z2223 99),(R Z7269 u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u24 Z356 24),Z5216,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1485 93),Z6238,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z7846,Z2382,Z2382⟩,Z3454⟩,⟨⟨(R u12 Z581 12),(R (R Z5529 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1752,(R Z6616 u104 104),Z1752,Z1752⟩,(R u113 Z2602 113),Z3800⟩,⟨⟨(R u20 Z992 20),(R (R Z5705 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1969,Z6832,Z1969,Z1969⟩,(R u103 Z2819 103),Z4334⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4893,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,Z6018,Z1337,Z1337⟩,⟨Z2279,(R Z7370 u104 104),Z2279,Z2279⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u1 Z408 1),Z5279,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),Z6374,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2435,Z3572⟩,⟨⟨(R Z695 u16 16),Z5577,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1818,Z6682,Z1818,Z1818⟩,(R (R Z2676 u84 84) u124 124),Z3854⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5798,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2044,Z6874,Z2044,Z2044⟩,(R u24 Z2844 24),(R (R Z4458 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),Z5853,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2156,Z7018,Z2156,Z2156⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z291,(R (R Z5112 u60 60) u124 124),Z291,Z291⟩,⟨Z1385,Z6080,Z1385,Z1385⟩,⟨(R u109 Z2321 109),(R Z7543 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z509 u76 76),(R (R Z5440 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1567 29),Z6438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2519 113),Z3675⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5639,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,Z6750,Z1859,Z1859⟩,Z2764,Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),Z5871,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2184,Z7204,Z2184,Z2184⟩,Z2982⟩,⟨⟨Z332,Z5177,Z332,Z332⟩,⟨(R u12 Z1416 12),Z6182,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2338 45),(R Z7743 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3375⟩,⟨⟨(R Z560 u76 76),Z5502,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3739⟩,⟨⟨Z936,Z5675,Z936,Z936⟩,⟨Z1941,Z6799,Z1941,Z1941⟩,Z2783,Z4163⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4846 u60 60) u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1286 93),Z5988,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z7278,Z2238,Z2238⟩,Z3041⟩,⟨⟨(R u24 Z363 24),Z5229,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1489 93),(R Z6264 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2394 45),Z3460⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5547,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1760 u97 97),Z6632,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2612 113),Z3816⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5757,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1974 u104 104),Z6842,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u103 Z2823 103),(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,Z4899,Z247,Z247⟩,⟨Z1348,Z6030,Z1348,Z1348⟩,⟨(R (R Z2294 u76 76) u124 124),Z7381,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3158⟩,⟨⟨Z455,(R (R Z5300 u60 60) u124 124),Z455,Z455⟩,⟨(R u29 Z1509 29),Z6384,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u80 Z2468 80),Z3589⟩,⟨⟨(R Z745 u16 16),(R (R Z5581 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1832,Z6714,Z1832,Z1832⟩,(R u49 Z2682 49),Z3866⟩,⟨⟨(R u93 Z1070 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2048,Z6901,Z2048,Z2048⟩,(R u24 Z2850 24),Z4563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4595,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1095,Z5813,Z1095,Z1095⟩,⟨(R u45 Z2084 45),(R Z6951 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 (R u24 Z2855 24) 64)⟩,⟨⟨Z267,Z5068,Z267,Z267⟩,⟨Z1356,Z6050,Z1356,Z1356⟩,⟨(R u45 Z2303 45),Z7494,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z477,Z5306,Z477,Z477⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6412,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u49 Z2503 49),Z3620⟩,⟨⟨(R u80 Z757 80),(R (R Z5595 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1837,Z6724,Z1837,Z1837⟩,Z2734,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R (R Z5860 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2161,Z7064,Z2161,Z2161⟩,(R u113 Z2928 113)⟩,⟨⟨Z297,Z5126,Z297,Z297⟩,⟨Z1393,Z6118,Z1393,Z1393⟩,⟨(R u109 Z2326 109),Z7559,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u12 Z519 12),Z5474,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6510,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u49 Z2525 49),Z3710⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5646,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1905 109),Z6768,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2772,(R (R Z4037 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4783,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1205 24),Z5958,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2210 u35 35),(R Z7249 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R Z2993 u124 124)⟩,⟨⟨Z343,Z5185,Z343,Z343⟩,⟨(R u29 Z1468 29),Z6210,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R Z7797 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3395⟩,⟨⟨(R u12 Z568 12),(R (R Z5507 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1733,(R Z6602 u104 104),Z1733,Z1733⟩,Z2574,Z3760⟩,⟨⟨Z981,Z5694,Z981,Z981⟩,⟨Z1948,Z6808,Z1948,Z1948⟩,(R Z2810 u39 39),Z4215⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4871,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1304,Z6002,Z1304,Z1304⟩,⟨(R u12 Z2251 12),Z7328,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z375 u16 16),(R (R Z5244 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1494 93),Z6274,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2411 109),Z3467⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5555,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6654,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R u113 (R u99 Z2617 99) 113),Z3823⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z5782,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u103 Z2019 103),(R Z6858 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2831,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z5838,Z1120,Z1120⟩,⟨(R u109 Z2121 109),Z6994,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u24 Z2859 24)⟩,⟨⟨Z281,Z5096,Z281,Z281⟩,⟨Z1360,Z6064,Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z7514 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209⟩,⟨⟨Z502,Z5419,Z502,Z502⟩,⟨(R u93 Z1534 93),Z6424,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z5621,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u99 Z1846 99),Z6731,(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2750,Z3979⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4727 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1158 24),Z5864,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2166,Z7096,Z2166,Z2166⟩,Z2942⟩,⟨⟨Z308,(R (R Z5154 u60 60) u124 124),Z308,Z308⟩,⟨Z1406,Z6144,Z1406,Z1406⟩,⟨(R u45 Z2331 45),(R Z7606 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨Z550,(R (R Z5478 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1592 93),(R Z6540 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2530 49),Z3718⟩,⟨⟨Z926,Z5652,Z926,Z926⟩,⟨Z1925,Z6773,Z1925,Z1925⟩,Z2776,Z4047⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4809,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5966,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R Z2215 u35 35),(R Z7265 u104 104),(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R Z2998 u124 124)⟩,⟨⟨Z347,(R (R Z5191 u60 60) u124 124),Z347,Z347⟩,⟨(R u29 Z1477 29),Z6222,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z7818,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨(R u12 Z575 12),Z5523,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1737,(R Z6610 u104 104),Z1737,Z1737⟩,(R u49 Z2579 49),Z3794⟩,⟨⟨Z988,Z5700,Z988,Z988⟩,⟨Z1957,Z6813,Z1957,Z1957⟩,(R u103 Z2816 103),Z4314⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,Z6012,Z1330,Z1330⟩,⟨Z2269,Z7355,Z2269,Z2269⟩,Z3105⟩,⟨⟨(R u80 Z390 80),(R (R Z5255 u60 60) u124 124),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1498 93),Z6352,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3563⟩,⟨⟨(R Z692 u16 16),Z5571,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6664,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,Z2660,Z3848⟩,⟨⟨(R u20 Z1005 20),(R (R Z5787 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2041,Z6864,Z2041,Z2041⟩,Z2840,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,(R (R Z5847 u60 60) u124 124),Z1138,Z1138⟩,⟨Z2136,(R Z7011 u104 104),Z2136,Z2136⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z288,Z5101,Z288,Z288⟩,⟨Z1381,Z6075,Z1381,Z1381⟩,⟨(R u109 Z2318 109),(R Z7540 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3229⟩,⟨⟨(R Z506 u76 76),Z5434,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1564 29),Z6432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2514 113),Z3671⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z5635 u60 60) u124 124),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u99 Z1853 99),(R Z6740 u104 104),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2760,Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4755,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5868,Z1193,Z1193⟩,⟨Z2176,Z7177,Z2176,Z2176⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z325 u39 39),Z5173,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1412,Z6160,Z1412,Z1412⟩,⟨(R u45 Z2335 45),Z7725,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨Z556,Z5499,Z556,Z556⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6548,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u113 Z2551 113),Z3724⟩,⟨⟨(R Z931 u84 84),(R (R Z5669 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1936,Z6795,Z1936,Z1936⟩,Z2780,Z4135⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4823 u60 60) u124 124),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1254,Z5978,Z1254,Z1254⟩,⟨(R u99 Z2224 99),Z7273,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R Z3023 u60 60)⟩,⟨⟨Z357,Z5217,Z357,Z357⟩,⟨(R u93 Z1486 93),Z6254,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2383 45),Z3455⟩,⟨⟨(R u12 Z585 12),Z5531,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1755,(R Z6620 u104 104),Z1755,Z1755⟩,(R u113 Z2603 113),Z3810⟩,⟨⟨(R u20 Z993 20),(R (R Z5706 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1971 u104 104),Z6833,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2820,Z4335⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4895 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,Z6020,Z1342,Z1342⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7371 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z434 65),Z5280,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1506 29),Z6378,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u64 Z2449 64),Z3574⟩,⟨⟨(R u80 Z708 80),(R (R Z5578 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1829,Z6684,Z1829,Z1829⟩,(R (R Z2678 u84 84) u124 124),Z3855⟩,⟨⟨(R u20 Z1009 20),(R (R Z5799 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2045,Z6876,Z2045,Z2045⟩,(R u64 Z2845 64),(R (R Z4459 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4698 u60 60) u124 124),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1143 u88 88),(R (R Z5854 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2157,Z7020,Z2157,Z2157⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨Z292,Z5114,Z292,Z292⟩,⟨Z1388,Z6082,Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R Z7544 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z511 u76 76),Z5442,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1568 29),Z6440,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 (R Z2521 u97 97) 113),Z3679⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5640 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,Z6751,Z1864,Z1864⟩,Z2768,Z4023⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4765 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R (R Z5872 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2185,(R Z7207 u104 104),Z2185,Z2185⟩,Z2989⟩,⟨⟨(R u103 Z333 103),Z5179,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z6184,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2339 45),Z7748,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3382⟩,⟨⟨(R Z561 u76 76),(R (R Z5503 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6556,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z3741⟩,⟨⟨(R u20 Z941 20),(R (R Z5677 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1943,Z6800,Z1943,Z1943⟩,Z2784,Z4175⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4859,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1287 93),Z5990,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,Z7285,Z2242,Z2242⟩,Z3042⟩,⟨⟨(R u24 Z365 24),Z5230,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1490 93),Z6266,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45),Z3462⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5548 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1761 u97 97),Z6634,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 (R u99 Z2613 99) 113),Z3817⟩,⟨⟨(R u20 Z997 20),(R (R Z5758 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1975,Z6843,Z1975,Z1975⟩,(R u103 Z2827 103),Z4367⟩⟩,⟨⟨⟨Z261,Z4900,Z261,Z261⟩,⟨Z1349,Z6031,Z1349,Z1349⟩,⟨(R u45 Z2298 45),Z7383,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3169 64)⟩,⟨⟨Z459,Z5302,Z459,Z459⟩,⟨(R u29 Z1510 29),Z6386,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u80 Z2474 80),Z3591⟩,⟨⟨(R Z746 u16 16),(R (R Z5584 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,Z6715,Z1833,Z1833⟩,(R u113 Z2708 113),Z3868⟩,⟨⟨(R u93 Z1076 93),Z5809,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2049,(R Z6909 u104 104),Z2049,Z2049⟩,(R u64 Z2851 64),Z4575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4607,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1107 24),(R (R Z5814 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2110 109),Z6956,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u24 Z2856 24)⟩,⟨⟨Z270,(R (R Z5070 u60 60) u124 124),Z270,Z270⟩,⟨Z1357,Z6052,Z1357,Z1357⟩,⟨(R u45 Z2306 45),Z7495,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z478,(R (R Z5307 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1531 93),(R Z6418 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2505 49),Z3632⟩,⟨⟨Z776,(R (R Z5614 u60 60) u124 124),Z776,Z776⟩,⟨Z1838,Z6725,Z1838,Z1838⟩,Z2742,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4722 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z5861 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2162,Z7066,Z2162,Z2162⟩,(R u113 Z2933 113)⟩,⟨⟨Z298,Z5133,Z298,Z298⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨(R u109 Z2328 109),Z7582,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u12 Z522 12),Z5475,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6512,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R u49 Z2527 49),Z3712⟩,⟨⟨Z883,(R (R Z5647 u60 60) u124 124),Z883,Z883⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6769,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2773,(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5960,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z2211 u35 35),Z7250,(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u103 Z344 103),Z5186,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1472 29),Z6212,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),(R Z7798 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3425⟩,⟨⟨(R u12 Z569 12),Z5508,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1734,(R Z6604 u104 104),Z1734,Z1734⟩,Z2575,Z3763⟩,⟨⟨(R Z984 u84 84),(R (R Z5695 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1949,(R Z6810 u104 104),Z1949,Z1949⟩,(R Z2811 u39 39),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4872,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,Z6006,Z1307,Z1307⟩,⟨(R u12 Z2255 12),Z7330,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3048 u124 124)⟩,⟨⟨Z380,Z5248,Z380,Z380⟩,⟨(R u93 Z1495 93),Z6278,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3496⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5556 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6656,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,Z2628,Z3825⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5783 u60 60) u124 124),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z6859 u104 104),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R u103 Z2832 103),(R (R Z4410 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4663 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z5839,Z1127,Z1127⟩,⟨(R u109 Z2122 109),Z6995,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u64 (R u24 Z2860 24) 64)⟩,⟨⟨Z283,Z5097,Z283,Z283⟩,⟨Z1364,(R Z6070 u104 104),Z1364,Z1364⟩,⟨(R u109 Z2315 109),Z7516,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩,⟨⟨Z503,Z5422,Z503,Z503⟩,⟨(R u93 Z1535 93),Z6426,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2510 113),Z3652⟩,⟨⟨(R u96 (R u80 Z817 80) 96),(R (R Z5622 u60 60) u124 124),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u99 Z1847 99),Z6732,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2754,Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4731,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z5865,Z1160,Z1160⟩,⟨Z2172,(R Z7145 u104 104),Z2172,Z2172⟩,Z2946⟩,⟨⟨Z321,Z5158,Z321,Z321⟩,⟨Z1407,Z6148,Z1407,Z1407⟩,⟨(R u45 Z2332 45),Z7612,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3321⟩,⟨⟨Z551,(R (R Z5491 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1593 93),Z6542,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2532 49),Z3719⟩,⟨⟨Z927,Z5666,Z927,Z927⟩,⟨Z1928,Z6775,Z1928,Z1928⟩,Z2777,Z4123⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4810 u60 60) u124 124),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5968,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u99 Z2217 99),(R Z7266 u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2999⟩,⟨⟨Z353,Z5209,Z353,Z353⟩,⟨(R u29 Z1483 29),Z6224,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z7825,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3451⟩,⟨⟨(R u12 Z579 12),Z5527,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1749,(R Z6612 u104 104),Z1749,Z1749⟩,(R u49 Z2586 49),Z3795⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5701,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1967,Z6815,Z1967,Z1967⟩,Z2817,Z4318⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4886 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z6014,Z1333,Z1333⟩,⟨Z2270,Z7356,Z2270,Z2270⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5271,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z6358,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3566⟩,⟨⟨(R Z693 u16 16),Z5573,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6676,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2666,Z3850⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z5788,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z2042,Z6869,Z2042,Z2042⟩,Z2841,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4683 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R (R Z5850 u60 60) u124 124),Z1139,Z1139⟩,⟨Z2150,(R Z7013 u104 104),Z2150,Z2150⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z289,Z5103,Z289,Z289⟩,⟨Z1383,Z6076,Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z7541 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩,⟨⟨(R Z507 u76 76),Z5438,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1565 29),Z6434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2515 113),Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5637,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u99 Z1854 99),Z6741,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2762,Z4009⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),(R (R Z5869 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,(R Z7180 u104 104),Z2177,Z2177⟩,Z2978⟩,⟨⟨Z329,Z5174,Z329,Z329⟩,⟨Z1413,Z6172,Z1413,Z1413⟩,⟨(R u45 Z2336 45),(R Z7741 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3337⟩,⟨⟨Z557,(R (R Z5500 u60 60) u124 124),Z557,Z557⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6550,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R u113 Z2552 113),Z3733⟩,⟨⟨(R Z932 u84 84),Z5673,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1937,Z6796,Z1937,Z1937⟩,Z2781,Z4151⟩⟩,⟨⟨⟨Z141,Z4831,Z141,Z141⟩,⟨(R u29 Z1255 29),Z5980,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2230 99),Z7275,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3037⟩,⟨⟨(R u24 Z359 24),Z5218,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1487 93),Z6256,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2385 45),Z3456⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5542,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1756,(R Z6622 u104 104),Z1756,Z1756⟩,(R u113 (R u99 Z2604 99) 113),Z3811⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5707,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1972 u104 104),(R Z6840 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u103 Z2821 103),Z4355⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4896,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1344,Z6022,Z1344,Z1344⟩,⟨(R (R Z2292 u76 76) u124 124),Z7377,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z447 65),(R (R Z5282 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),Z6380,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u64 Z2452 64),Z3575⟩,⟨⟨Z722,Z5579,Z722,Z722⟩,⟨Z1830,Z6692,Z1830,Z1830⟩,(R (R Z2679 u84 84) u124 124),Z3857⟩,⟨⟨Z1042,Z5800,Z1042,Z1042⟩,⟨Z2046,(R Z6893 u104 104),Z2046,Z2046⟩,Z2846,(R (R Z4503 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4699 u60 60) u124 124),Z35,Z35⟩,⟨(R Z1144 u88 88),Z5855,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2158,Z7029,Z2158,Z2158⟩,(R u49 Z2895 49)⟩,⟨⟨Z293,Z5118,Z293,Z293⟩,⟨Z1389,Z6084,Z1389,Z1389⟩,⟨(R u109 Z2323 109),Z7546,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z512,(R (R Z5451 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1569 29),Z6494,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2522,Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5643,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1870 u104 104),Z6753,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2769,Z4027⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4767,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R Z5922 u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2187,Z7208,Z2187,Z2187⟩,Z2990⟩,⟨⟨(R u103 Z336 103),(R (R Z5180 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z6190,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2356 109),Z7749,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3384⟩,⟨⟨(R Z562 u76 76),Z5504,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6560,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z3756⟩,⟨⟨Z962,Z5688,Z962,Z962⟩,⟨Z1945,Z6801,Z1945,Z1945⟩,Z2785,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,Z4864,Z174,Z174⟩,⟨(R u93 Z1292 93),Z5992,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2243,(R Z7312 u104 104),Z2243,Z2243⟩,Z3043⟩,⟨⟨Z366,Z5231,Z366,Z366⟩,⟨(R u93 Z1491 93),Z6267,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2398 45),Z3463⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5552,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1762 u97 97),Z6636,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2614 113),Z3818⟩,⟨⟨(R u20 Z998 20),(R (R Z5771 u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1976 u104 104),Z6845,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2828,Z4386⟩⟩,⟨⟨⟨Z262,(R (R Z4901 u60 60) u124 124),Z262,Z262⟩,⟨Z1353,Z6038,Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z7390,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u12 Z471 12),Z5303,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6394,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R (R Z2482 u104 104) u128 128),Z3593⟩,⟨⟨(R Z747 u16 16),(R (R Z5585 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,Z6720,Z1834,Z1834⟩,(R u113 Z2714 113),Z3874⟩,⟨⟨(R u93 Z1077 93),Z5810,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2050,Z6910,Z2050,Z2050⟩,Z2852,(R (R Z4579 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22971 ok22971)
