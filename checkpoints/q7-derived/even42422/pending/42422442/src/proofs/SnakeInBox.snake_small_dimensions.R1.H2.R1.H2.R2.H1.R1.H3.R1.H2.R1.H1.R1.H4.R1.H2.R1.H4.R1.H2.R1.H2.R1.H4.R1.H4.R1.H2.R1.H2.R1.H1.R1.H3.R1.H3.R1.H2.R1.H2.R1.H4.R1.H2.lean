import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s17669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645107840745496) (lf 57349) (lf 57349)) (node (lf 1062952877562298508) (lf 1130511269750145062) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 1745097) (lf 3309861)) (node (node (lf 9740205143287027277828) (lf 918821190502826014) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1405158271937331224) (lf 135249057988616) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 17248821457) (lf 3408241)) (node (node (lf 7822230220957885309074) (lf 8265060178308352278580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1614019) (lf 17181098006) (lf 1614019) (lf 1614019)) (lf 893029) (lf 13087506460)) (node (node (lf 8117414155484147122316) (lf 1130533257969762312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 121509793800333) (lf 1153052358839484472) (lf 121509793800333) (lf 121509793800333)) (lf 2007273) (lf 14227767363))) (node (node (node (lf 1335443) (lf 7379508360984463310872) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 1130538758749208632) (lf 12282388627) (lf 12282388627)) (lf 2056415) (lf 3178809)) (node (node (lf 13758472331) (lf 7822320294045380313118) (lf 13758472331) (lf 13758472331)) (node (lf 1548467) (lf 1153030365385375752) (lf 1548467) (lf 1548467)) (lf 8929278100447367282850) (lf 3416479)) (node (node (lf 100615582834835) (lf 8265105215404137693238) (lf 100615582834835) (lf 100615582834835)) (node (lf 1630279) (lf 130853024677926) (lf 1630279) (lf 1630279)) (lf 202317522370640) (lf 963857187447791646)) (node (node (lf 1368227) (lf 10403086356) (lf 1368227) (lf 1368227)) (node (lf 6510223377) (lf 1153051260938453072) (lf 6510223377) (lf 6510223377)) (lf 1720444884563509310) (lf 702645106632753168))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (node (lf 6936804533563976614036) (lf 1130533264412213352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101305037) (lf 3293509)) (node (node (lf 44531361898505) (lf 900819985864507438) (lf 44531361898505) (lf 44531361898505)) (node (lf 532541) (lf 82472901722126) (lf 532541) (lf 532541)) (lf 16443547813) (lf 1335312)) (node (node (lf 1253401) (lf 1144037459110920256) (lf 1253401) (lf 1253401)) (node (lf 44535120437257) (lf 114362497499206) (lf 44535120437257) (lf 44535120437257)) (lf 16443547861) (lf 963869287243235380)) (node (node (lf 10847144912192639614982) (lf 1130531059885998102) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 64327135043605) (lf 3326211) (lf 10603446288))) (node (node (node (lf 10134560903) (lf 8264961085922410414108) (lf 10134560903) (lf 10134560903)) (node (lf 100617327796375) (lf 7674512142180183867400) (lf 100617327796375) (lf 100617327796375)) (lf 17114587351) (lf 3490145)) (node (node (lf 46731190542357) (lf 15033172014) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 135249863294996) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 954852741401444376)) (node (node (lf 828746454143238280) (lf 123159664394326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15772262603) (lf 17181818990) (lf 15772262603) (lf 15772262603)) (lf 16577880247) (lf 116559171977280)) (node (node (lf 1908921) (lf 13959913552) (lf 1908921) (lf 1908921)) (lf 14430036119) (lf 3162391) (lf 109955995140112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 711652307095502872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 1130533259983028262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1843353) (lf 3260711)) (node (node (lf 9597722763) (lf 1144001175226794014) (lf 9597722763) (lf 9597722763)) (node (lf 1515703) (lf 7231952413996934955016) (lf 1515703) (lf 1515703)) (lf 1892581) (lf 3277173)) (node (node (lf 1237015) (lf 8265105214304626065460) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8560226081394077073430) (lf 1613893) (lf 1613893)) (lf 130307833233612) (lf 1008892084880957468)) (node (node (lf 10551960982613777399822) (lf 140754333794312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707854109071898132620) (lf 8560226106682844512324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2105529) (lf 15033720928))) (node (node (node (lf 1409359877) (lf 8264961083723387158552) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412501) (lf 1130533261996294212) (lf 64324987412501) (lf 64324987412501)) (lf 9224371956932425629850) (lf 3506491)) (node (node (lf 918820095354028164) (lf 8265060166213724373022) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564851) (lf 1153035862943596552) (lf 1564851) (lf 1564851)) (lf 7047258181) (lf 3359103)) (node (node (lf 100615582834823) (lf 13690830912) (lf 100615582834823) (lf 100615582834823)) (node (lf 963880284776317062) (lf 108863999754296) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443662547) (lf 1335342)) (node (node (lf 1315106070263537698) (lf 1130504671472320532) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 14027423944) (lf 1153052362329145452) (lf 14027423944) (lf 14027423944)) (lf 9445881521099734106302) (lf 819738698689216528))) (node (node (node (lf 1105927) (lf 9371954879332323426328) (lf 1105927) (lf 1105927)) (node (lf 9002857884217955877012) (lf 1130534364192292972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832738461) (lf 3293511)) (node (node (lf 1225023080250834952) (lf 112155286831150) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548469) (lf 17181032462) (lf 1548469) (lf 1548469)) (lf 7047274567) (lf 123156241842192)) (node (node (lf 31337759285257) (lf 123158724870216) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490512069) (lf 17181491270) (lf 13490512069) (lf 13490512069)) (lf 2023543) (lf 1008913530995081268)) (node (node (lf 1368229) (lf 1130538756467507222) (lf 1368229) (lf 1368229)) (lf 16443416773) (lf 3514795) (lf 98959536537616))) (node (node (node (lf 11208351879) (lf 1144000075715313692) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 6124994647185017716744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457348688) (lf 3195235)) (node (node (lf 83418980840614172431630340) (lf 1144031961552699438) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325151) (lf 8560226080294565445652) (lf 17114325151) (lf 17114325151)) (lf 7047274569) (lf 1008889885857701912)) (node (node (lf 1302683) (lf 9371954912317672259668) (lf 1302683) (lf 1302683)) (node (lf 59928820162629) (lf 1153022670682914852) (lf 59928820162629) (lf 59928820162629)) (lf 16577781943) (lf 123158389325888)) (node (node (lf 7181033515) (lf 16846225512) (lf 7181033515) (lf 7181033515)) (lf 9076798001593970114710) (lf 3375389) (lf 139646432968720)))) (node (node (node (node (lf 1335429) (lf 8264852997332330070040) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 140754334040102) (lf 1466419) (lf 1466419)) (lf 778323) (lf 3309867)) (node (node (lf 1155085) (lf 7527091324072197799966) (lf 1155085) (lf 1155085)) (node (lf 1515673) (lf 7305793433487435923464) (lf 1515673) (lf 1515673)) (lf 1876131) (lf 3252619)) (node (node (lf 47830836371475) (lf 109963377180726) (lf 47830836371475) (lf 47830836371475)) (node (lf 97926681115943859833552900) (lf 108862657576996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139654017663206) (lf 89620801388574)) (node (node (lf 999903581552459918) (lf 1130531059214909452) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 53331750395977) (lf 8560226107782356140102) (lf 53331750395977) (lf 53331750395977)) (lf 2056435) (lf 17046683715))) (node (node (node (lf 2483134469) (lf 1008889885857677336) (lf 2483134469) (lf 2483134469)) (node (lf 64324987297813) (lf 1130533262130511942) (lf 64324987297813) (lf 64324987297813)) (lf 794717) (lf 3440961)) (node (node (lf 25840603750411) (lf 139648580960286) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466539) (lf 78074720927756) (lf 1466539) (lf 1466539)) (lf 7852564549) (lf 98966985793588)) (node (node (lf 100615985488007) (lf 14227767360) (lf 100615985488007) (lf 100615985488007)) (node (lf 1646665) (lf 135252279214136) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 139651063988270)) (node (node (lf 1351813) (lf 1130537656821645332) (lf 1351813) (lf 1351813)) (lf 5839167571) (lf 17249067233) (lf 810733698323546128))) (node (node (node (lf 4764803079) (lf 819740897712652316) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508519) (lf 1130538762775740532) (lf 65424767508519) (lf 65424767508519)) (lf 8523620447) (lf 3424597)) (node (node (lf 12013707411) (lf 123151745286190) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 91269397528596) (lf 4362592311) (lf 4362592311)) (lf 7986798663) (lf 878287699444989976)) (node (node (lf 1261038683667218440) (lf 123158993305676) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 128106595147913) (lf 135253889826896) (lf 128106595147913) (lf 128106595147913)) (lf 65427854778423) (lf 918834390481076278)) (node (node (lf 1908903) (lf 16845684774) (lf 1908903) (lf 1908903)) (lf 1761367) (lf 3293449) (lf 376848))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 8559964864919107715080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 193520556818512) (lf 3342691)) (node (node (lf 99516339658901) (lf 900818886352961588) (lf 99516339658901) (lf 99516339658901)) (node (lf 175926223028284) (lf 101165136543766) (lf 175926223028284) (lf 175926223028284)) (lf 1908937) (lf 810737553593761820)) (node (node (lf 10478164998020038606868) (lf 10402988040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 100344827939109294114947140) (lf 1153022670817132582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17249001717) (lf 1008916278633300040)) (node (node (lf 1400973) (lf 16510050422) (lf 1400973) (lf 1400973)) (lf 14430150809) (lf 3522845) (lf 954875276826345488)))) (node (node (node (node (lf 1335431) (lf 10200924184) (lf 1335431) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 1130531062167699512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810643) (lf 3391797)) (node (node (lf 9887797105876965343236) (lf 10603724830) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 516123) (lf 9076680864566774104072) (lf 516123) (lf 516123)) (lf 1990891) (lf 3449251)) (node (node (lf 84023517546408279848181778) (lf 8265060179407863906358) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 7822338331541218279556) (lf 17181212708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449976937) (lf 10940039198)) (node (node (lf 319523) (lf 16845488142) (lf 319523) (lf 319523)) (node (lf 5436448785) (lf 1153049061244076102) (lf 5436448785) (lf 5436448785)) (lf 208914994659388) (lf 1008922871206674499))) (node (node (node (lf 4630814725) (lf 112160387203096) (lf 4630814725) (lf 4630814725)) (node (lf 99517816152213) (lf 140754334302278) (lf 99517816152213) (lf 99517816152213)) (lf 761933) (lf 3547567)) (node (node (lf 10604372102) (lf 918833285130780718) (lf 10604372102) (lf 10604372102)) (node (lf 9224227824150015983770) (lf 127552744914956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443613413) (lf 98966985670672)) (node (node (lf 7895918115861830975622) (lf 1008922871206674496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729796874311) (lf 127556503011396) (lf 57729796874311) (lf 57729796874311)) (lf 7852564533) (lf 12080930868)) (node (node (lf 1368103) (lf 1130494776001740822) (lf 1368103) (lf 1368103)) (lf 14430134419) (lf 3227907) (lf 86864505847824))) (node (node (node (lf 2617434119) (lf 954848888547033116) (lf 2617434119) (lf 2617434119)) (node (lf 65424633159703) (lf 6051198663690790535176) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 3318163)) (node (node (lf 1220629) (lf 1008918473160097838) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 114359142055956) (lf 4228309039) (lf 4228309039)) (lf 16577847527) (lf 900827138058944536)) (node (node (lf 10268893321) (lf 8265105227498765598796) (lf 10268893321) (lf 10268893321)) (node (lf 14027399305) (lf 17181769832) (lf 14027399305) (lf 14027399305)) (lf 13798700558169410289718) (lf 1008906383028650038)) (node (node (lf 1351817) (lf 13154607172) (lf 1351817) (lf 1351817)) (lf 14430134471) (lf 3457297) (lf 1144013269854748688))) (node (node (node (lf 9739988966106397196292) (lf 8265096193911231774748) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339772813337) (lf 114358336749576) (lf 31339772813337) (lf 31339772813337)) (lf 141302345490641) (lf 3309929)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (node (lf 565315) (lf 127553416003606) (lf 565315) (lf 565315)) (lf 16040960235) (lf 900827138327379996)) (node (node (lf 846763051944411276) (lf 1130511267736879112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 112713566560397) (lf 8560172056890246201400) (lf 112713566560397) (lf 112713566560397)) (lf 2023657) (lf 954875282128011340)) (node (node (lf 1941669) (lf 2097403) (lf 1941669) (lf 1941669)) (lf 1761433) (lf 3178789) (lf 14362001424))))) (node (node (node (node (node (lf 155653) (lf 7379400274593406222360) (lf 155653) (lf 155653)) (node (lf 61026049810471) (lf 1130512369261789222) (lf 61026049810471) (lf 61026049810471)) (lf 1745049) (lf 3326245)) (node (node (lf 900803497552822404) (lf 10603577374) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416639157) (lf 17180983304) (lf 12416639157) (lf 12416639157)) (lf 1153045214564942032) (lf 3457393)) (node (node (lf 7822230218758660702340) (lf 117659824472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1630403) (lf 7305658333195195957270) (lf 1630403) (lf 1630403)) (lf 893005) (lf 954852741669879836)) (node (node (lf 1302559) (lf 1130534357481406472) (lf 1302559) (lf 1302559)) (node (lf 8707854109071898132676) (lf 7674737355146901635140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007225) (lf 14228676692))) (node (node (node (lf 1597587) (lf 7896017195049270280216) (lf 1597587) (lf 1597587)) (node (lf 16308953267) (lf 1130512371275055172) (lf 16308953267) (lf 16308953267)) (lf 1728715) (lf 3277113)) (node (node (lf 10537246853) (lf 8265042151815214858270) (lf 10537246853) (lf 10537246853)) (node (lf 1548459) (lf 8560226073697495678984) (lf 1548459) (lf 1548459)) (lf 1876069) (lf 3441021)) (node (node (lf 87421443301511) (lf 9371954895824997842998) (lf 87421443301511) (lf 87421443301511)) (node (lf 12027736542807803314182) (lf 135251071254566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 202317522337872) (lf 1008895937332641822)) (node (node (lf 1400995) (lf 16845537300) (lf 1400995) (lf 1400995)) (node (lf 123709085556937) (lf 1153052360450097232) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884026638398) (lf 711652306021711888))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 1130534363923857512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101304989) (lf 3342661)) (node (node (lf 44531361882121) (lf 918834384642424878) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074909) (lf 101164599672846) (lf 4094074909) (lf 4094074909)) (lf 15369543845) (lf 548880)) (node (node (lf 13745439023113) (lf 112163608428616) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259970569) (lf 127556637229126) (lf 57729259970569) (lf 57729259970569)) (lf 16443547829) (lf 1008905279020367907)) (node (node (lf 12282290311) (lf 1130533258909286422) (lf 12282290311) (lf 12282290311)) (lf 12544200348022960848916) (lf 3350935) (lf 954849988058529808))) (node (node (node (lf 11208302727) (lf 900805692213428252) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418967) (lf 8559955857719852957704) (lf 135801968418967) (lf 135801968418967)) (lf 14967038111) (lf 3514795)) (node (node (lf 46732801155093) (lf 17046683694) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 17181081620) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 954870333587488792)) (node (node (lf 237595) (lf 139652339056726) (lf 237595) (lf 237595)) (node (lf 13758980235) (lf 135256305746036) (lf 13758980235) (lf 13758980235)) (lf 17114783975) (lf 123151745286179)) (node (node (lf 1908873) (lf 16846028880) (lf 1908873) (lf 1908873)) (lf 16577650839) (lf 3277079) (lf 112155286831120)))) (node (node (node (node (lf 1106053) (lf 6641539518842936737816) (lf 1106053) (lf 1106053)) (node (lf 11142328842320922066958) (lf 1130534359494672422) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1646745) (lf 3309863)) (node (node (lf 11476787339) (lf 7527082316872943042590) (lf 11476787339) (lf 11476787339)) (node (lf 12416639129) (lf 7674674271766769500168) (lf 12416639129) (lf 12416639129)) (lf 1925349) (lf 3309941)) (node (node (lf 30238650343447) (lf 9371954894725486215220) (lf 30238650343447) (lf 30238650343447)) (node (lf 46734412161093) (lf 8707800033984021921814) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 89620801241118)) (node (node (lf 855771350710796430) (lf 1130481581190922252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8707854107422429315212) (lf 8707800059272789360708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1908921) (lf 15033172035))) (node (node (node (lf 2483101701) (lf 900803493190172696) (lf 2483101701) (lf 2483101701)) (node (lf 31339638464533) (lf 1130534361507938372) (lf 31339638464533) (lf 31339638464533)) (lf 1810525) (lf 3350935)) (node (node (lf 1171471) (lf 116558836432926) (lf 1171471) (lf 1171471)) (node (lf 1564843) (lf 8707908112678497615880) (lf 1564843) (lf 1564843)) (lf 7047258149) (lf 3383707)) (node (node (lf 118209782161559) (lf 954875276826345536) (lf 118209782161559) (lf 118209782161559)) (node (lf 1035937878814244998) (lf 114361557975096) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577880275) (lf 548910)) (node (node (lf 1315106069256880132) (lf 1130512368053829652) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 15034097868) (lf 9445881521099733975230) (lf 10200743952))) (node (node (node (lf 1006706695) (lf 7822131141761518780444) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424645268) (lf 1130537662727225452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1008927826794610844) (lf 3342663)) (node (node (lf 1204243) (lf 524334) (lf 1204243) (lf 1204243)) (node (lf 12685058205) (lf 8707908115977032499214) (lf 12685058205) (lf 12685058205)) (lf 7047274535) (lf 123158389325840)) (node (node (lf 10330428896601853558792) (lf 139651399532616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 110514274869385) (lf 127557308317776) (lf 110514274869385) (lf 110514274869385)) (lf 69826975260759) (lf 1144013272338382900)) (node (node (lf 11208532105) (lf 140754333909014) (lf 11208532105) (lf 11208532105)) (lf 14295802005) (lf 3547567) (lf 100059182383120))) (node (node (node (lf 13355835527) (lf 109961632350236) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 7231799291609604079624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457348688) (lf 3228003)) (node (node (lf 86321931657363) (lf 1144037459110920238) (lf 86321931657363) (lf 86321931657363)) (node (lf 1441187619047702584) (lf 8707800032884510294036) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1621353597059760200) (lf 1008913529116033048)) (node (node (lf 1269907) (lf 9371954913417183887446) (lf 1269907) (lf 1269907)) (node (lf 44535388872717) (lf 8707908128071660404772) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871) (lf 139651063988288)) (node (node (lf 10994736874783047434250) (lf 15838961772) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 15101255893) (lf 3391773) (lf 13422362640)))) (node (node (node (node (lf 1597573) (lf 810731499300438040) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 1130511270958104632) (lf 3691421747) (lf 3691421747)) (lf 778267) (lf 3359023)) (node (node (lf 15944059559947) (lf 100066161770526) (lf 15944059559947) (lf 15944059559947)) (node (lf 516157) (lf 7674728314962298044424) (lf 516157) (lf 516157)) (lf 1925351) (lf 3277175)) (node (node (lf 47830836371463) (lf 8265042165009354391606) (lf 47830836371463) (lf 47830836371463)) (node (lf 117111747322053) (lf 114360215797796) (lf 117111747322053) (lf 117111747322053)) (lf 16040935654) (lf 107212987432990)) (node (node (lf 8191210140077751713934) (lf 1130533258238197772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436448841) (lf 8707800060372300988486) (lf 5436448841) (lf 5436448841)) (lf 2056427) (lf 17047249022))) (node (node (node (lf 4630618117) (lf 1143997876692058136) (lf 4630618117) (lf 4630618117)) (node (lf 93089501971846011145191444) (lf 1130534361642156102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510321693) (lf 3473729)) (node (node (lf 86871016292486) (lf 8265096195010743402526) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466523) (lf 81373255860236) (lf 1466523) (lf 1466523)) (lf 7852564517) (lf 112163272884259)) (node (node (lf 118208171532423) (lf 14362001472) (lf 118208171532423) (lf 118208171532423)) (node (lf 44535120453701) (lf 17181376568) (lf 44535120453701) (lf 44535120453701)) (lf 7852679253) (lf 819754099167117364)) (node (node (lf 1876133) (lf 1130538756333289492) (lf 1876133) (lf 1876133)) (lf 16309199059) (lf 17249059040) (lf 10469212176))) (node (node (node (lf 1543626759) (lf 85766202310684) (lf 1543626759) (lf 1543626759)) (node (lf 65424767508503) (lf 76974940848136) (lf 65424767508503) (lf 65424767508503)) (lf 6510338079) (lf 3424599)) (node (node (lf 14161191059) (lf 13422362670) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 101165002326036) (lf 4362592303) (lf 4362592303)) (lf 7986798631) (lf 711652308504789016)) (node (node (lf 1261038683667202056) (lf 139651667968076) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 14027399365) (lf 17181573200) (lf 14027399365) (lf 14027399365)) (lf 13798732086116386390102) (lf 12214362166)) (node (node (lf 12416508041) (lf 12348489755) (lf 12416508041) (lf 12416508041)) (lf 65426781003799) (lf 3326217) (lf 98960341893136))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 101164197019656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556802128) (lf 3178857)) (node (node (lf 117108525703317) (lf 918833285130879028) (lf 117108525703317) (lf 117108525703317)) (node (lf 175926223028280) (lf 107762206408726) (lf 175926223028280) (lf 175926223028280)) (lf 7449976939) (lf 819744752848519196)) (node (node (lf 10478164998020038606860) (lf 16845438984) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912724082885) (lf 8707800042780114944038) (lf 114912724082885) (lf 114912724082885)) (lf 2023669) (lf 1008916280780783688)) (node (node (lf 1941675) (lf 16846340214) (lf 1941675) (lf 1941675)) (lf 1843415) (lf 3359007) (lf 1008918473160097808)))) (node (node (node (node (lf 1597575) (lf 1008889885857529880) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 1130533261190987832) (lf 12282405043) (lf 12282405043)) (lf 1810635) (lf 3424565)) (node (node (lf 9887797112474035109892) (lf 963857187447767070) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 417835) (lf 7674737322161552801800) (lf 417835) (lf 417835)) (lf 1925315) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 117659958689846) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8412634141899923931268) (lf 107763280150566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449976913) (lf 10603749406)) (node (node (lf 352291) (lf 1130517865209397262) (lf 352291) (lf 352291)) (node (lf 6510223433) (lf 8707908152260916215888) (lf 6510223433) (lf 6510223433)) (lf 208914457788476) (lf 1008922877850550356))) (node (node (node (lf 10000343173) (lf 8265060162915189489688) (lf 10000343173) (lf 10000343173)) (node (lf 103916265447573) (lf 1130533262801600592) (lf 103916265447573) (lf 103916265447573)) (lf 6241755165) (lf 3178821)) (node (node (lf 86871016292486) (lf 954862082686615598) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548349) (lf 135249326424076) (lf 1548349) (lf 1548349)) (lf 15906676933) (lf 10939269136)) (node (node (lf 7896026205551489900690) (lf 1144030862041055296) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 44535120453641) (lf 129755526299716) (lf 44535120453641) (lf 44535120453641)) (lf 7852433461) (lf 13087703092)) (node (node (lf 30239724199943) (lf 1130504671606538262) (lf 30239724199943) (lf 30239724199943)) (lf 8929188018558074372242) (lf 3260675) (lf 86865713807376))) (node (node (node (lf 4764917767) (lf 1008892084880785436) (lf 4764917767) (lf 4764917767)) (node (lf 93694038668630720082395158) (lf 6789068426640514777096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101321431) (lf 3375457)) (node (node (lf 29139004465171) (lf 1144026463994478638) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228309023) (lf 127553281785876) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 918841536568459288)) (node (node (lf 10268876937) (lf 9371909871923351961676) (lf 10268876937) (lf 10268876937)) (node (lf 8560226109437932765320) (lf 135255768875116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13798732086115580952630) (lf 1335360)) (node (node (lf 1908901) (lf 16845930564) (lf 1908901) (lf 1908901)) (lf 14430134423) (lf 3490065) (lf 100059853537296))) (node (node (node (lf 9740205138888510980100) (lf 8265105201110486532124) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737953558553) (lf 127552476479496) (lf 35737953558553) (lf 35737953558553)) (lf 15101305041) (lf 3342697)) (node (node (lf 117110136348821) (lf 7822320306140008218676) (lf 117110136348821) (lf 117110136348821)) (node (lf 581699) (lf 129752439291926) (lf 581699) (lf 581699)) (lf 16040943819) (lf 918841536836894748)) (node (node (lf 990878240020267148) (lf 1130512367248523272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121510062301381) (lf 1153030368606601272) (lf 121510062301381) (lf 121510062301381)) (lf 2023609) (lf 954875284275494988)) (node (node (lf 1548429) (lf 1130504672546062372) (lf 1548429) (lf 1548429)) (lf 15101239497) (lf 3195173) (lf 15033171984))))) (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (node (lf 61026049777679) (lf 1130517866820010022) (lf 61026049777679) (lf 61026049777679)) (lf 1843401) (lf 3162407)) (node (node (lf 1006739467) (lf 954849988058660894) (lf 1006739467) (lf 1006739467)) (node (lf 12416639157) (lf 6789149491433807593480) (lf 12416639157) (lf 12416639157)) (lf 942183) (lf 3482023)) (node (node (lf 7822230220957683957892) (lf 123157382692916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1663171) (lf 7674728322658879438870) (lf 1663171) (lf 1663171)) (lf 15906726093) (lf 954870333855924252)) (node (node (lf 10551816850382935736334) (lf 1130537656016338952) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8117504253868195217548) (lf 8560181070686570725444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105577) (lf 14362001475))) (node (node (node (lf 7158066364012550996100) (lf 8264952076524132401176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 1130517868833275972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056403) (lf 3359035)) (node (node (lf 13758472325) (lf 7822338308443889827870) (lf 13758472325) (lf 13758472325)) (node (lf 1548443) (lf 8707800026287440527368) (lf 1548443) (lf 1548443)) (lf 7315726437) (lf 3506557)) (node (node (lf 100615985504407) (lf 13422362688) (lf 100615985504407) (lf 100615985504407)) (node (lf 98531217821732469624815622) (lf 17181229094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986913395) (lf 10939269166)) (node (node (lf 1466531) (lf 1130493676355878932) (lf 1466531) (lf 1466531)) (node (lf 123159329734856) (lf 1153051262549065832) (lf 123159329734856) (lf 123159329734856)) (lf 141304358953151) (lf 83565970915344))) (node (node (node (lf 13221666949) (lf 8265096191712208519192) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 1130538761970434152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832804045) (lf 3162439)) (node (node (lf 1225023080250851340) (lf 1008906378532012078) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499765) (lf 114358739402766) (lf 499765) (lf 499765)) (lf 1892455) (lf 1597456)) (node (node (lf 31337759301653) (lf 8265060189303468556360) (lf 31337759301653) (lf 31337759301653)) (node (lf 57729796874249) (lf 134153707094086) (lf 57729796874249) (lf 57729796874249)) (lf 16443416757) (lf 1008905283517022260)) (node (node (lf 15503646887) (lf 1130534358420930582) (lf 15503646887) (lf 15503646887)) (lf 12544308438262509879316) (lf 3449251) (lf 1008893184392282128))) (node (node (node (lf 13355786375) (lf 10469507100) (lf 13355786375) (lf 13355786375)) (node (lf 105015642742935) (lf 9002677715489687502856) (lf 105015642742935) (lf 105015642742935)) (lf 17114587295) (lf 3539297)) (node (node (lf 29139004465157) (lf 1008922871206674478) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819292319) (lf 7674737328758622568468) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266164902) (lf 963859940656201752)) (node (node (lf 253979) (lf 139653010145376) (lf 253979) (lf 253979)) (node (lf 1053954476615417994) (lf 17181868148) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17114783959) (lf 123156241842240)) (node (node (lf 1044936279761125512) (lf 15570108443) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 135804116164759) (lf 3408153) (lf 524304)))) (node (node (node (node (lf 1138821) (lf 7526983234382605828120) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852366) (lf 1130537658029604902) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1008923978503880856) (lf 3326247)) (node (node (lf 13624270987) (lf 8264952079822667284510) (lf 13624270987) (lf 13624270987)) (node (lf 1515701) (lf 8560117987306438590472) (lf 1515701) (lf 1515701)) (lf 1990885) (lf 3342709)) (node (node (lf 47830836387863) (lf 918834384642506806) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926681079912863791333380) (lf 8707908120375079010326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960495) (lf 810737553727979550)) (node (node (lf 999886538786652302) (lf 1130484879725854732) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8707854109071898083468) (lf 9076734940747651481668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1153056760913526968) (lf 15033983072))) (node (node (node (lf 4630585349) (lf 918817891968090136) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864357) (lf 1130538759554515012) (lf 64325255864357) (lf 64325255864357)) (lf 6510321749) (lf 3375425)) (node (node (lf 25839664226311) (lf 117658348077086) (lf 25839664226311) (lf 25839664226311)) (node (lf 1564827) (lf 9076842994153359736840) (lf 1564827) (lf 1564827)) (lf 7315693637) (lf 3506559)) (node (node (lf 100615985488019) (lf 963882476215304256) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486466154191170060422) (lf 127555697705016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577880243) (lf 123156241842222)) (node (node (lf 10773348927598900822020) (lf 1130533258775068692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15034097864) (lf 9445881521099197104318) (lf 954846689523597328))) (node (node (node (lf 1543577607) (lf 8264852999531353325596) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 1130537662861443182) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3244363)) (node (node (lf 1543675923) (lf 116553870213166) (lf 1543675923) (lf 1543675923)) (node (lf 1548445) (lf 82473304375316) (lf 1548445) (lf 1548445)) (lf 7986864231) (lf 139646432731152)) (node (node (lf 1261021641035644936) (lf 8265096218100487585864) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14027399367) (lf 129756331606096) (lf 14027399367) (lf 14027399367)) (lf 69826975260727) (lf 100066497396790)) (node (node (lf 1515687) (lf 11007123492) (lf 1515687) (lf 1515687)) (lf 134704470204565) (lf 3178761) (lf 4295344144))) (node (node (node (lf 11208417415) (lf 7822320292945868685340) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 7305586267904576503816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556818524) (lf 3260771)) (node (node (lf 117108525670547) (lf 7896026217641687826484) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047702584) (lf 8707908119275567382548) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1908967) (lf 734173611149213724)) (node (node (lf 1269899) (lf 1130484879457419272) (lf 1269899) (lf 1269899)) (node (lf 59928820162573) (lf 7231952430489609371686) (lf 59928820162573) (lf 59928820162573)) (lf 140204310192311) (lf 13422362691)) (node (node (lf 1400971) (lf 16846258284) (lf 1400971) (lf 1400971)) (lf 14430150857) (lf 3440925) (lf 1144024264971190288)))) (node (node (node (node (lf 1138823) (lf 819738698689396760) (lf 1138823) (lf 1138823)) (node (lf 3691405331) (lf 1130512370469748792) (lf 3691405331) (lf 3691405331)) (lf 12765570287955020955674) (lf 3408175)) (node (node (lf 15944059559941) (lf 8264961087021922041886) (lf 15944059559941) (lf 15944059559941)) (node (lf 499755) (lf 8560172030501967134728) (lf 499755) (lf 499755)) (lf 1990887) (lf 3309943)) (node (node (lf 47832447049751) (lf 9371846809433940754486) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377247941) (lf 130852890460196) (lf 125908377247941) (lf 125908377247941)) (lf 17047609578) (lf 918823944785068062)) (node (node (lf 1335331) (lf 1130538755796418572) (lf 1335331) (lf 1335331)) (node (lf 6510223437) (lf 1153035867104346182) (lf 6510223437) (lf 6510223437)) (lf 208914994790492) (lf 963886879429279828))) (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337380) (lf 1130537660177088582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 761941) (lf 3506497)) (node (node (lf 9597698182) (lf 9371900839435329765406) (lf 9597698182) (lf 9597698182)) (node (lf 2056371) (lf 108861046964236) (lf 2056371) (lf 2056371)) (lf 6778560549) (lf 83565232717840)) (node (node (lf 118209782210711) (lf 15033172032) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729259987013) (lf 108864805060676) (lf 57729259987013) (lf 57729259987013)) (lf 7852679221) (lf 98966985769012)) (node (node (lf 15369412773) (lf 10403102742) (lf 15369412773) (lf 15369412773)) (lf 14295916691) (lf 3162371) (lf 954848888546885648))) (node (node (node (lf 2617368583) (lf 918820090991198236) (lf 2617368583) (lf 2617368583)) (node (lf 30239992635415) (lf 78074452492296) (lf 30239992635415) (lf 30239992635415)) (lf 8523604055) (lf 3359067)) (node (node (lf 12013723795) (lf 1008916274136809518) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 107762072190996) (lf 4362592287) (lf 4362592287)) (lf 6912794663) (lf 810737553325326360)) (node (node (lf 84122774184073) (lf 8265096220299510841420) (lf 84122774184073) (lf 84122774184073)) (node (lf 15638012101) (lf 129757942218856) (lf 15638012101) (lf 15638012101)) (lf 13798732086116386390070) (lf 13087719478)) (node (node (lf 15637733513) (lf 12349300792) (lf 15637733513) (lf 15637733513)) (lf 65426780905495) (lf 3178765) (lf 12080021520))) (node (node (node (lf 40133315338247) (lf 123155772080156) (lf 40133315338247) (lf 40133315338247)) (node (lf 1515577) (lf 107761266884616) (lf 1515577) (lf 1515577)) (lf 15101321425) (lf 3211625)) (node (node (lf 117110136316053) (lf 12080119860) (lf 117110136316053) (lf 117110136316053)) (node (lf 175926223011896) (lf 108861718052886) (lf 175926223011896) (lf 175926223011896)) (lf 7315742795) (lf 878301993364799516)) (node (node (lf 85837127663780156267462668) (lf 1130494775062216712) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 130306155323595) (lf 8707908129171172032550) (lf 130306155323595) (lf 130306155323595)) (lf 17249001705) (lf 13690830915)) (node (node (lf 1548453) (lf 2097179) (lf 1548453) (lf 1548453)) (lf 15101255833) (lf 3440927) (lf 1144026463994478608)))) (node (node (node (node (lf 1204363) (lf 1143997876691910680) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 1130534360702631992) (lf 12148170899) (lf 12148170899)) (lf 2056413) (lf 3359031)) (node (node (lf 10537246859) (lf 1008893184392560670) (lf 10537246859) (lf 10537246859)) (node (lf 11584834534455200006170) (lf 8560181037701221892104) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925283) (lf 3219847)) (node (node (lf 84023517546408279848181766) (lf 123157516910646) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8412670170696942895236) (lf 108862791794726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944145) (lf 13087522846)) (node (node (lf 417827) (lf 1130531059349127182) (lf 417827) (lf 417827)) (node (lf 53331750363153) (lf 9076843033735778336848) (lf 53331750363153) (lf 53331750363153)) (lf 2089087) (lf 1144030864524427348))) (node (node (node (lf 13221568645) (lf 9371864807339775852568) (lf 13221568645) (lf 13221568645)) (node (lf 103915996881045) (lf 1130534362313244752) (lf 103915996881045) (lf 103915996881045)) (lf 761885) (lf 3195205)) (node (node (lf 9346855575561) (lf 1008905279020367918) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362575925) (lf 17181016076) (lf 4362575925) (lf 4362575925)) (lf 15906676901) (lf 112161125400592)) (node (node (lf 7896026202252887867526) (lf 1008923970718318656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729259986953) (lf 135253084520516) (lf 57729259986953) (lf 57729259986953)) (lf 13724904574675183108148) (lf 954862087988478004)) (node (node (lf 56628540203047) (lf 1130511268676403222) (lf 56628540203047) (lf 56628540203047)) (lf 1744981) (lf 3293443) (lf 900806791724777488))) (node (node (node (lf 4765048839) (lf 7379508363183486566428) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 7231790284410349322248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17114603743) (lf 3408225)) (node (node (lf 46731190509587) (lf 14227767342) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341879) (lf 129752305074196) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 10201096216)) (node (node (lf 12416393365) (lf 123159530176596) (lf 12416393365) (lf 12416393365)) (node (lf 1663051) (lf 17181802604) (lf 1663051) (lf 1663051)) (lf 17114783987) (lf 548928)) (node (node (lf 15637717129) (lf 13288824902) (lf 15637717129) (lf 15637717129)) (lf 14967038151) (lf 3522833) (lf 12214255632))) (node (node (node (lf 9740205143286557491204) (lf 9371954881531346681884) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737953542169) (lf 129751499767816) (lf 35737953542169) (lf 35737953542169)) (lf 17248821469) (lf 3285391)) (node (node (lf 6641530511650192507012) (lf 8265042163909842763828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 614467) (lf 130851950936086) (lf 614467) (lf 614467)) (lf 1941613) (lf 10940022812)) (node (node (lf 990895282651873428) (lf 1130517864806744072) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 130306155323589) (lf 8560226100085774745656) (lf 130306155323589) (lf 130306155323589)) (lf 2105589) (lf 963882483530252364)) (node (node (lf 1941693) (lf 1130537657895387172) (lf 1941693) (lf 1941693)) (lf 1843413) (lf 3227941) (lf 17046683664))))) (node (node (node (node (node (lf 286727) (lf 8264843990133075312664) (lf 286727) (lf 286727)) (node (lf 11142112669538808283150) (lf 1130531060959739942) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 15101141145) (lf 3211559)) (node (node (lf 5033287691) (lf 1008893184392413214) (lf 5033287691) (lf 5033287691)) (node (lf 12416639129) (lf 7305658325498614562824) (lf 12416639129) (lf 12416639129)) (lf 106994141370981130044981282) (lf 3195253)) (node (node (lf 7822230220957885309060) (lf 8265096207105371308084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1728707) (lf 8560172038198548529174) (lf 1728707) (lf 1728707)) (lf 15906676941) (lf 1008892084880695324)) (node (node (lf 10551960982613777399830) (lf 1130538755527983112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8707800064226900869260) (lf 8707755023276515573828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248886969) (lf 14362894422))) (node (node (node (lf 872488965) (lf 100065759117336) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 1130531062973005892) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 3391803)) (node (node (lf 13758603405) (lf 7896125284738862252062) (lf 13758603405) (lf 13758603405)) (node (lf 2056381) (lf 9076734907762302648328) (lf 2056381) (lf 2056381)) (lf 7852597349) (lf 3539325)) (node (node (lf 118208171548823) (lf 954873077803057216) (lf 118208171548823) (lf 118208171548823)) (node (lf 1035945575462789314) (lf 107764488110136) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7718199347) (lf 112161125400622)) (node (node (lf 1351717) (lf 1130494775867523092) (lf 1351717) (lf 1351717)) (node (lf 123159329734856) (lf 1153052362060709992) (lf 123159329734856) (lf 123159329734856)) (lf 9445881521099734106334) (lf 810731499300257808))) (node (node (node (lf 13221798021) (lf 8265105198911463276568) (lf 13221798021) (lf 13221798021)) (node (lf 9002839869819446395028) (lf 140754334580840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832803997) (lf 3211591)) (node (node (lf 1225023080250851336) (lf 1144014369366392878) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499741) (lf 135249460641806) (lf 499741) (lf 499741)) (lf 7986815079) (lf 116559171977232)) (node (node (lf 31337759301641) (lf 116561655005256) (lf 31337759301641) (lf 31337759301641)) (node (lf 114912455614661) (lf 135253218738246) (lf 114912455614661) (lf 114912455614661)) (lf 1103514964915290292) (lf 1008905279020490804)) (node (node (lf 1035927981061849222) (lf 1130537656955863062) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295916741) (lf 3482023) (lf 1144001175226662928))) (node (node (node (lf 10134610055) (lf 1008892084880932892) (lf 10134610055) (lf 10134610055)) (node (lf 135801968320663) (lf 82472499068936) (lf 135801968320663) (lf 135801968320663)) (lf 1843297) (lf 3162467)) (node (node (lf 46732801187861) (lf 1008923970718318638) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 8560181044298291658772) (lf 17114325175) (lf 17114325175)) (lf 1908841) (lf 1008889885857439768)) (node (node (lf 1286299) (lf 8265105231896812109908) (lf 1286299) (lf 1286299)) (node (lf 1679437) (lf 17181884534) (lf 1679437) (lf 1679437)) (lf 17114783927) (lf 123151745310784)) (node (node (lf 1400875) (lf 15570526312) (lf 1400875) (lf 1400875)) (lf 135804116066455) (lf 3424537) (lf 116553870213136)))) (node (node (node (node (lf 1204357) (lf 86871619387416) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594819598) (lf 1130538757541249062) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 778333) (lf 3244331)) (node (node (lf 7453250302387237781643) (lf 9371756724247253647390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622745) (lf 1153022668803866632) (lf 12416622745) (lf 12416622745)) (lf 1876163) (lf 3211639)) (node (node (lf 47832447000599) (lf 1008906378532094006) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681115941660810297348) (lf 101166076067876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523735087) (lf 819744752982736926)) (node (node (lf 999903581552459926) (lf 1130494775330652172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1712209) (lf 9076843027138708570180) (lf 1712209) (lf 1712209)) (lf 2089211) (lf 17046986878))) (node (node (node (lf 1409392645) (lf 10201071640) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864341) (lf 1130531063107223622) (lf 64325255864341) (lf 64325255864341)) (lf 6510321741) (lf 3408193)) (node (node (lf 25840603766799) (lf 123155906297886) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056383) (lf 1153049057083326472) (lf 2056383) (lf 2056383)) (lf 7315693605) (lf 107212852977692)) (node (node (lf 118208171532435) (lf 1008918473160097856) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035945575395639430) (lf 130854232637496) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9224480056519836713138) (lf 139648916504622)) (node (node (lf 1482917) (lf 1130534358286712852) (lf 1482917) (lf 1482917)) (lf 123159329734856) (lf 9408965512754617893054) (lf 1143997876691730448))) (node (node (node (lf 2617319431) (lf 810733698323693596) (lf 2617319431) (lf 2617319431)) (node (lf 31339772698647) (lf 1130538762373087342) (lf 31339772698647) (lf 31339772698647)) (lf 6510338135) (lf 3490125)) (node (node (lf 10134659219) (lf 117653516058670) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 90169885884436) (lf 1564735) (lf 1564735)) (lf 7449927751) (lf 734172511369134104)) (node (node (lf 1261038683667218452) (lf 117661435084876) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 13490512009) (lf 134154378182736) (lf 13490512009) (lf 13490512009)) (lf 69826975031351) (lf 900827140072210486)) (node (node (lf 1368201) (lf 16845668388) (lf 1368201) (lf 1368201)) (lf 9003002017000365523092) (lf 3211529) (lf 112155286683664))) (node (node (node (lf 13355901063) (lf 8265060165114212745244) (lf 13355901063) (lf 13355901063)) (node (lf 9076626847213796245654) (lf 7674521149379438624776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348688) (lf 3309923)) (node (node (lf 86321931657349) (lf 8264961099116549947444) (lf 86321931657349) (lf 86321931657349)) (node (lf 1441187619047702584) (lf 91269531746326) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1908965) (lf 878288799225069596)) (node (node (lf 1286173) (lf 1130485978969063432) (lf 1286173) (lf 1286173)) (node (lf 59928551661581) (lf 8560118003799113007142) (lf 59928551661581) (lf 59928551661581)) (lf 9372058511608756486326) (lf 13423370312)) (node (node (lf 1925291) (lf 16846323828) (lf 1925291) (lf 1925291)) (lf 1761493) (lf 3490077) (lf 13690830864)))) (node (node (node (node (lf 1204359) (lf 83567179055128) (lf 1204359) (lf 1204359)) (node (lf 7717969971) (lf 1130517868027969592) (lf 7717969971) (lf 7717969971)) (lf 1827037) (lf 3277107)) (node (node (lf 42333143965709) (lf 918821190502973470) (lf 42333143965709) (lf 42333143965709)) (node (lf 516139) (lf 8707745983091911983112) (lf 516139) (lf 516139)) (lf 1892515) (lf 3342711)) (node (node (lf 47832446984199) (lf 7896125297933001785398) (lf 47832446984199) (lf 47832446984199)) (node (lf 8412670172896167502018) (lf 135250937036836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17047609574) (lf 918841536971112478)) (node (node (lf 303139) (lf 1130484879860072462) (lf 303139) (lf 303139)) (node (lf 53331750395921) (lf 8707908146763358076998) (lf 53331750395921) (lf 53331750395921)) (lf 208914994790460) (lf 1008922875703066708))) (node (node (node (lf 4630683653) (lf 7822320290746845429784) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337364) (lf 1130538759688732742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241820701) (lf 3522881)) (node (node (lf 10604372106) (lf 819754091852234798) (lf 10604372106) (lf 10604372106)) (node (lf 2056347) (lf 114358605185036) (lf 2056347) (lf 2056347)) (lf 15638241477) (lf 89620666875920)) (node (node (lf 6715326495144419672198) (lf 17046683712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 40136939708425) (lf 114362363281476) (lf 40136939708425) (lf 40136939708425)) (lf 7852564565) (lf 900818892459933748)) (node (node (lf 15369412773) (lf 16845553686) (lf 15369412773) (lf 15369412773)) (lf 16309215443) (lf 3187075) (lf 1144000075715018768))) (node (node (node (lf 4764852231) (lf 10469359644) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258023) (lf 81372987424776) (lf 65424633258023) (lf 65424633258023)) (lf 6376054815) (lf 3391835)) (node (node (lf 14161207443) (lf 963882476215304238) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 108861583835156) (lf 8523358271) (lf 8523358271)) (lf 15638257863) (lf 878300893584719896)) (node (node (lf 10268893333) (lf 9371900864724097204300) (lf 10268893333) (lf 10268893333)) (node (lf 13490495625) (lf 135255500439656) (lf 13490495625) (lf 13490495625)) (lf 13798732086116386258998) (lf 954863187500105782)) (node (node (lf 1515685) (lf 16845832248) (lf 1515685) (lf 1515685)) (lf 12617996332616565440534) (lf 3244301) (lf 954862082686615568))) (node (node (node (lf 40133852274697) (lf 139648446742556) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737953558581) (lf 108860778528776) (lf 35737953558581) (lf 35737953558581)) (lf 17248821471) (lf 3260777)) (node (node (lf 99516339626117) (lf 1008905279020466228) (lf 99516339626117) (lf 99516339626117)) (node (lf 1597507) (lf 114359276273686) (lf 1597507) (lf 1597507)) (lf 7315742763) (lf 107212853215260)) (node (node (lf 121506572181645) (lf 1130504670667014152) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912724082829) (lf 7674728341350577111096) (lf 114912724082829) (lf 114912724082829)) (lf 2105591) (lf 13691805772)) (node (node (lf 1351821) (lf 2097307) (lf 1351821) (lf 1351821)) (lf 1761481) (lf 3490079) (lf 14227767312)))) (node (node (node (node (lf 1335435) (lf 6715425574329711493144) (lf 1335435) (lf 1335435)) (node (lf 16308936883) (lf 1130537659237564472) (lf 16308936883) (lf 16308936883)) (lf 1827019) (lf 3424567)) (node (node (lf 112710479093899) (lf 7527172388865490616350) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564861) (lf 8707754990291166740488) (lf 1564861) (lf 1564861)) (lf 1990819) (lf 3391869)) (node (node (lf 87421443301523) (lf 8265096208204882935862) (lf 87421443301523) (lf 87421443301523)) (node (lf 8412670172895966150788) (lf 114360350015526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315726417) (lf 954852741804097566)) (node (node (lf 1351843) (lf 1130485979774369812) (lf 1351843) (lf 1351843)) (node (lf 5436416017) (lf 1153049061915164752) (lf 5436416017) (lf 5436416017)) (lf 1720444884563640382) (lf 1008923977362178134))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (node (lf 134702322458773) (lf 1130537660848177232) (lf 134702322458773) (lf 134702322458773)) (lf 15101305045) (lf 3260741)) (node (node (lf 44531361898509) (lf 1144013269854748718) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575901) (lf 8707908114877520871436) (lf 4362575901) (lf 4362575901)) (lf 16443547845) (lf 112163272884240)) (node (node (lf 7896026205551489900678) (lf 1144031961552699456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729796874309) (lf 17181474884) (lf 57729796874309) (lf 57729796874309)) (lf 16443662517) (lf 954870335466537012)) (node (node (lf 10847144907794593103878) (lf 1130512368188047382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 64327135158341) (lf 3318163) (lf 918821190502694928))) (node (node (node (lf 9597689991) (lf 8264952078723155656732) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 7305577260705321746440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101321375) (lf 3473761)) (node (node (lf 29139004497941) (lf 14362001454) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 134150351650836) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 13087473688)) (node (node (lf 12416393353) (lf 139652204838996) (lf 12416393353) (lf 12416393353)) (node (lf 12175328511995280900106) (lf 135255903092846) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16577880279) (lf 1597504)) (node (node (lf 1515657) (lf 16845946950) (lf 1515657) (lf 1515657)) (lf 16577650887) (lf 3277077) (lf 1008906378532012048))) (node (node (node (lf 9740205143287027277830) (lf 86865713938462) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1405154423445291032) (lf 130851011411976) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 141302345474257) (lf 3375473)) (node (node (lf 7822122132367603810436) (lf 9371846808334429126708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 680003) (lf 135249997512726) (lf 680003) (lf 680003)) (lf 893035) (lf 10469531676)) (node (node (lf 990895282651873420) (lf 1130531058946473992) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 114912724033677) (lf 1153049060304551992) (lf 114912724033677) (lf 114912724033677)) (lf 17248985273) (lf 1008918479804039244)) (node (node (lf 1941645) (lf 1130504672680280102) (lf 1941645) (lf 1941645)) (lf 15101239449) (lf 3260709) (lf 1144030862041055248))))))
set_option maxRecDepth 524288 in
private def p17669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeee18383ba831b05a40c6419382d2064a0c5c16903152ef61638bbc86370c0418d431786020c5a631c4df18c52fee2c78bfa97b701c45ed4beb86022faa63dc37f063531e615882ab04d531de09a80b698eb047c0124c73895207062658199182a07025f8c4db06551816264860517e230ba638c0d50279191611381028c1b18ac306460583320bec302864503820c9412683d1027931be1b1838898db04f400e80b48c0711443014c6b80fe305660a84ea98d312a42648c28813f112404f466989be19a2633c1a103c93196600842901ae0eea187c2f9061d314e0cc81c0989706642658c52864713241914c1f8332307c1028c4a84cf02f403d41c780da068413381c698c70c0c03783e706591a7602c869c98c30524117827e98bf12c41e0853c84ff094413f807e86ab12dc1aa468d8c1a14f4315868c86ab0f2c1aa46258d56189414e4c5d814e03fa62dc4990a2531661278c4c98af056c01d808298ab15ac137431d86020c722f0c69b0bc1314e12781c08c83192432085588ba701442e9807c80ff066403f4c51819a046a620c2fb04b230e46268381988219221bcc38106f210a260fc4cf06451a562ae84a08c83196434a45bf8b7e1902040c199009e01fe2698c1e800301fc00080808c970be4016830e8ba7174c315864b1839156e27c851286ab0c041aa45578ab612142ab4c4f8332134c12c81c086ab01141aa4c4d833213540e0435586aa0c72625c649188206fa624c2e908ca063a623c67909d530d6127822f04fe30d2622c3cb01fd310e0fd81f10571310632c860a987f12942754c3d981219ca607c3030696303a5f0c07117c1304625f83c91821199e18086668007013408d800300f930ee12c8c34987313441ea83248ba330bc028867900fa09c632c85d084df09bc15482708c43065c3104c35833230d261bc00b027130d6265805903810c9e18183268d3b06640668145049e070408d86090bc719f42f1424b8aca159c09d424784960a84123466987be0c9a09fc4870aa619a434e868e827704fc00b813a8b53159c2d44c3385aa114c3404c31819e03f204fc01d013e2efa617c4c909d530b60678138985709dc418495187420e644a84c2989d6309e339869b0c8a0c8a0d5c197006206aa612c0cf02052f360b48bcd085113860d081c789c2071a611c0b503da0224100461f8d32187a0bfc16702fd1a1e34e86869843068c0f68024982701446094c1f84a2070260ec4d506470bec1914c1b85f6017419246898cfa1a2260cc04501fd305e0d084dd09410f6e06b83db077517ee2fd869d0b9d305628b867298270bec191807b0c8a1a6c2e64a1f943e08ac4d846518d321942608c30106ae303e01e831c981b12842c8852b0851302e16982ec861b0be41864c098d361912603c197035530160308082980316446004c0385f212a419f830c980314a42144621845612ac01a81ac84ff09fc302869b0c412ffe06780fe97fb063c174851497f7119417485ac97770b945dd46818d0211b25f9c2d317e52fbe1608431089e2fb6237868185e217d633086630c69063e0b4818e8b8b10e42818680820f17142fa41018202003c0834b1d808a0c62577c4fb06c901d603780748c0711bc2f3c5a3065f1aa432d40b98d32179a03ac30307ce137c1974049896e0c5a003c04d009e014403a80b915ea2c7402484c5000d074625581aa800f07445a18007000207245f74049809207445a181a1000e00040e381c904ce2c445a384ab098e180a05cc04d009e012c024830317da26d45608aef09c602e41978bdb08c60b940c74bed8606030c027804b00922fb45628b1f09c62f6c05c8135065d16a617385a897f3088c15c4bf7843609aa5fac04502052fce16082f097e31a6c33945af8b1e16ba311c67d0c452fbe58884ab0c052fb6024832986060ca2345cbed09d516fe2df868a97db2fa433a4beb8986011c18d4be98d3a17ea194c3e1069a0ca233dc4d70655180e275867b0356170e2e18602811f05b40474be586060ca2195c30306552f861818be48be72f842f94be78b1e071c26e84e10b5d2f96271832a97c706840e340f3859a03ca5f0c6ab0cb503e607c80ed004903ce22380f297bf0c0c1974bdd8ca611ba5edc1a109c6071a2ebc6910bad18fe074863f0bbf19f42ef463d8d3a18f25ecc5db0cb9194e34f865c8b8b17143294bd78c82196430045ef889217ba2d4c58f0b512f5630d86990d452f4e244848b0a211a0e0be86a48b8f171c3414bd18346069415c4bcf86c610a212fc2d104bd17ae31785db8d4217aa2e4c5c90bb52f3606b818e8c331a8430c4bcb860a0c1c2144bc982c610f40b84bc781b2053a5e2c69f0c5d2f0e07882f497830b240d78200977f05fc0bd82cb0205097e109825e977b10f42cc4bbb82d204940c74667897e0c7231bc5f90a2f1a6c30245158a2a124c28b40b7816e005405c45cb8b9618da2dbc5b70cce121a33fc20d0cfe184e35586129773033c012419182d20642340c5210b361a0434fc6a10d3d2ede0b282d505e206245dac62d17671aac2f945f78d5a198c2fb46a98d561aa25d8c2f1175f1aa4355862c8bdf059c05382cd02fd05f62e485ee81e7059c079817c85eb059c0be42f385ea0a4c1794bad82c610cc15f817088e7059422982d5030d11c6239840f08e12eae13d82d105e5) (ReplayFast.packedGroup 6 0x2efe2238bbe98b3011462c4ca380de328a334c3030cd118e602d8638991312fc644467d80e219f268ac181183e2e2207cc2f502fe022407c4cbf858e10f42ed869f02e232fc5de45e5886a038416381708b5711542f2443b88ba0b9c2d540978876025a337c56704d9104e227866e84af1aa42d1859f0826095c31240e9810a00bc07445a188ae04340c3432f88da0cbc2d04d1388ca0ba42d54d11824a0b941344695887a05ca270c06909c1025e04b81728ac7158c34a46ab85d21aaa67ec4b919f931de63b8c928ba300ac25585d0861f18f45f4830e991301146444d0f80c2033c0aa813c9a1b136c2884d01846206b225dc4bb1a012f5e12781c08f6312d43d84643896a00e432147b180721ec2267c05d099d190e63282310c851ec61868bd7180d1e9e68687a701c21ec2686c0e701c61e822f0c5f90bc2046a685c4a9061933de1a38cf686fb0d1c1be4bdd97ba166a1bec37d17d5177e02285de8b7f16fc62f4d0989ba156a683c16b02da126c24e802499ff136428943cd879a33fa2fdc5fb0c41101e20383f5064d341622c81889a0710f4163859a988b2ed417745df82d6059c62240e98bbe03a2680c35306fa0f2418b4cff847e041267ec4f9182d33de25d8cf699f705ac0b483e1027133e625d835319ef0df418d45c38b86121a678ccf1035533d61a68bf099e701340a1807899e31804138800099cf114c6734c51809a050c6284cef85aa0bba30fc2d104b60bbc30f863089f7164c27d842899db10cc5ea4ceb825e04cc012438386020c141c1446385ca118c09a818e824f118c093818e99d32f6423645dd8bba1992673c18919cb17cc2364b89875a0e1a551cb8915460cdc5c84ce3838609ba670c0f1048d337e2b284610b5533661658cd899bb15b466e4baf975e16821e2c3c50d453376095826c99b70b8c22c85a299b303c40bc4cbf81b232fa66bc4390b35335629583ba99a7159c2d543c58ca20f12668c5bd0c51333e16b85a0999b0b1429d8598834f069c27e82009997143c2d14cc98436091220fc41f0711331e25d831c85db0bb4315cbc50b350dc63158370846f0b1411b8598998b13f42cd4cc381e20912660c1af048532fe2988244997b0e642e24cbb89be0c9a5eac0df02e108de5ea823682eb02440ba4bbf81f60bd22f2c54f0b41052e2f2814a8c5718ac3524b0386ca10a22f2c5db0bc92a1e221817e94db01bc5f24a69960629b402e805b14d129b65818a8700b229b2581c04d009e0144581435186a22efa5dcc067177103460688224992701a4649400180fa001c0004cb988ba16aa65bc06b17e131961e08c64996b00b42e8465989860d4c32c4cb38cf232c626584ea995f00ac2e7819797d2065a62dc49518b532862618ca0861f12d41874cad80820c6262cc34918b132ae2538ca9805205242e84ca7805a01f2652c42901a60eea133c0270096099a651c3e1069219f2650c0470639327e1ee83d90851311e1388c46993b0f2c58e4c1f808a307a32cc0410cb1175611684b3035916d610d826c813316d42ea8098980b05646024c9b80b2093c6294c9987c22f9a614c05d099612a419a8c28992f00e419a8c95035919163228674992b2fa433a8c2e8c87190c2e181ac8d371a6c08d4c738c4212ac345464597d206b220dc24f18e50e3622482f4861f00e418781ad077a19121c3c38708360e3263dc517016a12bc00e8c7a992713745f14c9185ca09b2647c4c9184d323623686110cb9322e0678bf4990f056c6434c89879a0c7a601c3691805321e1de80fe990b0b9c15c4c4b80b2312a60ecc091839320e1748c8188ca064263fc4a909d531f612681c098f7093409e4c6b894e13aa34cc0330d313196258830e98c3043c1924c5987960c721c0c24f07013106145826e9873117c0c64c1f879a199a5f3c06517c92efe03286708d5711940c946a186c6023a34dc5e300110e0660e8381095d1a661b58c028d2713bc2bc85810a5e1282348c2e50d0b117c0c8417b888605ea2efc5df001119f6271832c8ce3135c196466f886611b2336cbcb18c9174619e85d08cd7059c5df4663899631aa267c4cf183d09fe027827e8cc306845f34659860231ea32bc04f18c1195602e8c408c730bec61c41d180ba31620cbc19703a105c60b18170830b05940c2418982ca06220d4c197035106b60cb81ac82e7058c0b9417582c605d2188c2f90621097e13b825e830f05940c3432585f60c920dfc199037d17c631c85f08bbb18e42ee464f8cc61982315c6630c9d170631585c08b7b19642de46498cb219222ecc6850bb1186e34c861a8c231a84308460f8d42183a20ac6ab08291876355861c843319f410c464d8cfa1a4a1afc69106bd16ee34885ba8b6b1a6c2da44878ce2121a314c66f090d189e33684868c2f19ac24344158caa1052308c65708290d7e326835e853b18a414e460f8c4e0a7210cc617043107ae30881ea8b77183c0f540098b7600222dcc5b9001116d62da80088b7b16f400445c18b820022626c4db064d12be02e8c4c835712bc0d543db860e0f6a60ec05d18392bbe1828aee963b0c0458e432980de0ca2024c301009114be2c8852e8b4f163c2d345ab8b1e16aa2d6c58f0b590d96182836482f3059c0bc417b82ce05ea0c0c16703010c661808318863f0c0418f432d86060cb2112c1a50449)) (q (ReplayFast.packedGroup 6 0xa8c48985310b32335c21584351a2a25520a9c1af19fa054c29885450b32335c69e415382a6091a67ec2c9071a054e06c8152907720ec05384491a36211421a8bc78b36166427e853105462f02489c4471a490db621c836d0b35228e48988d51a3e228a0f7c1ef178e0a0c67e4bc7830207bc16b859d1a4218bc2d98181051a0b045998bc3178d081e30e86130322063c0558109040e0a6c12d4cfd84360b5c16082f10c5e1a7c6a28cc0843b087409e41ef851a07ba2bac46505d211320f7c2c9030215d42c781ef035e352c10d856705ce06dc660824104da09ac2a2853f019e01b407f81390026118467e85ae9a970aa40c08d210c5a18bc5d982c11786201c42d88611a3e21322bac87d11d60b045e1862f17e507be0d7816903020b242c7846505d2063c5e8821d0aea086c2b382b9036e33041208d2704d607bc2a2853f09ba128400980fe8aeb060469a85751a41087610e80cf048115d623282e9031e04242ba4d2185e60bc415f8bc68aeb06043178575178e0afc5e14bc7900e09ec43045758c6202e4317818105822f0c2ba8bc7100d346616085988adb15b42d74ce18a1e14545b0459f9abe167a07ac54501ea091a062c51b0189274e4e9860e8a1b07a4286820c99bb0aac1004181851e0602661c5f7030d32fe341869498eb0424136441f882e107a5e1c69f0bb62f245de80d91a410606160818105ae0bc4317869f059231d466c8bc303ee10ac6a58ce098eb060416082d705e218bc34f8d450bb6359a0c0c18112c9150e2c981ef057106de16481b70a86090a12ac1651766184c12a86248b93116468c425784ae08220c9c5c9018d048e0918c748303064c6aa8d331aaa086c66e82a905920b04178862d0c5e2ecc34f8cbf1ab203c466181811a9535666b1885a9a9f335c46c4d4d909a02bc42d41938326353469a82c105e235942ba4d4d81e234cc69a82c905820bc4316862f17661a7c0c085991a4314c46a0419388ca0ba469081928aeb34d41608d6905e1064e17484650aea064c2858d35044e167412582c11a9e23541cf82f10c6617642e380c70a4601cc2738d588b5332045e4457585d211946938bfb0b5215d42b885651a99353e17484651a9e35ac5f98d6581b20b0431785db1ac935ae17484651a9e2fcc6b4c62f0d3e0b046a28d409a9b06bc0f28d4d048d359e6a080d91acb2f2443a4d0185a6083c6808bf29aab0b2410d8d549ac721346ab887a830310ac20784390302062405388a89ac310f42cd4d5f8536080c12e4d5d85be06226adc69f0b35354e21e82c71aa605c26acc1af03c9355e05782df1a453556173858f02d2344409282b90d5607b403480b49aa71a0c5de4ac3816e34cc5614d5181561aaa6a7cd4919b1352e29885989a9306440448d309a7311945dd4d07976a0612640c5eb05e131765da82f092432ed40c442a985a60b54443424b9a7224144b28921049615dc154466188520d8c69845a9838e198403486aa889b19840348c8085530b042d48d3505e218bc34f8cd7089a16bc15482c11a6a0bc4317869f18ba3302649c5ef1a5d317629885451a8a16642f78d3c889b349c22645a99a4e0b04173844d0b5d092e1608bfb0b5234d4178862d0c5e2ecc34f8c5d0b5a169c154829f197e335c2058565049635442f78b0110c2213408a887a98bb2fec226c44d1a66353a490c965120a34e462e89208327324c330806d0325317668382c11a6a0bc4317869f1a92335c31880b905920fdc200840b035e33041518247043a03646a98c5d040213f46a54d538582256441d89191a5e043c0a74c5d807e31726a4c5310a8a35242cc4d07843615f46604cfd89ba068467e84a103de0ae4100803f1a0d34be160883b04f62462490c4f105820cc469789210b1a15942b38401081634d4178862d0c5e2ecc34f81af1982335c1238b19043a35443d885ef18322cfa490cd2f0ae60fdc20589f716ce2ccc490821b05ce354c26e826a924304ec4908b009aa70b242c7821b05ce0ae40f785129a5f102c68985671a5d354645489590b4220ea6a7cbb7115d0a8e15882a304853536687818e979b063c5e6813c9243094c4148921021a2252297c21f0a5d352e2cd8d49886a25722dfc5bf18c9351e1c583530711351629885450b322ef421a88789a8715dc6934d41835e091a4acccd712b134fe66b88a89a7b10d44aa4255840e09540c245c98b9218d269dc2d505a2225269ac2d31a6934e614689049a6f17ac1794d3585a2231268cc0af0311092668c82489a67238405788ae9a63063c0c88067016934be23282e91a26063c0c8856500ce31b2696c01d027934ae1d58b529a53017c3554d2788ca0ba42d74d2581f6060241dccd7107503e622380f89a47115c0c4462783ae08022aac5550c9a189a690c0ab0321347e057810b03092efe1658bbe9a3b045422b81869a370b2407d80a70301335e2818cd69a330ac41004d17847208022b4c5610ad21282680c6130c59324610d8c9099e30b2c17a4c97806233c225ac4b5192d31a619a8c68813f003404f4ccb85c2332a259c4b31a0133761738cdc99e700a46794cc38596330a5eac2c317a90006013800099830b246604219833a08620f5c19b03d516ee0cd85ba86bf0bf41af4c35828a30d22d5c2dd0b551a56163869499f701bc67d4ccd886a3332632c03718c9) (ReplayFast.packedGroup 6 0x5a42c78c830506063c0558109012e349c285814b023a2f5414d82131036029416c862d0c4a079c1f78c710571052e16185e90bda176c2f886130c3618bc35380a505ba35845de85c101be2eac10985390a6a052c11988d10ec61d9c015820b09fe301c0de85c2812f0424161816305d205a42c785490aca04f406a82b90a86310c0f381f302fa1a0c1618163012e2f2406c83151a6a0bc4316862f0c4a1a7c63a417d8bd2176c0be861d0c5e0b74109825f053a0b6446842dd918a2fcc487408f9a261574174858f02d2119415c82dd0449001e0b180fb05d2163c0b48bd10b3a00c40038749117a23dc16382d30496156c17888fd120218b43178633073e184c2ed869f0bb216ac6b0809109fa0a242b38d270a16084431281e7040207240d8826f025a04941b1808f104a108e0558422800f03ec2b38d270512001c09286ab04de070c0e281c903e1001e21e80fb05d2159c693850b05120934232859d0062320c055861f0a8218bc052855b04fa2f5449785f10d4e001a052c81b17e620c2003c18f05060b0c6b08bbd09fa1404117822d014a34c4611800d03b207240ed8c3114ae2b4456d8ab3000e030c0e0896b15b102960fb80a518622b3a30fc43d05862cc430f8bd5103620c437386e905a62fcc680862d0c5e134c309869f0a1a35845de85010aab14d42aa461f858617a42ed85f10c2618bc35382f31ac22ef446887630ece140427f85350416134c2aa431386260eb22adc2c70ab517f62e08c2a85d7084c17545ab8d2a217a2cfc3ad16a5153621e85ea85d709dc30f42dd81aa063a11bc53b086a038c11b429b858617f45e4411d8586324c4144119999a247a002c11d000a046207dc03105360b7407d885b117a23ac46288d1057e09dc177862d0c5e1aa42ed85ab046a20ec47340fb85360b7401880fb10fa248c4858941057e09dc175862f0bb608d44b4843d17aa212207dc5b301f50786071887881f724d414d82dd01f60b740188875057e0bc431686a903c2026c1fc890883c30afc178862f0bb618b4354823508060fe44b340fb9a4218b4317887500620afc48289f50a822ccc0ef81cd03ae07845418b2516322d640cc804f099600ac2558c070bf22fa428b867518a613ac109859f00ee18942a686e901f51a0e11a86831999259e04d89668bd709f42f58bd49703217c433827d100d0a6e018829b10fa23ac4858941087a2fcc31785db046a2f544b488498806212214dc5b305120a6c0188b8110b622f446882c305ae0bc431785db046a100c4724b81806224145c0887505861504317877112692e062d982890a1e158e28a8b80853700c45998ce1117a206c13e88d084230a6c1088562844308841364c9381be2f2263ac22917792f1e144826a92d70cc41d6456d85ce15b23b4c4d7094117f606f80e710890b762fe88c505ba23aa3b2cbf3176e18bc2078d5a8b8309e413e890e8a830b1c2a043b585122cca1d9c3b5076608922b1c26b052f06e4104420f81b603942e0420b841e0a5c10543f19aae17244b583f112d115062ed869f179208bc5de43158ed21d9449789390ac60c542a083ce8b2f08c45de4235858610dc0738170834f0b142cb81a704692f0e16882ee8ab7156c3418cd697830b6c68e4b7f80be02d25bdc0e114ad2dc600580fe848b0914021824288b31164171818696d30b8c682442380ee031a1e7c4450716108c1e74131923a24d413d8840825b04c4096802495830ba46a44a9b801602d2547c1091aa10a8e1518082928b059c5e584490efd244e1738cd291ab0b9413548a380de04f241dc3ef11c91dce2ba81e484af0b8430982568ee30b5c17841bb837a06ec668459f85b21aa430e859f0c491a8e5e282f08bfb0b6417089228bef11945e545eb8bd60bba2d1c4370b45175e21b82bf0b4703840b8455f8026008c07f455b858e025a29fc0b7158114be1638bc8876f0edc2af853f0a5d13c659282511665113619a8a9a854701846944283831e019c0c8423988ae0b8c2d581151985053616f814c82970b1c0a58bc8843f08e415c41f18ab6308a0f7c21b0ace09aa018c03112690606030813c82a70b1c5e1414d8a1e17242fb8cda81f707a42db40c98ace344a018c28d0061026e22a8cca80630b040a682d705e218bc34f862d0d5207bc16481af0062086c66082410a6203ec2cc840f086a168c28788e4806306040f782c1029a0b5c178862f0d3e16742d981af107618b4354803104f6335c4628d2f1996029c2078bc6806306bc16082d705e218cc2ec862f0d3e05bc1138b6902a600c403b894880632a3c0f181cf16fe2dc425584cb035217f45f485d70cea13ac66b839f0192031c01880850135054e5b4833109e2054c0f28b7f17b612ac5bd8c950351054e19881e3039e2dfc5b884ab09961a2c0d4414d83de0b240c08227049606bc0a9821b0506330412080d901f60b040f886a30d4e02e42e58bf305e2206c47588d5059e01dc2b38c75029907c629885990b2e10ac21c843509fa25540538d1482a7060416081ef1a6a054c178862f0d3e335c6494153851a34d416082eb0c6202e4317869f0c5a2ecc0d78181044e092c0f78167059220ec0f8815300e6259403b858f0ee21dcc4518cd708ca0ba44a2844d0572029c0f2821f178213bc27685050941054e0d78153107507c616481f103e6))) (q (q (ReplayFast.packedGroup 6 0x12822f4c4c90996280a191ca2f144e0cdc4bf405780ae0c8a2f3c3950a060e222e4c4a9066a30ba2dfc22f0b7d170e2fa8bc28b83143c30141f5874202bc0fa45af85aa114c5f641f588a610c40fa45ab88a60e222d0cbd90825165e16485430a2515d602f80828ac700ac03d455589aa306a296c2e9031d148e6408bac88ab0b5c22a8baf053513ee00b8b7089ef042c16d821084930b240d7824889d310f42348653177912ce26b8326878b333429d83c482e30b0c0b844238b960bca0f7c28503dd027e0b3809e87e300d425943b5858633b21d9c02b16250ebe02e8604871b019c63d438b89da1a4a1c4c43117b90d8e22885e708d903d614780f486c3114422987c6865f0b542d04315815e3572189c45117d90bae244832c85bb11c415dc5f505e50aa606980fe853b0afc0b9429b85821dc2131c05118d108ce119831884af12dc18e425585ae080a125c451065d08ce16580f7008205e2112c19f18cd085e16a82f0842b085410b8ab7017a29e210bc0bf0182294a10acac51562030c52a421188a633940c3420d8b1e086c642420980b22f5a103c4950775080e16086a31a3107d623785f30311064e0c982f283e30054696409b8136001c05b8d33012f17bc04b409b8136001c16681f081df028c077817883e30ba4232818f17f6344c10181f103e9032617480c919be04f20fac26303e907c66898bfb09b21194174828319060b240d781f084070ba40b4854319fd07f60068a9a83f7003400580b283eb03540f9c52d044907861608277199a2f1460541bd859a0e320d3cccd12b9061617085c88263037c0f0409b92ca061449a80070062026c1488b33026222f413b88c4826300c428785ef026224041608cbc82630af413b8cbd1231026e0c2813111c200c4482893505e618b43548ccb081e18bc34f82bd198a24d415e82f30c5a1aa4287809b0c5e1a7c00381850ac6075c0d38ccd19ae25641f78954834f18b416680a70402079c12b891c830b0ed449a8007006206140d38ce11179069e16b82bd05e218b43178bb30d3e17bc0d38ccd1a7e0fc46a741a78d52118c0798ccd12ce23920c2c031120a09f4420414b8582166a08ec4df181903ee28a84e481bb0fdc1d740a584fa34dc5ea4095850e3442003c031012a217c42d8867000e2fcc316862f17661a7c0528d58800f025407d80070062217c42d886717e618bc34f8ccd10f20aec66b886f1906119414f81fb03fa34c4056c08d01b902560188905012a001c056893505520aec1488184815b0aec056814b05523484316862f1766176c14d811d087a17ac1f788111782211a0a5c0ad05520a24178862f0a822b0a056c8d11062227421e80ad17a90256018890501f6119404a8bbb000e0aec148814b1a6a0616178862f0bb61a7c2a081f502fb2c3c2cb8bc882971a0c0be4095800e0a7c15080fb030a0a7c07d8465031e042464180ab0576052c69a8d210c5e176c34f811d0d2a0bac0498095033210f45e48d61177a17ac06d850109fe14d440d86e90375052e0c7810902c623444878831087a084c16c85fd17aa17a40a586250406081a0c2c24d190602ac2ce85670512349c135850b0372061430f8d0104fa206a0c2c8d10416187c2a0861481bb11141c58313071102b601888f70d0624e42f48bb31aae0fbc49e409792a20eac562401d803a005c05a40078062001c04b885f10ce21346a682a905820bc45db862f08ae1a7c43d80a5999a0fbc43c4097814a001c07d859d00620b1c04b888d117a23dc47780af05be1d9412584fd11fa0bc41cf862d0c5e18cc5d982550bb6176468f818503ce16ac5e480c7104a042404880d900e6189c0b040a5849a001c07d859d00620b1c04b87430e8e223445e88f7015e0b7c12588fd05e22edc1cf862d0c5e18cc22b8bb30bb617640c285ab1792031c066804d012602540a1869a812f0b1c0b18007126a0aa4178862d0c5e176c34f85410d2a2f246b08bbd012213f4114862503ce08040eb8ac2811f159c2d7400781f600c4003885f10b6219c16082d305e218b431786130c3a1a7c6668cd710f221bc0478861014a15dc693850b088a119417481690b1e320c055820d03ce0ae41d98660811f219c42d80310512159c693850b011e0494355826f015606e4680408f85d2216c43382c105a60bc431686131a4e142c108824d0c5e1a7c30c885f0e121c1c232859d1702320c59889d30156079c0f48d0109a635240d385390aa9001e07d859d0062001c04b87430e8e22f447b88ef058e0b6412582f111fa18bc319839f0bb61a7c2ec85c70b562f246b08bbd0126025428084ff011e15dc693850b0a4613a40de8403120e037429981bb0c52340405685bc837b00c441284231905023e163803111ee23bc45e82d905e218bc34f8d6109fe140431686130e8e1d0c0b18bfb0a16023c0f386250412085c10a81ba82330d8421440a5888a0b6423282e902d2163c5fd8d130a16152412f81090d5602ac10681e705720ecc27d8cfe812f03ec00382c30aea058c34180970522029434a8bc90122024c04a80db02fa34d4178862d0c5e1a7c2a08d61177a13f429c8535045218940cd81e709ee08040ec81db0816100c08c88e50f3232844a681bb16da2dbc1a18a84814b176c31780a502fb100c49c40a59a6a0bc204bc43d0586058c07d846505d2) (ReplayFast.packedGroup 6 0x12a41a181b3047e03ec31e867509d632c42f48075141d03ee00189d7036608fc1a184a90c960ef407d82710cf213ac6588485141a04742df89a681f7000c4eb81b3047e0d0c0da80fb0382283463289a683830d0c25485910b1e013c0e08281049a052430289aa836b12a41a1864b077a000c4eb81b3047e033c08e804f03820a04126814113be0f84451411d819e010c2c98427056e108420e819f1406283c1818c63023a102c0da8102847f0d0c25482af056a1524263826b09d619d4339863d0a2e02045018a0d00de31944d383e1019e055c09e41b3868612a42c884c10366131c27586750c7a192c1de81af0a8d06ce26083430952164c2138591056e108420e819f03660c0c250811d098a13ac33a86790c7a09c432580fb077a08fc2a341b38ae628da07dca0f1366013c0a4828080cf164c21382b7084210745168a2306060472000c0fb03660cf4028800100ce28342be8a1080cf17cc2628c2718d500060d980fb0be6275c001824f09b20f8c2b985f3098a019c0fc81f704d209fc184814100010c2619e85d284ff009c014898c84d3293465589ae80030cf4267826918d619cc33c838d04e2265c4c58149000109a628c8a4a80cf0cf42f984c5019e055c1e58ca106a609a451e8a3f099e129c4cd8067075d09a619e8c1d0ce631ac28e8a4c849f03ec19085f309ce13942c78514836703ec0ec89d712ea06cc2be8988836701742f981d9130a129c1278ca1077a0f2c4b6822f0366261c03f85250d19093e02e833106a6198c4be89870a3a13644c141b389b206ca023c047079903ee2f981d901f625ec0e8c4db03670e044c140fb93ae17cc0fc80fb140628c402784a50a3228cc26c8a370cc60cc465083cb079226ac32b8a3481f717cc26183010b26109c15b8421083a067c08e84db01f6293c28c8b5a81f717cc26d80fb1492282c252804f0cc60cc46508619079226bc32b8a4c81f70c2428c851d06fa28ec1a38ca10c320f244d68657149501e601380c300f5000e0ec8591055e163c15a826903b6000c4bb89ff143226ec2658079144203ec0d98a1318fe093c0e88a14849f132c02786730cf2145c6048271095e0c940878280836717cc26c8a1d008e076c50c851d142e146467c8a1a81f70d0c19e8a13142a137c2f9407983b6000c50c81d912ee07e450d80fb067a01e450a40fb8a92187c03cc4250a322872002c36f0619000e0ed81d90b2616440cf80030a92093c13f8a071382013c1288081028e182430585e304e201e4513802d00fa0c8c18181b3000a128203cc1db140e020430582710c12178c0a382510a9217cc002c1db140e013c2c781f71322009c0008079066202f44ce80fb016e01ac0c18be507a2001213fc27f0a3207e44f6437d940a2804501837d141109fe001824f056a0abc13484c703f209fc50489b91416129425e84eb0ce6302431c841a897b0cf420dc425140509fe0fc84c7009e01fc28b867304fe27144e18c3f067a10944df427f809e01fc28b86730c1609c4263814704fe000461f81f903ee264a13fc14704fe089c027807f0c1609c41408331067a106c2128a2b194218641e489af186a2932212c5930b1e343220dc549084210941f48a2319420ef41e583c90ab1093e0ed81d912fe25d44b784cb049e0e044c184db12f619541ea8570870314640fc8980849f30ec28b867303b2164c2c8858f033e17cc4bc85c912f60c0c25084bd1302146428889828007076c15a82af04d207642c8858f0006093c0e88986849f16442c7824f141e074626f81d0849f013c12784df148a272462581470c1609c41408a2d07020cc465083cb0792186a140c343194d093e02783030b2616442c7819f0be61284251824f050207445eb89c8850316442c78280849f16442c7824f05030744522424f8b22163c1a18a2d03a30f7c2b7400383b60ad4157826903b216442c782810be6000c3148627064615bc2f483d103a20cf41a18a2283a307642b8897a800729a40e8800312fe25d420d897880070744001861483a316442c789c1139226fc4de85e90ade0f441928c3d0b91000e1278147000607446258a2e800716442c786090c16178c138800300fa0f44016856f1459185650389b9140628040a384a919690a060ec8a6903b613141408a0712ea26e45018a0f067a1364505861504e219e46358573141918560a3833d000201f44c7802d1402147432c8a04850307640ed828109b229144c389c9146e0cf462581470c1609c41c0c00103ee2652140c4c503b229a40ed82b5055e09a42728281049e25bc4e089bf067a323c1c04571866207644bf896f066a1a744bc896d08ab0f2c65042818c2a131462985170ce6182c13886090c46178c0ed81d905020e064b789c1067a31ac4e58571138d0a06140833107010a062c786610ca6260c5218147067a000c14084551229194e2c7850f0ca62452330c8c10ca715dc523833d131118a64c38a37066e28b2313c97514060cdc500461f93fe26ec50a86551441186e4d98c3514a115662f485591372280c4d38a0d04a60f5411788ec8ab309442ac89c7133e26fc253822f0a4a1a34257455998961824326855907aa28d461a89aa8ab3094434e88ed0ab214d44d846198986316230ac5771471181626f83e70add180e1f08a6c8bfb0d3c64c45f38b2616440cf83010986)) (q (ReplayFast.packedGroup 6 0x6e00d878c802716c4241400785a60bc2002c75f06520db41be8311085600cc15b865d0d3e197c2ec800508ce111c206858f08ca0c8c13f800719060c0c18080ab018e01cc1d5835a800f0c1c35f4005865200cc188800706520c4421582b70cba0db40028012800f10ac15b865d0d3e001a002c69f000a001e22280070df60c1e1608cd6800b1a7c2158467081a112c00383670e0a0b042cc80050b3500ce194846506da0c0c183856507d204d4192838f000e00cc37a432586520fdc2c78465064609fc18383030aca0fa409a837d06da119c23886650b960e94192874f17561b621d7c32f176a33ba192c32506060c0459b8b41066a2d2a1c7c0070da10e36160868086530e34194875e871b0e84362438788660afc2d7432986520e1621882c10b5d0ca6389838505820ca42f385ef0e2d0e1600386ee87070b0422785e686df350c5fd436d86de0df417484650816119c1d683030602063c0ac86c50ede0e841b68aa3066a0e0619e8a9286fb16142bc8d1286df1d7c1fc87870e3a100c16a8783085a08446198109022a0af43aa873b051609a21b6c30306022e0c1848b9081930324296436b821a08421b4c5f505dd0c460b48310868f0ba466f432988a61c72191c16708922f2a190c2e5024a16d2188c58f0bed0c1629d8ade85ef0ba4093426984360b9c33741f9866e29ea0f7c2e91a61008e1468d408027008c00980ff0e022b8c36f80e10f050776170836283ab197434f8ccc83a30b9c0f74177816a320a0afc41705e900ce1fb86f70df20e6c13d82c10b8611c2002c5330a6e102c1fb8331077a16142bb801b0856107420b830305ee0c040198b39168627945ab83c1077e134456d855f02ee11244a28ab90d661df4002844f0c7611b42db865b09ea1052019c40b066215dc01985330a6e0ef418182f706022cd45a383c1098e2b5c2af817708922ad435980050c7613fc2db4033899214cc29b8331000e0bdc27f815f08921abc019415f89920cc417b86b3006716dc3398c3e803710143b783030035001e18181d1000e006e00d815f0066277419981f882bf0c0c4ef833503aa27a2019c321064607e200dc30113b62cfc4ec8320800f0c040198303166a074419481d51672001c238865d0bb614bc19e8a7506621a7c5de801b02be2c9c0ac8af3186a073c58d401b8036004c041403383a20ca40ea83310036077419b833514f60d1c596803301221a5462b85db0be22b6c32e86a708e22ef41178304806707440ee833506520754198833714f60d1c596801b00262ae4019836918ae30140418adb15f2050406682690cba11c4003c0070d9509a613485410c7e1a7c1348bbd09620c421b4c49b091e0d9c1b7850916a90d1e00d801302be020a0eec1d1060607545a18b49068629dc18185770b1215f45a38b29168a1494254816f060607740ec8b1083bb0c0c0118013007208b42ea85ff0d12317c29e8c8715ad075618181d50b0a2d220eac347066e161454185790b02162c5b38b65166607740ea8b19164a13c401c84af0c6e17521a3c3010b0a2cfa194c1d106461614192c30306020c9459a833916710c96199833f16850c8e1818301167e0ccc5a4430986861132003c16f000d08fe0cd819d0c1d07d616f81f483b72fcc3b541d183a21e340ed81f9847e27844f1832116a507460ed876f087a07e4191830903a20c0432e85db0d3e09a42978695177a340c06c80910a6213f41e7878286470744191865d0bb61a7c34a836f1a050c8e0ed876f087a07e2184c1db08e207443b7865d04d20c920fcc1f908dd07463b781d103b60b1c21e816f0046004c2058401061211c407f86e303f219741c484e90bb613f4298869517aa0244124873e83a3076c0e8876f087a1a0c18281f908de19742ed869f0a5e1a542f28bbd1a060364048853109fa102c12486d683f3113c1fb878683a307e40e8830108f211fc4ed89d9179507e61808b3683b71dbc163843d03b607e4184c3f7080a102c200879f0dd61e6c1d88308864311f423b8bca8613168c07082818bda19441e141f9887a07e4140830883f310f40fc83098cba0fdc15b41f9871e0c042ed869501221a7c68184fd070e0c942f2840b0db5076e3b781db071e0c8418481f9087a0c8c32e869f1a060c042ed8695012213f41c3832588021dea191c2b707da1e0a184c38f07f60c243bd41f98f361dfc22281f886431dbc21e868304d2197420283f7060a0ade15b846c861b0b5c1774309888207e2182c6cb00621d2215bc44f0f0d0a0616385db0d3e0db434a427f872a1dda0edc36b06d2076a134c5db0d3e14bc1e08bbc849f14c406c8d52847f12044fb848108ea11ec4fc8bca83f30c141808383070a13f404881db997e340a0e8c301167d07061e083108097012c060834500f506d628b8c0918c2314a002c4ad006600120d9c24d07a2343a014c0510052052403e411d93be0cf44b940fb80e233d2040c04d028e0a0203ac5250b7d019e0168c02800307240eb81db000227a2001c5930b220c0c3b4400180060764000806712ea25e4614897b07c201bc0ec81d117bd019e000806700a231a44ed40678002275c001819f00ea2804511804f00ce020428b867301f60d141948a2481f7132c61f81f91451019e51185910b1e28b403383e709be318c251856f066231f203ac9d70006) (ReplayFast.packedGroup 6 0x68459082cf0b122cbc128874d0de6123c127875904620252207c5b300220a340cf81a508490ef624e84970a250e1e1428242817f0afc16a8453070e0bc405f892082ef006400f817686270b5c18943a385ae0b4c397438587762c0a18ac3c707b50c361d085c085df0b3c14f878905de1c9435d81f50e210bbe0d1819f05de1c2c1608bf3086218bc21d869f09fa12c410085ef012209cc37642ef8d820e841c24273857e0bc4316862f1766176c0b9840f08661c8c39683150d9108c616384310a4608c41014095812a1cd2135c5390a6a121a0cac2bf060a09d4177829107de18bc31a85db0c9e0ed420986e481d3159c1d1409581520ef424786fd034206943a284a104e6196c32e866517661aa42ed85cb07de1d0422780950daa0cbc38682e501d21d2c2b3826b04ea0bca074c1a1034a333c186854904ea09aa04ac44f0d6206540a080950e1a0b540c4847300a6044407444a1857e1ccc16882f10c6a193c139c3ef08261d02095c69f19ad02a637e84a10e721a0c09580a8812b06840d28094815310cc05486e1175a126c2ed82d505a2197438f8757082609cc3ca412b8d06068414884a50a8209dc32e87570256104c3ca44a58d060afc0d081a5094a33bc5e1871f1a221d5a252c2bf033e05f431744a1891e1bf43a286830f2d10ae21e82bf05e210ac101449f8e4e1c5405786bc885714c4317842b048d093e0d2819f0486093c120448f8812004414680110592123a11bc213046d0e8e0d081a505ce2f1a196c4311a3103f60b480fc860b0b54168870e845b15ec68940fd8b1e0ba45e840a981fa02a437040fd89420c1439e40c988a60c52054c6d501ce1b3a008c409002200840548443019102a6054840909220044010849f01fa0ff42a3822d07450c1606f8702845b1ae435b86c701be0c12112c1a1003200840d2813911aa04f2054c0a9081206840088019033e1624202858501060792054c0a908861024008802101930ff408182cd05e902a605483fd08120324010801101fa0e8c11284a115c502a605480210812004407e84970922006424f83fd07e610142a383a3065a020c18e8225094208b456f853b0e6d08963b084af0e7902a620480110032007c22e8225090610142208083015202cc10a43a3881212943704225881211740088019097a0e8c04184b50af615e411244b5893a125c25a44bd880a0ea2064c0190042117c06444b58a26169a258ccd70e2905f62ed869f0a8205f2257c70307c61e72256c5b1068d09ce0d081a505ca04d42b58272894b1b5434186ce8943038407186f0845b067c25080e3045a2b5c19b8ad4845b297c52e8a59066a298c2c5858114b608b453244a18d721bc403b8b7a825704ac62a449b858617aa247c011004206940cf82430482151407f40bd817a2a0a242c39b0fd511fe1d087aa818f031c2ee846e87cf094c1f3447d988a061a23cc4350c21113616a8c5d0629112e1ce847083df11940f74191815e341a009c45d002503e60c8828301f1111e22783fa888b06040078c0488770b0431582f0885703642ed852e884f2ecc23943e385ae08ae15e854c807f08ac1f14005811200fc00244218ace10ea20ec06b17c9102e5a88ac701822a021fdc42d08d903a629780e90d290f9e31c83d50c8100160028bb8825b00140964123800a048a07cc00501f10f36002856887870014675438b800a0e2a15ac00518410abe0028c16854f00142504025800a009212ac4cb009e12ac015825518a60a9c03e82790c8a32c2153c4ab188d095626584ab182906a665783ce823b0304609406f819e055c1f088a300de30b41728ca3023a0a145fb411d8796055c645407f87962fd202ac05504aa0f0c205811d13f201fc24083ac80ff27442be89d713de10844f1806b068a25cc2fe8c57136e30d44d140558786102c08e89f90afa0f34000857713a2273c4eb899913e60fec02a807f0c0e2fa40d44255823a102c1e189f904aa00044e889cf13ae266425580550cc60a9a12ac3c308160474273800104aa0792153c57713e5095602f83c30816047400082a7083a163c15a8c57048227444e789d705ea268c265862104562fa447f885d11e219d421e8c6b04a904761e182af023a27e42be8001056a0a9c12083e711f10abe4fc83c300020a9c15a81cf055e10962be8242855f27e41e1840b055e15f45f0800113be273c4ed83fb09690abe5f082af056a01141e5831d091210945fa8017019e2f8c2bb826c884b00040a089df139e17444b9411d88162f840e7811c8843277c19c89e2878b10d41e2441b807a0c62187c0cf02aa00ec187441584ee2f0a1fdc3fb13ad102e4f4858513f10fee11689ee87cf00041f389fb13fa08bc4d243e7943e08b411889a887c7051440f880b022a208a1e7c04f0ac50f3600084ab094e27f21e1c58913f10f064b1850f11bd0efe01d806102aa020a1d2c2d5057e10cc6408172871f09f41d7418597e62ed40c242dd87422fb215bcaf114e6050c569401b801e30da002c0050035076e1d082dc800b1d7c1c6800508620adc33285cb03b61cc21c6c43105ae11441c6436d874211c2194c2bd04fa0bba192c2c118650c3615f830c864729e4595814915b10c462288cca86070b842e0430196462d7c1028ac6856f11b4228879284ff0ce41a28a90806710d41d880e30789)))) (q (q (q (ReplayFast.packedGroup 6 0x1445a880050b9e18f4033869916b607fc55d4005836600a401a803900a20d6c5a88b3d150200b45ab804b158e01ac002804f1646138c02b4005836600e4014803500a20d6c540805b16622cf45ab808115fe0f840168b5100962b1c03e80790282052455d82250009016e0d98029006a01445a88b3d150200b45ab806f00b619d433c863d04e2342c1cc807a80b706cc014805b167a31fc5ab4051806a2a0404f8b4700a201c204fc34d007101760af818e80af01345ef83e115fd00d60d98b57006a2d6c07d80fe806b00e404f81d9162e030c5af81cf164600d40d98b5700522cf401c811d16c6190c570834f168e015c02e8ac7016e14542328bfc823b13e40148b3d097214241b387b081f70d6401c40c383662d5c01c851d013f0d645a84039813e03ec5a38029167a00e4540802d03662d5c33c8271023a030c5a8411d83662d5c0148b3d00722a0401686750c7a342c1b383a881f700a459e8039150206cc1318b568187012c5638cb704cd027e0148b3d03662d5c2548c2f09d62d1c039c1b316ae132c1c7406f809e073202dc1b3077a2d5a01cc1b316ae01bc5a384c900722c8c0148b3d0396074c58b8b3100b61724639830880b72bfc02d807183662d5c0148c69167901be1c780398072011e0ec8b16807306cc5ab80390cea011a01cc029167a00e40d9819716ad011e0148b3d095232c201ac029167a06cc5ab84a90c9232ca015c159088900a60158b570052078c540402b805600a41ab8a80805300a401a835516ad00d602380351645011e023806f03ae2c5a037ccaf00560cc4039806f162e0f3c1a98b510186102a037c1d7008f00ac1988b3104aa2c5c023806f03ee2aea023c4cb00560cc401485cd04e2145c33c8c4b18d62bfc5b180cf191217bc023406f809e0cc403c835316a100d6015806f16be0d4c01a8b5080df00ac1a9851d16a100d668481a8805700a40228c1f16c6129c01a806f013e2a0408e8b17005617545f4867502aa331c5ad851916be03ec6178b4700e22fc207dc33d068a2d1c07d8b5082ab0f2c014411d88aa00a204fc1cf00df00a460f8b63006a129c59183cb19422c5c037820904aa2bfc5408155013d01be01483cb19422c5c5918035183e2d8c08e8a81067a00ac5a385d500de17e457f8517189504765918029079600d40ad809f15fe312c3038be90239027e022831d0922033c030809f00490476014815b0796328458b8045198e2d6c58e81ab1576020c1bf840e806b00a401a8455162d00d659880350399027e0228b1d013e2ffa01acb3103be2a0402784cb023a00a402289f113e605741e58b1d198e2d6c07f803506fe0dcc1bd80d3019e2aec1288aff0356325c5a381b50bf1047601489f113e6077c540833d068a2d1c5a8815d079600d458e80d306e60dec12840ff8a3e2d4201ac045079601fc58e80ff04760dfc1bd817e805306fc5a3811d06922bfc1878035166206cc5ab8ae100522d8c6548c35063e2a02014c11d037e2d1c01a8b3103662d5c5708c1107922a04650833d005217ec58b411d837e2d1c08e8035166206cc5ab8ae106620d5c540802904e219e46358b630afa2d9a1a4c349061f06cc5ab84ab094e2c5c1878b62869300d459881b316ae2b840df8b4719522a0401e8c04837f00d459881b316ae2b841a481bf162e07246508b2307922d8c61a83698c062bfa0dfc349006a2cc40d98b5715c206fc540803d18222d8c6028aff186a0c7e0e78b2284cf14745af41bf823a00d459881b316ae099c59181bf04a9099e1a48be0823b00d459881b316ae2b8426484cb168e2c8c1a481c9194619f40e78b1715fe0f445408bdb0c4201340a180cd049a178201ac1b316ae0ef40e68ae103ae2c5c1b481df150200d4006800b00822aec2c18b6307e218041388267016a2b1a01ac1d7162e06cc5ab836903be2a040278035157604745b184bf07920c741a98b51195e01e208ec1b316ae12ac08e8ae0806b075c58b81b316ae0da40ef8a8109562b8401a8b63023b1a2c1f8403583662d5c5708035097e0f2418f831d06fe0d245a88b4701860474563436983ae2c5c0df830183be2a020dfc33103662d5c0dc804f067a0d145a38b5106d20034005804119ea2aec1ee85f90a2e06fc05a830087bb2b841f881ab16c612ec5ad436999ee2d6c0d98b5713e227cc1b484db0a260c9c24583dd04d1103e0328b5106722d1a1dec4cb039b0734591438f97c22c8a1b4c51916bd0c3e1e48ca0823b0cec08e41b38b0a2d9a061c0c3157607fc0d4c51f16b5030e0d98a81068a030c0d441b380be0d5c01e81df166230446028c5716c62bfc61a8ae080bb135402e830f0c0e191c62981b30aa90c26570830f0ce900160028ae084471584111826c8523002c5f2426986360c741bd8373078e10a2128c429193e11d4206424f801e002c09e42318b420ed20e0c2bd071d00de01b81c0840b0cfc18441bb850a09a202bc33900ad06862d88420826f06640dd40bb85062f3200fc36908d9006609b818303422c9424e84970032007c28980bb16c208145644137893a125c2898b610a1e1c645fd878e80430ef45b083bd03422c8414f80190042103c17482e70b4a2d7c118824f04a209645978afd052204da127c2cf0e9a0b04178862f0d3e335c2f7875084630ef414f840f0b4a2d7c173819f162a) (ReplayFast.packedGroup 6 0xfdc1be858901fa0efc09a80f7056a0ae400081e31a12079209ac3bf026a04bc08180430ee503f602c80fc81c72c745a08a79166e11c419b865b0fc2109c3de40dd87de01e42b2859d059a119c1e883f701ba0f842f78005039a0e9c5a98b410afa16142688b4f169614942a9864d0cee172459b8b1d195a05e206ec3f700f215942ce846707a203745f085ef000a07341d38b1f16a62bdc12c85850b12155c5a58b2b0d2e183462540dd87ee01e407180a7195a119c1fb83a7039a159406e8af7166e2d04002857d0b0a16242688b4f16962cac292833507cd038e230856501c60fa2064c0c9119504ae281852080f306cc09581f707de0fe403c41f7871a114409583f7036617bc21887e10fc60e44237865d0d3e0fbc0fb412b87ee06cc2f781ff0fd21fd43f682c1072211c4095865c83ff0e341fb85ef07de08cc0d987e70fc21f8c185839108ce0e9c59b41f78fce33343e940e3883201c203cc7af0ffe1f6407187ff00f21f620f1c2b11a2d077e283850500a10006000821e83b32a8c10283811705016604e805883af038c03c41d38912151a0e6c39d072e250a02cc0a300b1072e15e8414832302740c841bf859a10641dc807105ea028c08141b59256333447940dd81ba2d4a0d9c5ef08ce0e840d5c5b31a55017e0418c0500be06320d4c2ab05060ad20d2c3971251068e15a82b8833f010c100419784f208da0cac0170016040a0c8c0a30049061629580d7077503ae160854119dd017608f80eb00b902fe05f83a4824705fc204812282ff25840bf893281df0b34077417f82fe0b4c46f417f8ff20b040bec0ff05e105ee09b825c82ef16ec0ad41738a26349a091c123107d05362c88bf88247048c49988df0bde21cc21e82d317e610ec101862f09fa14c42ed829d0a5e024406c8249029901f603e826a82bf01f4107413780fa04da0aec07d0b71002603e800882b701f430b415980fa16f209fc07d027d01ae0f6806a824724cc04587f90246156c4a7412385821fe40ac815b08ba048a0adc2c102b6048e091862f0d3e335c46b895b030a229a0adc1a10b62056c46b8917114e0b4c5f9810b0321056e16084390a0632f421d850b059e16b20acc87308be1fe422182cd02fe352417483c1058232f44a741558a060e642e28521052a0a4c33f412d995a2c740bd408b81162582091cbf3053623a2045c7f9074224cc0458123071a258c09682c10862140c2e2843b0a160b446938567123504b62f7894e8117022c41f409f8cba19942a084228117048c3fc809f10e6022c499409f886221cc0aa812d11d20e8404f412d97e618d432783a10259055649f8039119d022e6418c4905d2119421881691a62022c0f88019029b237c48182d3093504f616285e6825b10c4237845112c5048e4b087f9086222b4229893305aa0b0416e402d858200b2083c2e500e6022434240fb85ae2ec466540c384c2035406140cd85a62fb2061c06d0279027e16383128133014c05880958bb61a7c03e82c7087a14bc0b98cd7019a00bc04c407d812a1e4406187810eba027c36e80fb05ee01f2061c3ef00fb01f4061843302c60bfc17e8c8d020e030a07dc0fb018503d60d780f4813f027c03e411d857e045422b847c820f113c3c2409581860e343ae407d8dfe1d7403e878b020e0e5404a41078bde1dd207fc6350c9e0db207dc71b08a603ea07ec2cd02f103ee0b282fd05fe10c464640f9886211b2074c5b30135019603282eb181d030e3c5807d8eba1b0c20280c3081201f42ce876d0dba01dc07480f90ea609ec39585150a1e29fc0ef8b2e81f3117c20282fb08c60b941418be5169212045a040e98e360534395407d880a1024074879108ba16c448983f30ea604ec3b680f90dba01f43c240f98da61c8403b827b021e299c0ef8af081d3102422f8791034212b417480c5990631241418c6c81870e7c3b640bd864e2f94244800b063502ee62480bb03e22bba04ac2f905fa025203ec45700fa041c19740a985220c6204ac2c10872025204fc2f905fe10dc07082810bad0256281837119ad020621c8503087501f617f82fb021a0f5a03dc5310d3e0cb203ccccd078a1a94208864f07f501ce22f806b031d01c6166817e80df01bc038880301ce20da038c0df01c621b2037c85d1042038447d4011802203e2001c011000501ae008812c80cf0044091405b80220f3202cc0110785015e008838a80a30044153402580220092027c059189d012e2b28d26808f10f4052403985c20c3201ac2e108620c32016c45308990066164820c80230064008802d091e16ca016c0110eb603a437e843d091e0b040d1819f02ee0c1421d82f104e613f4317809104020b2404a80a902fa06543c4402187b610a2008c75b003200d4248849d0bde14240168091059a059c36081a5033e0b0401083a300220bc45df828d0c5e090c34f853119ae080c21a877880430b042c780fd17a20b3c01082f10c5e18cc34f85d919ae12c4393849f018a1d9201ac2cd02ce16cc2c780fd05de2f4200cc0190e5100b60d1819f059a0802014cac9017a2af2002c1b316ae00a459e800506862a04023802d166200141988029167a06cc5ab8335168e01cc1a18a8100ca2f845918c5715c218842fc851719360da2016c1b316ae00a459e800506860c02002c029167a06cc5ab80351502)) (q (ReplayFast.packedGroup 6 0x5a4224840303de023421483bb092a12642ae81728003000402d81f7089e01ec3e4843105820b4c340407b889e0e8403d843105820e345f785e7071211bc45f82cf05a222e427e865d116e17bc2ed828b0ace0494136884f04de0a84158829d01220724100405b851e016c03380a3037e019c3d981af0855028e160843103ee113c1d082dd08de0334168865d10a2176c34f8bad065a03642988022813b10cc15f82dc80b70b24147816905ca086c19081b70a86016a033c0f119b233c4051809d082e019c0c68b7f02c1000600087ab00020e8407f8813071a20740fb81ab02962fba03dc2d307422fba000c431018e07443e481f7031204ac3e5865d00f600020e8c43117e618d4327812b03ed031e16084310116119c1d0831301fe07dc01b844f031211c45f7838903b6197414c84fd04ea176c34f832d0a6207440f380c70892029c0de81e9117610341d8847906ba351a0f4c40107962e22063c84f19062eb40558149018d079e00082c9035e07c20e8c8c7000222fa07fc0ff17e5062622782d103a10486090822081330b545f9862d0c5e2ecc0c48099030d033e0678c18833b079c14b8c78811f0b9c0474137858e084c06d8535045e14e4307825b03d204da0cdc19b033a189208ac115104d02ee1748cb90ace02ea099c843104e153c41f411d84ee047207cc84101f220bc099883880230b3400840bb8b622fec2568443017504ce0d082c119ae1a9c2e58bf3041e205207cc0f9106620f41608cd70d4e172c5f9881c80db01b40f240f9905e20e4062c50308720b5c21d40bb88ca0ba42c780ba8117119c01b808b018a04cc07c8431025619942e58bab125107c623282e918920a0c10e40f9889e243407c82c10cca172c00388c283a309ec00f41bb821e04344484133826606ec0d5806a83830e843e741bb818a00dc09181c10cca172c49481bb17e622e20ddc27d06520b4c0ed87ce8267031401b8133114e225c218812b0cca172c5f98880826704cc03580c5006e06ec218810903a20dac16a892883a307cc49641c1886204aa099c431006e03144a781c1111604cc44b41c18256196c5d980c5065e24a20d5c5671a4e074426e821b02d20b9c2cb406b818a01ac4a94133838209f40ed87be80d710c401b80c5129e04ac32d86a906220e344644001859205a417282850436332412282430a8606dc000805b00d5031601b80c50706048a095c44f08d903160d580c5026607dc227842f072e11ac32f85c70256142c1b7401983da00640f84133818a0e5c23383ab0265031610681ab085e00dc3ed84f70f760ba423280c4841b083401b8933085e113c236865d0d3e086c16481af0a0616542988386841b00dc3fc844f041907760ee83288357089401b8963070606aa112c451036606aa035c06b192106ae0d589368207309411081028357087c1cb84670355087e217839506061f32107c2d10101083609e88f48413075c49841ff886207320fcc50f06c506960d287e4823b0b6c08e4079874201e2000c23d0001078e16481e280e70b9403941f7806e048a032c34b00c907ce16a821083bb0b4c16b82d51111007e21882c1003d074e0e9858c839b143c0ee41a383e6068a09ac3950fe903f60a38a5681c32064057880e8193077c100403787de00da02cc13516b100de07e80c9006e016407083f9074210c4238865d0bb607341818853119a179440b41cd927621a42f2883281c30d1c05b80e1159104ce05b80e11589032606480fd806e1f92064c3ef07f20fdc06440e182662262064c3a108ce16cc070803708e2196c5d980c91131038601b805908ce320c62481fd07420eb45ff80fd15b2218c49380e1105504be28c8b58806f04bc1fb803708ce12142cf403787ee00dc1fc83b7025e0b2423385890b66118424283ad13c22cac3d5827b0fba086c2b682e703a206dc2a182ae837f0b4416987ca83670b042f3412f87de04ba0a5c2d1102904be09783f906da197433285db0b962eb40a580e117e620620a5cbf311b904be1b686650b9601645f98856806f0fdc02c80370faa1ecc34183ef0fed00de1f78059025e00da09ac335169104ce05788ca806f119c02c83d1075a2d4c2d9859d0aca0014099836707f216142be810116962d3c56c84a7098e14942a9868f0c7a2fa401b83f1166e3284589413388ce01641d68b530b661594002859d07a20fe42c2857d0b1204045a58b4f16562b642638525045e154c3478be90d0e0fc462f8b1317d62cda097c39d10d623e4341894681fb15946418d27196e0bdc5a0837d169603f419e82a314f103ae32e86650b9603aa071c0e30ffd03f65a08b4b066a0cf459b803d14f103de5cf85191741038e3db86830fb1037e06f80e3066a07e2071cb43068629da06fcb3516720cf453a40dd8f4e1ed43d680df0fad01e61ca87ee80b30fe402c40758a06052a02cc3ef00b2037403c85ef08ce0eac230859d07a2159400283f7090a2bdc5a9857d0b0a16245a78b4b1656149426385530d2e1934306867718962c7c5f083e9168206fc2e48233166d016608480dd08ce01642f783ab00ea0fdc1f08485077e038a03ac4670bde0eac03c8565000a0374166817901460fdc1f08485195a30145a98ad914f22d0459b857d0b120cdc5a780751655016603c85650b1e0b340b3834705d204bc02c81331a4e) (ReplayFast.packedGroup 6 0x21e00081a7120901e6000894880eb00b408f4031864e135c0db402d88120004016806b00620062038c001006101ae0008904805b1024000802d11c1016e000895c805b0004016800700b603a400c405b80b634e46248c83021202ac035805303c2072c316861d04be1524693850b02aa0004079895480d7000416982c50fe61f7c21c818880a7000448e4037800222ba016c403005a00dc2048001058a22cc44387c501d2078444a80010ace0b9c2f78121115201c465e8417028900de20182c5005a00dc01c82d505e218bc34f8ccd11b900e622b844c806f000420487fa806b000405788e0805b1024003401980021fea003c9350003014c228802d003200040358007006a00b601681f6800f001c42b402d8072001c029802d10021e9404e8816805b00640298001006e00b403c403780a600e400380370f9900e6003803901e6206201cc00700722372029c007011900e600c8153000100b6218802c806f100c00380bf08a2006400083a108de19742ed814b005b114416b802c800f10c40e68006803f0494620400780320004003803703ae01d400f8053024600e404483b507da176c32e8086803f001c00f8036810f112c4a54053800e08c443b4039800e257a01bc0530032000401b8039010e0b4c162817c810f089c003840301c500de01b80f300a500de2f780190002001c01b8123089e054c09e895680d710cc67483b480a7001c4214039800e24da01ac007003f17bc0354019803e0e8400c800700a600e401a80d1101211c433285cb03ba21fa01cc4030071014e00c8052807307dc00f8019007205ec01a8053800e22c201cc01f0032014c218803901a2054c4424053800e22d40a9888e803f07dc003836100321ee43e38ccb0d5a193c22387c308620c0c1cd84010f79006600f817b03ea05ec0ff817b000e1b3400c80530bde1eda00cc00708a61fd40d98018803f07dc03c83a10132022c068801f06ce114c21882c50b561404043409f8bb60b0c0b8823f02bd0266045808d800e238a045c1f500f10226003887680f31f440ff8075800e1ff200fc453006e007c0fa80d101de10c4162812308de197434f85990b3614e403a813d010d01d60688007027a236a016c2bd05b9007e229801f0322034200fc43108a6006416080fb000e1f6409a82bd0199006600387e9043e1f8a003c00701a2007c000801903ee113c1698431058203d45f640198032007e00380011132001c06881f50fc9001e003801f005a10cc052401f805a001c11881ab0411001e003802d03ae21c41f78873011600b4003844f003e215a016c07500f200b40fb844f011100b601687aa80f301e4016c02d011a02640fb844f02a6022420187f6813307dc0a98431057a113c003846701321ecc1d082dd0712033416884fd0346214402e8567024a320c14580f104dd02663da812910b10236201815b03ed022e003886480f3001c402402d83ee01d4003844f00f211fc21882bd005a022c0d74079889e023403c808902a6001c201884a811b113c21882bd05aa0b7404680070f6502360758412805b114c016408b8f46022621883a1013e11ba016c089005a028a044c7a10d6a02643d2407982a6100c3e1407583ee056c201882e80bb023404480ac800f07dc227807500ba031c15e843100f211fc23786650b96001c40c4079886209f415d812a80eb03b406380370bde048c045844f00f210c4237865d0d3e06942018074834b01e40d24191827a1f3a076c03701da048a094c2d305b903b62f7844f018e0af4218815303520b5415e82dd027a1fc2063c0ed07de031c02e893103ae20ba076c0c70246113c02e81290322089c23381bd014e03b43f283a1058a0e2427e807f03810646091815b82a624c202ec2e908ca089c2c7805c818f031c1f7815b032217bc09441918806031a094c08b027a20b2063c5ef044e10c401b815b018e197434f813d036904861438121032204a4671413785b204da0e0c401171106fe0308138836f0c9c65d849503a5052e0a58852803f09f4169801e835f0334400408f88ca023a0d5c3ef126506a62f388a4834b10c415e85ae834704f442a41898a0609dc17640bb881202ea050c0d111790236050808c82f7089c068406b828201aa045c141011505e616c817a82e70d4c134415b889e114c44d415383aa111a0a5c0d1046a23320a2c50b011d047e1fc8122813b114416b809c80eb01d4406408782ca11b432d8bb30cba0b8c1b1824b16d2116411f84f3099a152c1e9815b191a021c1af40ff8b1208b207ec581048d03860a280fc816303843d5405388660b7c229821119ce11b402980b1012a197207ac3a10f8103be1ca81c081a300044418019119502fe219842d10b1028e05f8800803310c4192400180320004465405d82d203bc166805d17760a0c56081a9034605e415c8d2718b6034200cc019000223d2033c1fd0ae9006600080a3003203d417b8123051e019c432893102a6197422340f1838602d200cc0a308ca0ba40b48c491a6200dc00c40a38146000449b80f10fca10cc01c40f190ca0a3c03340c7834a11a2051c0a3000220bc43285ef0115028e05182e1086607e2051c7fd07420b1c0fb844f08260e24274865d09fa14c42ed86950a5e024406c8248811b07b4350407b87aa2d2202dcc49023e320c17b84650b1e))) (q (q (ReplayFast.packedGroup 6 0x340c21e852f0d2a066c30785350a7213fc07280db0126007c08b809f02b201f40f5855102f1007e07285390a6a084c15f82d102c6183c12f81370aa205da004c01f0306002200fc00700e204c400f82f30c5e1a7c2d98001006610041798631017201dc071810f151e064a019c071010d007e0a0807904fa0044075400981d20006004801900e201d404c80010246001c04280eb058209f400080368013006403880a3003e022c0008123000e04f4178862d0c5e2ecc2ed80f3046a002445584030175002608e80088023044c019801f08ca0b94008403380b60b3400c8113014a041417280f50002048c04782890ace142c05f803304fa031c0508bf3086a0b0465e82d30c5a10ec0688613007500ce0528105022603d40008123017e023c285856700b60a2416682e505e618b431786130d3e00cc06380a1060e10d416980d1087600ee0ce81bd014e13f40cf810280670294082811301ea000409180bf05e6023c285856700b60b940b4862f0d3e18b43098289059a0c1c01980fb01de06f405382d302060674021803b022a053406440bf81e200cc05f4115851207140be41138b6604c2082c2e5024a062c05280750516049409881fd003a04140b08577039e09ba02dc08b00b600643418188816f000407440ad815a02da088c44118dd040600d8c04816f2e2c5c980b7154902b608080ad019e2a5a080cb8701c22a7a07eca7501be29ea062ca63019a297a055c0c50156038406f8a8c818b2ddc545802316f902ae544809716f1027658480e1160d026e2c580fc810b0cbc1608bb30c5a085a02eca83167e02dc5a440478202011c59c80ad1685011e06f80cd1669007e00380190116000409180a50ace011c14582e7049a156c00480c51906349c092801f0156142c26e8223037201a404d82d3010a027434181df00ba03ba04dc08b057e0bc4316862f0c26176c10584030135031620180c4808f022c04c80070032011c0c4410f80ee0542084cc010b1904065a08b37015e2d2a07fc0f507e6048c07c85ef108620bc40788050472002207ac59d0163210c07a80990002048c0d080b1022a203a058c0b10002068409d853e81eb210c04c82e908ca0a0c0c78c8300020684636407980f2042413c80be81e703ac5e0811e805b00b409140a987f202a2076c00b0639039e5a98b3f01be02b40738b58805f00bc45540e789662d2201bc17f075e00da011c3430045038e1cf802281c30d0401140df867e008a06cc33d0045033e19d8022819b0ce401140b7866e008a057c335004502b61998022812f0d14011404b82ae033a01ac3e5030900061f983ef000e006401a834705d202b4093846300f200042f78951075616245954001815a00d41748127000e118c03c8c490096320c63b80ab068e15941e8859d0202000400282f315a22b4c316819909a6161c2bf861315b62b7c09a8121094e1494286813e806b001c05680af003202dc01a8096815f028c06282d5015e0bc2062c0ed01c603d205dc0eb025608ac0764079825201e2057c62f0d3e021a056c3f3014902561fe847b08ea329203bc0770045018603081810d2204e2048c393004501660118059167d021616980a080f302bc13b80cc80df037c011403986b60554011402f8616008e4928085129601e420480790342244446982d3005e0b04178862f0d3e176c3168bb310d60ff41f98123178220d42d188a1087a03fc011806e805f01e42048039005e03e201cc079081200e441a4085810a21ac04a862f0d3e176c34a852f1a062ef404880d909fa14c412488f90d060f8c4a384031069025615f8770810b17bc0628942802b0c9c24a849317ca005400b838481030adc07081488003000405680cd01ce03ca01cc1a1122209ec1f98123021e2eac31880b9029e03640de402f87e6048c0d0891104f60b442d880bb05820ebc040889e801310f422b82d502ca0b040a5808105e2056c21d82030c5a18bc27f8bb30336176c0c3869502260444042802f001202540ac815d007207ac1af860f0c22149c1148218816b0fac18c406f82de01bc297405d80ba02d2011c2bf1a32340c29884fd0046330406c817503c5029603880188147029405f82bf0145029615e82c3014900d601a8036831301c40354001800201aa0bec4ed036207920a9c10d021e224a085c10b0376245a07bc15301ee146c28e8ba4825309ec13e811e824304a409080ee8137028404d823501dd05ee1a78be6819f0f2c0674171853e33720aac15503b2081413f415f95f6057c53e414599f605120afc14315b9042e0dd810b114d056e16085a882ab07640aa834106662a720aaca9506762e120a9cba9174e147c5d1414b85aa31746914149856e299c0a48acc828b26844b88143136904860908197014104c6044801881c7038c038868301d50006000813081f3000407c40e9800203a209ec0011a7504d60008d348257000440841298002206a090c0011189047e00088ee8213000448740fb8002255207ac001116503ce000884481e3000449c40ef80022392076c001109903ae000888c81c700043e240d180022402066c0011049031e0008906817f000447b40af800220a2056c001100d029600088668147000442f409d8002236204dc00110b50266000884080a316442c98050811b110c678408b800221d2044c0010135) (ReplayFast.packedGroup 6 0x17400d8067002e018200ec5790012006400684b30246014c0008033000a0174080801a802f13b4277805100d605a401b80d701aa046402b4013832a315a006c00d003200242c2800101cd00360008019001a00e43018071002e00640048001001a00cc058859d007219f465d801f04de04ca006c001003200240bd8046800f000400c8009006603e4003802100260034021801d02f6005e055814701fa29e2006c007001205ec006807d002200840098007006603e400c8009005a00544ea814712e100360038019001232ec00b80110042004c00c8009000e19f401980f9000200b4006802702d201ac00a40278156051c137810b0122048c549810d005d008600c8603000d007600c8009000e19c41a88033005a00ec02184fb00ed004e0048013003212cc003401780fe001a009c00700020064004802d001a01c403e8043002226d400a400f812a034c66a8108801b001c004817a800f00641d480010032001c00c80470b0a2d4a000c03f010e00640048033005a00040298027024600340098017001e15e4002801b80f62c0200bc0f908360202007c0010022010c03e8053007e002401683730852005c00783bb19aa14a42c640178002004401f807d00860dcc214802d0066002400c800d0026009c18e848d0776005c04180810145004e008804300fa006c18e8319091a0dcc010400d80020044021807d00a600fc00c8009005a004c172818f0116007400683730069007600c802d03fa095a009c00100fa00640048033005a004c0208256802700cc00c800100fa004c01e805e802700040298019005a3284004803303ca004c044824f038e01e2009c053003200b4270858d03fa199a000c0330012004c000806b003a010612781fd0319007601680330012006401f8013000201ac020805519420c746638319091200740248171050501260418be303c90076246806b06f20f6c1dd801d031900060098019005a0002020c019005a161402780488003000417281fd01150006663831900e6026400040138082004a022c0b10a9e1ea2020c019005a17bc04f401380660024091801900aa00fc043802d1942004c2c28577010a15f4020804b003604ec6028075048e0c7418c81e501ba1234061826507b6310c052806904290106002806d07aa2ca45a08b4304a6025c53b803d0106018c1378153104d004e0198087003200b46508013008200f402281fb042a016c0268ad714ae033c56c405b8032016a009c019005a095c18e8cc7063200dc0098bd301ed01b657a8af9019a2bda01fc06d0066177c00c802d194200240b4813b054a0acc12089b51342273401f89d480db05ac0b48019005a328400480330126006c0df813904ae01b2049c2ad056609b42bb89f6810f00240168019012501fe0048019096501a603480b280f3199c2c64075818a01d457380cf15d101de07c8007064500d6214866d006a163203ac0c5017e025c5724071814e027401180971609016e03880bb00b6033c5574071973e2e5406c8aa880b7033405d404f806e016a026c09b01b9000e0278003009a02b40168049006e095c020841f00b61614027c04d0006013c54f8aa5019a2aaa027c04f012e033c5cb404f973603645c940278022010c03e8c9d008a0f2c1bf837302e602dc246802701a601d41dd404d80a62d72006c04300fa0c6418b800d091a122c18a8365016d009e02280d30cd60aa2001c003004e29f40118b54804f0024259400381420134001807f167602a45f08b7513d601dc3018669161a2d6c12c804f0c0e18245f485e300e20f4404383d900f231441bc8ca115da2afc5b58c59004e128c24481ad0656089c0ca40718cd22d6c5f08b750c062c34027860b04e227ac0388b9b012610741e58acb15da030467940a981522cea050cb3b017a0284005832b091201e418b4003948228a425b8002815312dc259867b001601e418e404d809a01fe54b80090191013604b8b3b009a01fc05e89eb00e2024c1e58aeb0286180c585407f809a025c4f583e100fe01c45a6407f993a057a026c09713d602a4038807701920f4403c83df07c232845ad8b0b16260ecc5f0804d09562dcc12c804f0c0e18245f485e3035a314408d822715d6032c03f40c9805a024e5f280c9064d01de03a807701262f94064c48901d902a607c8077015101c6021807d06e601c405b83d9018f2f941938017040d03160628a60817f03640668a6081772e6404b8aa080e301c403e83c7016d02e61ed80b7802210a205ac14501f1029e5378a6b01be29c2052c03702da2f3a000c1110001028e07f800080c301840004095812a0002050c0b5000102360468000813f04b40004099820e0002009c013000101ce03980008127101c000408f950e0002045c6850001022661c8000810f116c000408588ee000203ec475000101e61f5800080ef0ffc000407587ea0002038c43f000101ae22f800080b7120c000405389020002021c47b000100ee2218000806f1104000403388120002016c3fd0001007e00f802d154e037c556402d804603845ce401f971e2a6404b8b8c8033101400040118002101402a400987e60002003c0e301221fba000c019000e01c403580890b6600040088053011202dc00485b30b3a02c4016808b02460afc13b8bc30c5e1a7c2ed862d0c3a0b441098163177a)) (q (ReplayFast.packedGroup 3 0x1f4127813b063a0c640b4848d06e602e2006c2890001001e000801900120a240154001803200040068053002e01640068007001200640008017003a004c1bb800f0246014c019802d0cfa05ec3018be5083a32ec27d826f000a02040148044803b279c4ec80af004627740bd89708027005c003800d00fa014c01b80010032002401680b7018e0162007c01d000e00340298167002e000400c8009006600b40078377011e0b2c018801300dd00760068053002e000400c8009005a02340188058801f003403e8007006e02dc00b801100a60024016800e802f00740048019000e003425985790246014c0008033000a) (q (ReplayFast.packedGroup 2 0x42c4858b00320024002817b189a001c001812f16c1001e01680330012006403e804300220014000817b000e2f94005832709120c74063858b06ea007405b400797ca002c00a816d02ce05ac05a84fb0049001600380010af600142c480090036048a003c0010b1600640048033005a001c037800d0086) (ReplayFast.packedGroup 1 0x3000216242c58019001200b40028b5316b2037c04b8b3f00ca2a0a002c003000216242c5801916a62d640668b488007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17669 : (runProg 6 (evenMask 217) (s17669,get4 s17669 0) p17669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h80 h84 h86 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u86 (R u84 Z1228 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1238 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1239 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1240 84) 86) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s17669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4907 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1146 86),Z6412,(R u86 Z1146 86),(R u86 Z1146 86)⟩,(R u124 (R u108 Z2282 108) 124),Z3495⟩,⟨⟨(R Z167 u20 20),(R Z5226 u87 87),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z6791 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u108 Z2478 108),Z3827⟩,⟨⟨Z508,Z5620,Z508,Z508⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u62 (R u56 Z2745 56) 62),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z722,Z6012,Z722,Z722⟩,⟨Z1968,(R Z7729 u64 64),Z1968,Z1968⟩,(R u124 (R u108 Z3092 108) 124),(R (R Z4623 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4981,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1292 93),Z6528,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2320 109),Z3581⟩,⟨⟨(R u86 Z283 86),Z5270,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u93 Z1485 93),(R Z6855 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2521 113),Z3875⟩,⟨⟨Z541,Z5693,Z541,Z541⟩,⟨Z1765,(R (R Z7419 u16 16) u80 80),Z1765,Z1765⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4231⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u56 Z2050 56),(R Z7811 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R Z3234 u61 61) u64 64),(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5031 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1354,Z6656,Z1354,Z1354⟩,(R u109 Z2357 109),Z3639⟩,⟨⟨Z360,(R Z5522 u87 87),Z360,Z360⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7053 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2557 113),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨Z565,(R Z5746 u96 96),Z565,Z565⟩,⟨Z1831,(R (R Z7453 u16 16) u80 80),Z1831,Z1831⟩,(R u124 Z2986 124),Z4446⟩,⟨⟨(R Z960 u20 20),Z6272,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2156,Z3327,(R (R (R Z4776 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5133,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1400,Z6756,Z1400,Z1400⟩,(R u109 Z2420 109),Z3762⟩,⟨⟨Z472,(R (R (R Z5561 u39 39) u87 87) u103 103),Z472,Z472⟩,⟨(R u29 Z1568 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2616 113),Z4094⟩,⟨⟨(R Z612 u80 80),(R (R Z5823 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u109 Z1905 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z3029 124),(R Z4526 u96 96)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z6318 u16 16) u80 80),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,(R u108 Z2224 108),Z3422,(R (R Z4849 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4923 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1170 u24 24),Z6432,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u124 (R u108 Z2287 108) 124),Z3503⟩,⟨⟨(R u65 Z221 65),(R Z5234 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6829,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u113 Z2506 113),Z3847⟩,⟨⟨Z512,Z5638,Z512,Z512⟩,⟨Z1712,Z7371,Z1712,Z1712⟩,(R (R Z2781 u120 120) u126 126),Z4171⟩,⟨⟨(R Z748 u16 16),(R Z6028 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1974,Z7742,Z1974,Z1974⟩,(R u124 (R u108 Z3097 108) 124),(R (R Z4630 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4997,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1317,Z6552,Z1317,Z1317⟩,(R u109 Z2328 109),Z3595⟩,⟨⟨(R Z295 u72 72),Z5280,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1489 93),(R Z6862 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2525 49),Z3880⟩,⟨⟨Z546,(R (R (R Z5717 u39 39) u96 96) u103 103),Z546,Z546⟩,⟨(R Z1813 u103 103),(R (R Z7435 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2927 113),(R (R (R Z4390 u39 39) u87 87) u103 103)⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z6192,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7845 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3259,(R Z4739 u72 72)⟩⟩,⟨⟨⟨Z88,Z5050,Z88,Z88⟩,⟨Z1358,Z6676,Z1358,Z1358⟩,(R u109 Z2364 109),Z3649⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5533 u87 87) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,(R u49 Z2578 49),(R Z4030 u72 72)⟩,⟨⟨Z579,(R (R Z5763 u39 39) u103 103),Z579,Z579⟩,⟨(R u108 Z1846 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2999,Z4452⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6288,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u108 Z2176 108),Z3337,(R (R Z4813 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5147 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,Z6766,Z1407,Z1407⟩,(R (R Z2456 u44 44) u64 64),Z3767⟩,⟨⟨Z483,(R Z5576 u87 87),Z483,Z483⟩,⟨(R u93 Z1595 93),Z7266,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u56 Z2634 56),Z4103⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5846,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1936,(R Z7521 u64 64),Z1936,Z1936⟩,(R u124 Z3034 124),(R Z4536 u96 96)⟩,⟨⟨(R u29 Z1057 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2241,Z3451,(R (R Z4858 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4932,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,(R Z6448 u64 64),Z1254,Z1254⟩,(R u45 Z2302 45),Z3524⟩,⟨⟨Z247,Z5249,Z247,Z247⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6839,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u113 Z2510 113),Z3854⟩,⟨⟨Z525,(R (R Z5664 u39 39) u103 103),Z525,Z525⟩,⟨Z1737,(R (R Z7402 u16 16) u80 80),Z1737,Z1737⟩,(R (R Z2834 u103 103) u120 120),(R Z4210 u96 96)⟩,⟨⟨(R Z774 u80 80),Z6080,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2041,Z7770,Z2041,Z2041⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4647 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5007 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1327,Z6584,Z1327,Z1327⟩,(R u62 (R u45 Z2332 45) 62),Z3616⟩,⟨⟨Z314,(R (R Z5291 u39 39) u103 103),Z314,Z314⟩,⟨(R u93 Z1493 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2530 49),Z3923⟩,⟨⟨Z555,(R (R (R Z5725 u39 39) u96 96) u103 103),Z555,Z555⟩,⟨Z1818,(R (R Z7442 u16 16) u80 80),Z1818,Z1818⟩,Z2946,(R Z4420 u87 87)⟩,⟨⟨(R u86 (R u84 Z921 84) 86),Z6224,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,(R u45 Z2084 45),(R u124 Z3296 124),(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5103 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1369,Z6704,Z1369,Z1369⟩,(R u45 Z2385 45),Z3710⟩,⟨⟨(R u65 Z440 65),(R (R Z5537 u87 87) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1554 29),(R (R Z7189 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2589 49),Z4052⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5791 u39 39) u103 103),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1854,(R (R Z7466 u16 16) u80 80),Z1854,Z1854⟩,Z3019,Z4478⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z6300 u16 16) u80 80),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2189,Z3357,(R (R (R (R Z4818 u39 39) u72 72) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5165 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,Z6773,Z1411,Z1411⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3774⟩,⟨⟨Z497,(R Z5598 u96 96),Z497,Z497⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7296 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u124 (R u84 Z2674 84) 124),Z4138⟩,⟨⟨(R Z694 u16 16),(R (R Z5970 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1945,(R Z7587 u64 64),Z1945,Z1945⟩,(R u124 Z3079 124),Z4570⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),(R (R Z6342 u16 16) u80 80),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,(R u108 Z2272 108),Z3458,(R Z4869 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4971 u39 39) u87 87) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1278,Z6512,Z1278,Z1278⟩,(R u109 Z2314 109),Z3564⟩,⟨⟨(R Z270 u22 22),(R (R (R Z5260 u39 39) u96 96) u103 103),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u29 Z1475 29),Z6846,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2515 113),Z3861⟩,⟨⟨Z535,Z5675,Z535,Z535⟩,⟨Z1760,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1760,Z1760⟩,(R u56 Z2841 56),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6112 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u56 Z2046 56),(R Z7786 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4655⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5021 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R Z6600 u64 64),Z1341,Z1341⟩,(R u62 (R u45 Z2337 45) 62),Z3620⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R Z5512 u87 87),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1499 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2553 113),(R Z3998 u72 72)⟩,⟨⟨Z560,(R Z5733 u96 96),Z560,Z560⟩,⟨Z1824,(R (R Z7447 u16 16) u80 80),Z1824,Z1824⟩,(R u62 Z2964 62),(R (R Z4438 u39 39) u103 103)⟩,⟨⟨Z936,Z6244,Z936,Z936⟩,(R u109 Z2122 109),Z3321,(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5108 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1380,Z6750,Z1380,Z1380⟩,(R u45 Z2398 45),Z3756⟩,⟨⟨Z459,(R Z5554 u87 87),Z459,Z459⟩,⟨(R u29 Z1564 29),(R (R Z7194 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2612 113),Z4084⟩,⟨⟨(R u108 Z600 108),Z5802,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u108 Z1862 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z3023 u60 60),Z4494⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z6310 u16 16) u80 80),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R u108 Z2217 108),Z3395,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5173,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1416,(R (R Z6785 u16 16) u80 80),Z1416,Z1416⟩,Z2469,Z3799⟩,⟨⟨Z503,(R (R Z5609 u39 39) u103 103),Z503,Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7301 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2708 113),Z4152⟩,⟨⟨(R Z718 u80 80),Z5992,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1957,Z7691,Z1957,Z1957⟩,(R u124 (R u108 Z3086 108) 124),Z4594⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,(R u124 (R u108 Z2278 108) 124),Z3488,(R (R (R Z4877 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4911,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1161,Z6416,Z1161,Z1161⟩,(R u124 (R u108 Z2284 108) 124),Z3496⟩,⟨⟨(R Z189 u72 72),(R (R (R Z5227 u39 39) u87 87) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1441 84),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R Z2485 u80 80),Z3829⟩,⟨⟨Z509,(R (R Z5626 u39 39) u103 103),Z509,Z509⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7323,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u62 (R u56 Z2748 56) 62),Z4162⟩,⟨⟨Z724,Z6016,Z724,Z724⟩,⟨Z1971,Z7733,Z1971,Z1971⟩,(R u124 (R u108 Z3094 108) 124),(R (R Z4624 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4985,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1293 93),Z6536,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2322 109),Z3585⟩,⟨⟨(R u86 Z290 86),Z5272,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u93 Z1486 93),Z6857,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2522,Z3876⟩,⟨⟨Z543,Z5701,Z543,Z543⟩,⟨(R Z1788 u39 39),(R (R Z7421 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4234⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6176 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2067,(R Z7814 u64 64),Z2067,Z2067⟩,(R (R Z3235 u61 61) u64 64),(R Z4734 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5035 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z6660,Z1355,Z1355⟩,(R u109 Z2359 109),Z3641⟩,⟨⟨Z366,(R Z5523 u87 87),Z366,Z366⟩,⟨(R u29 Z1506 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2558 113),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨Z567,(R (R Z5753 u39 39) u103 103),Z567,Z567⟩,⟨Z1834,(R (R Z7455 u16 16) u80 80),Z1834,Z1834⟩,(R u124 Z2987 124),Z4449⟩,⟨⟨(R u84 Z970 84),Z6276,(R u84 Z970 84),(R u84 Z970 84)⟩,(R Z2158 u44 44),Z3328,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5138 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1402,Z6758,Z1402,Z1402⟩,(R u109 Z2421 109),Z3763⟩,⟨⟨Z475,(R (R (R Z5565 u39 39) u87 87) u103 103),Z475,Z475⟩,⟨(R u29 Z1569 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2617 113),Z4096⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5827 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 Z1906 109),(R (R Z7486 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z3030 124),(R Z4533 u96 96)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z6320 u16 16) u80 80),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u108 Z2225 108),Z3427,(R (R Z4850 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4924,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1171 u24 24),Z6436,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u124 (R u108 Z2288 108) 124),Z3505⟩,⟨⟨(R u65 Z232 65),Z5238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u124 Z1449 124),Z6831,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2507 113),Z3848⟩,⟨⟨Z518,Z5646,Z518,Z518⟩,⟨Z1723,Z7372,Z1723,Z1723⟩,Z2787,(R Z4198 u87 87)⟩,⟨⟨(R Z771 u80 80),Z6032,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1975,Z7743,Z1975,Z1975⟩,(R u124 (R u108 Z3098 108) 124),(R (R Z4631 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5002 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1321,Z6556,Z1321,Z1321⟩,Z2329,Z3613⟩,⟨⟨Z300,(R (R Z5285 u39 39) u103 103),Z300,Z300⟩,⟨(R u93 Z1490 93),Z6869,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2526 49),Z3881⟩,⟨⟨Z548,(R Z5718 u96 96),Z548,Z548⟩,⟨(R Z1814 u103 103),(R (R Z7436 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2933 113),(R (R (R Z4391 u39 39) u87 87) u103 103)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z6200,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3260,(R (R (R Z4743 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1359,Z6680,Z1359,Z1359⟩,(R Z2381 u126 126),Z3651⟩,⟨⟨Z406,(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),Z406,Z406⟩,⟨(R u93 Z1532 93),Z7158,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2579 49),(R Z4032 u72 72)⟩,⟨⟨(R Z586 u16 16),(R (R Z5767 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1848,(R (R Z7462 u16 16) u80 80),Z1848,Z1848⟩,Z3011,Z4466⟩,⟨⟨(R u84 Z1018 84),(R Z6292 u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u108 Z2177 108),Z3339,(R (R Z4814 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5149 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1408,Z6769,Z1408,Z1408⟩,(R (R Z2457 u16 16) u44 44),Z3769⟩,⟨⟨Z486,(R Z5580 u87 87),Z486,Z486⟩,⟨(R (R Z1627 u16 16) u24 24),Z7267,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R Z2652 u20 20) u60 60),Z4104⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5856,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1937,Z7552,Z1937,Z1937⟩,(R u124 Z3035 124),(R Z4552 u96 96)⟩,⟨⟨(R Z1065 u22 22),(R (R Z6330 u16 16) u80 80),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u108 Z2269 108),Z3452,(R (R (R Z4860 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4966 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1255 29),Z6496,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2305 45),Z3536⟩,⟨⟨Z249,(R (R Z5250 u39 39) u103 103),Z249,Z249⟩,⟨(R u29 Z1468 29),Z6840,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2511 113),Z3855⟩,⟨⟨Z530,Z5667,Z530,Z530⟩,⟨Z1749,(R (R Z7403 u16 16) u80 80),Z1749,Z1749⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z4212 u96 96)⟩,⟨⟨Z776,Z6084,Z776,Z776⟩,⟨(R u56 Z2042 56),Z7771,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4648 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5011 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1328,Z6588,Z1328,Z1328⟩,(R u45 Z2333 45),Z3617⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5293,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1494 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2531 49),Z3938⟩,⟨⟨Z556,(R (R (R Z5726 u39 39) u96 96) u103 103),Z556,Z556⟩,⟨Z1819,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1819,Z1819⟩,(R u62 Z2952 62),Z4422⟩,⟨⟨(R u86 (R u84 Z922 84) 86),Z6228,(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,(R u109 Z2115 109),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z4760 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5104 u87 87) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1370,(R (R Z6716 u16 16) u80 80),Z1370,Z1370⟩,(R u45 Z2386 45),Z3719⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5543 u39 39) u87 87) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1555 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2590 49),Z4055⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5795 u39 39) u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u108 Z1855 108),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z3020 u60 60),(R (R Z4483 u39 39) u103 103)⟩,⟨⟨(R u84 Z1023 84),(R (R Z6305 u16 16) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2205,Z3359,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5166 u39 39) u103 103),Z141,Z141⟩,⟨Z1412,(R (R Z6782 u16 16) u80 80),Z1412,Z1412⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3793⟩,⟨⟨Z498,(R Z5599 u96 96),Z498,Z498⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7297 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2682 49),Z4142⟩,⟨⟨(R Z695 u16 16),(R (R Z5972 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1951,Z7607,Z1951,Z1951⟩,(R u124 (R u108 Z3081 108) 124),Z4572⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),(R (R Z6344 u16 16) u80 80),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,(R u124 (R u108 Z2274 108) 124),Z3460,(R Z4871 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4974 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),Z6516,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2315 109),Z3566⟩,⟨⟨(R Z272 u22 22),(R Z5262 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u29 Z1477 29),Z6848,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2516 113),Z3866⟩,⟨⟨Z536,(R (R Z5681 u39 39) u103 103),Z536,Z536⟩,⟨Z1761,(R (R Z7413 u16 16) u80 80),Z1761,Z1761⟩,(R u56 Z2843 56),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6140,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u56 Z2047 56),Z7803,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5024,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1345,Z6612,Z1345,Z1345⟩,(R u45 Z2338 45),Z3632⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z5514 u87 87),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1500,(R (R Z6944 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2554 113),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z561,(R Z5737 u96 96),Z561,Z561⟩,⟨Z1825,(R (R Z7448 u16 16) u80 80),Z1825,Z1825⟩,(R u62 Z2965 62),(R (R Z4440 u39 39) u103 103)⟩,⟨⟨Z953,Z6252,Z953,Z953⟩,Z2133,Z3323,(R (R Z4773 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5110 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1381,Z6753,Z1381,Z1381⟩,(R u109 Z2409 109),Z3758⟩,⟨⟨Z465,(R Z5558 u87 87),Z465,Z465⟩,⟨(R u29 Z1565 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2613 113),Z4088⟩,⟨⟨(R u108 Z606 108),Z5806,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1867,(R (R Z7481 u16 16) u80 80),Z1867,Z1867⟩,(R Z3024 u60 60),(R (R (R Z4522 u39 39) u96 96) u103 103)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z6312 u16 16) u80 80),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,(R u108 Z2219 108),Z3397,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5178,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1419,(R (R Z6787 u16 16) u80 80),Z1419,Z1419⟩,(R u108 Z2472 108),Z3800⟩,⟨⟨Z504,Z5610,Z504,Z504⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7302 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113),Z4156⟩,⟨⟨(R Z719 u80 80),Z5996,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1961,(R Z7704 u64 64),Z1961,Z1961⟩,(R u124 (R u108 Z3088 108) 124),Z4596⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),Z6360,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,(R u108 Z2279 108),Z3489,(R (R (R Z4878 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4913 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,Z6420,Z1167,Z1167⟩,(R u124 (R u108 Z2285 108) 124),Z3498⟩,⟨⟨(R u1 Z195 1),(R Z5228 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u124 Z1443 124),Z6807,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2496 49),Z3830⟩,⟨⟨Z510,(R (R Z5627 u39 39) u103 103),Z510,Z510⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7354,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u86 Z2770 86),Z4164⟩,⟨⟨(R Z745 u16 16),Z6020,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1972,Z7735,Z1972,Z1972⟩,(R u124 (R u108 Z3095 108) 124),(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4986,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,Z6540,Z1304,Z1304⟩,(R u109 Z2323 109),Z3589⟩,⟨⟨(R u86 Z292 86),Z5278,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u93 Z1487 93),Z6858,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2523 49),Z3878⟩,⟨⟨Z544,(R (R (R Z5709 u39 39) u96 96) u103 103),Z544,Z544⟩,⟨Z1789,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1789,Z1789⟩,(R u49 Z2895 49),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6180,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7836 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3244,(R (R Z4737 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5037,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,Z6668,Z1356,Z1356⟩,(R u109 Z2360 109),Z3642⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5527 u87 87),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2575,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨Z568,Z5756,Z568,Z568⟩,⟨Z1837,(R (R Z7458 u16 16) u80 80),Z1837,Z1837⟩,(R u124 Z2988 124),Z4450⟩,⟨⟨(R u84 Z971 84),Z6280,(R u84 Z971 84),(R u84 Z971 84)⟩,(R Z2159 u44 44),Z3333,(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5140 u39 39) u96 96) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1403,Z6761,Z1403,Z1403⟩,(R u109 Z2424 109),Z3764⟩,⟨⟨Z476,(R Z5567 u87 87),Z476,Z476⟩,⟨(R u93 Z1591 93),Z7257,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2626,Z4098⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5831 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1920 u103 103),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z3031 124),(R Z4534 u96 96)⟩,⟨⟨(R u84 Z1039 84),(R (R Z6325 u16 16) u80 80),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2231,Z3433,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4928,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1172 u24 24),Z6440,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u108 Z2290 108),Z3506⟩,⟨⟨(R u65 Z233 65),Z5242,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6833,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u113 Z2508 113),Z3849⟩,⟨⟨Z519,(R Z5654 u96 96),Z519,Z519⟩,⟨Z1735,Z7383,Z1735,Z1735⟩,(R u56 Z2791 56),Z4202⟩,⟨⟨(R Z772 u80 80),Z6036,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1976,Z7746,Z1976,Z1976⟩,(R u124 Z3100 124),(R (R Z4632 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5003 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1322,Z6564,Z1322,Z1322⟩,(R u45 Z2330 45),Z3614⟩,⟨⟨Z306,(R (R Z5286 u39 39) u103 103),Z306,Z306⟩,⟨(R u93 Z1491 93),Z6872,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2528 49),Z3885⟩,⟨⟨Z550,(R Z5719 u96 96),Z550,Z550⟩,⟨Z1815,(R (R Z7438 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2934 113),(R Z4402 u87 87)⟩,⟨⟨(R Z907 u20 20),Z6216,(R Z907 u20 20),(R Z907 u20 20)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3261,(R Z4744 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5068,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1360,Z6692,Z1360,Z1360⟩,Z2382,Z3665⟩,⟨⟨(R u1 Z408 1),(R (R Z5535 u87 87) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u86 Z1534 86) 93),(R (R Z7173 u16 16) u80 80),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,(R u49 Z2586 49),(R Z4045 u72 72)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5769,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u108 Z1849 108),(R (R Z7463 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3012,(R Z4470 u96 96)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z6294 u16 16) u80 80),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2182,Z3351,(R (R (R Z4815 u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5150,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,Z6770,Z1409,Z1409⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3771⟩,⟨⟨Z492,Z5592,Z492,Z492⟩,⟨(R (R Z1628 u24 24) u64 64),Z7278,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u124 (R u84 Z2663 84) 124),Z4122⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5964,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1940,Z7578,Z1940,Z1940⟩,Z3044,(R (R Z4559 u39 39) u103 103)⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),(R (R Z6332 u16 16) u80 80),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,(R u108 Z2270 108),Z3454,(R Z4867 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4967 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1266 29),Z6500,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R (R u45 Z2312 45) u61 61),Z3538⟩,⟨⟨Z258,Z5253,Z258,Z258⟩,⟨(R u29 Z1470 29),Z6842,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2512 113),Z3856⟩,⟨⟨Z531,Z5671,Z531,Z531⟩,⟨Z1755,(R (R Z7407 u16 16) u80 80),Z1755,Z1755⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),Z4218⟩,⟨⟨Z830,Z6096,Z830,Z830⟩,⟨(R u56 Z2044 56),(R Z7775 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4650⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5013 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1329,Z6592,Z1329,Z1329⟩,(R u62 (R u45 Z2335 45) 62),Z3618⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z5297,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1495 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2532 49),(R Z3973 u72 72)⟩,⟨⟨Z557,(R (R (R Z5727 u39 39) u96 96) u103 103),Z557,Z557⟩,⟨Z1821,(R (R Z7444 u16 16) u80 80),Z1821,Z1821⟩,(R u62 Z2953 62),(R Z4426 u96 96)⟩,⟨⟨(R u84 Z924 84),(R (R Z6234 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u109 Z2116 109),Z3317,(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5106 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1374,(R (R Z6733 u16 16) u80 80),Z1374,Z1374⟩,(R u45 Z2394 45),Z3733⟩,⟨⟨(R u65 Z446 65),(R Z5546 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1556 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2591 49),Z4070⟩,⟨⟨Z593,Z5797,Z593,Z593⟩,⟨(R u108 Z1858 108),(R (R Z7474 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z3021 u60 60),(R (R Z4484 u39 39) u103 103)⟩,⟨⟨(R u84 Z1025 84),(R (R Z6306 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2209,Z3372,(R (R (R Z4830 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z148,(R (R Z5167 u39 39) u103 103),Z148,Z148⟩,⟨Z1413,(R (R Z6783 u16 16) u80 80),Z1413,Z1413⟩,(R u108 Z2466 108),Z3794⟩,⟨⟨Z501,(R (R (R Z5600 u39 39) u96 96) u103 103),Z501,Z501⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7298 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2687 49),Z4144⟩,⟨⟨Z696,Z5980,Z696,Z696⟩,⟨Z1953,Z7618,Z1953,Z1953⟩,(R u124 Z3083 124),(R (R Z4591 u39 39) u103 103)⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,(R u108 Z2275 108),Z3463,(R Z4875 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4978 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),Z6520,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2316 109),Z3572⟩,⟨⟨(R u86 Z281 86),(R Z5263 u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6850,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2517 113),Z3868⟩,⟨⟨Z537,(R (R Z5682 u39 39) u103 103),Z537,Z537⟩,⟨Z1762,(R (R Z7414 u16 16) u80 80),Z1762,Z1762⟩,(R u56 Z2846 56),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6148,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2048,Z7806,Z2048,Z2048⟩,Z3211,Z4670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5028,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1350,Z6616,Z1350,Z1350⟩,(R u62 (R u45 Z2339 45) 62),Z3633⟩,⟨⟨Z354,(R Z5516 u87 87),Z354,Z354⟩,⟨(R u29 Z1501 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2555 113),(R Z4014 u72 72)⟩,⟨⟨Z562,(R Z5738 u96 96),Z562,Z562⟩,⟨Z1828,(R (R Z7451 u16 16) u80 80),Z1828,Z1828⟩,(R Z2970 u60 60),Z4442⟩,⟨⟨Z954,Z6256,Z954,Z954⟩,Z2136,Z3325,(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5117,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,Z6754,Z1382,Z1382⟩,(R u109 Z2411 109),Z3759⟩,⟨⟨Z466,(R (R (R Z5559 u39 39) u87 87) u103 103),Z466,Z466⟩,⟨(R u29 Z1566 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2614 113),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨(R u108 Z607 108),(R (R Z5818 u39 39) u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1871,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1871,Z1871⟩,(R u124 Z3026 124),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨(R u84 Z1031 84),(R (R Z6314 u16 16) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u108 Z2220 108),Z3399,(R (R (R Z4841 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5186,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1425,(R (R Z6788 u16 16) u80 80),Z1425,Z1425⟩,(R u108 Z2473 108),Z3823⟩,⟨⟨Z506,Z5612,Z506,Z506⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7303 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2734,(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R Z720 u80 80),Z6000,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1962,Z7706,Z1962,Z1962⟩,(R u124 (R u108 Z3090 108) 124),Z4600⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),Z6392,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,(R u124 (R u108 Z2280 108) 124),Z3491,(R (R (R Z4882 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4916,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1169 u24 24),Z6428,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u108 Z2286 108),Z3500⟩,⟨⟨(R u1 Z207 1),(R Z5230 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1447 84),Z6809,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 Z2505 49),Z3843⟩,⟨⟨Z511,Z5633,Z511,Z511⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7356,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u86 Z2779 86),Z4169⟩,⟨⟨(R Z747 u16 16),Z6024,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1973,Z7736,Z1973,Z1973⟩,(R u124 Z3096 124),(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4994 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,Z6548,Z1307,Z1307⟩,(R u109 Z2325 109),Z3591⟩,⟨⟨(R u86 Z293 86),Z5279,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u93 Z1488 93),Z6861,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2524 49),Z3879⟩,⟨⟨Z545,(R Z5710 u96 96),Z545,Z545⟩,⟨(R Z1812 u103 103),(R (R Z7434 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2913 49),(R Z4386 u87 87)⟩,⟨⟨Z883,Z6184,Z883,Z883⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7839 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3258,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5042,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1357,(R Z6672 u64 64),Z1357,Z1357⟩,(R u109 Z2362 109),Z3644⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5531 u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2577 49),(R Z4022 u72 72)⟩,⟨⟨Z573,(R (R Z5761 u39 39) u103 103),Z573,Z573⟩,⟨Z1845,(R (R Z7459 u16 16) u80 80),Z1845,Z1845⟩,(R Z2997 u126 126),Z4451⟩,⟨⟨(R Z988 u87 87),Z6284,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u108 Z2164 108),Z3335,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5143 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1406,(R (R Z6764 u16 16) u80 80),Z1406,Z1406⟩,Z2435,Z3765⟩,⟨⟨Z478,(R Z5572 u87 87),Z478,Z478⟩,⟨(R u93 Z1592 93),Z7259,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2628,Z4101⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5838,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1924,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R u124 Z3032 124),(R Z4535 u96 96)⟩,⟨⟨Z1042,(R (R Z6326 u16 16) u80 80),Z1042,Z1042⟩,Z2235,Z3434,(R (R Z4852 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4929 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u24 24),Z6444,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u45 Z2297 45),Z3521⟩,⟨⟨Z244,Z5246,Z244,Z244⟩,⟨(R u124 Z1455 124),(R Z6838 u64 64),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2509 113),Z3852⟩,⟨⟨Z522,(R Z5658 u96 96),Z522,Z522⟩,⟨Z1736,(R (R Z7400 u16 16) u80 80),Z1736,Z1736⟩,(R u56 Z2796 56),Z4206⟩,⟨⟨(R Z773 u80 80),Z6052,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2030,Z7757,Z2030,Z2030⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4646 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1323,Z6580,Z1323,Z1323⟩,(R u45 Z2331 45),Z3615⟩,⟨⟨Z308,(R (R Z5287 u39 39) u103 103),Z308,Z308⟩,⟨(R u93 Z1492 93),(R Z6873 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2529 49),Z3902⟩,⟨⟨Z551,(R Z5720 u96 96),Z551,Z551⟩,⟨(R Z1817 u103 103),(R (R Z7440 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2942,(R Z4418 u87 87)⟩,⟨⟨(R u86 (R u84 Z920 84) 86),Z6220,(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,(R (R Z2082 u72 72) u120 120),Z3263,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5102 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1368,Z6696,Z1368,Z1368⟩,(R u45 Z2383 45),Z3677⟩,⟨⟨(R u65 Z434 65),(R (R Z5536 u87 87) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R (R Z7188 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2587 49),Z4050⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5790 u39 39) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u108 Z1853 108),(R (R Z7465 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3018,Z4476⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z6296 u16 16) u80 80),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z2187,Z3352,(R (R Z4817 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5160,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,Z6771,Z1410,Z1410⟩,(R (R Z2459 u16 16) u64 64),Z3773⟩,⟨⟨Z496,Z5593,Z496,Z496⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u124 (R u84 Z2669 84) 124),Z4124⟩,⟨⟨Z671,Z5968,Z671,Z671⟩,⟨Z1943,Z7582,Z1943,Z1943⟩,Z3051,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),(R (R Z6340 u16 16) u80 80),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,(R u124 (R u108 Z2271 108) 124),Z3456,(R (R (R Z4868 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4968 u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1267 29),Z6504,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2313 109),Z3559⟩,⟨⟨Z262,(R Z5259 u96 96),Z262,Z262⟩,⟨(R u29 Z1474 29),Z6843,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2514 113),Z3857⟩,⟨⟨Z532,Z5674,Z532,Z532⟩,⟨Z1759,(R (R Z7409 u16 16) u80 80),Z1759,Z1759⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),Z4220⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6104,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2045,Z7782,Z2045,Z2045⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5014,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1330,Z6596,Z1330,Z1330⟩,(R u45 Z2336 45),Z3619⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R Z5509 u87 87),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1498 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2551 113),(R Z3978 u72 72)⟩,⟨⟨Z559,(R (R (R Z5731 u39 39) u96 96) u103 103),Z559,Z559⟩,⟨Z1822,(R (R Z7445 u16 16) u80 80),Z1822,Z1822⟩,(R u62 Z2963 62),Z4430⟩,⟨⟨(R u86 Z927 86),(R (R Z6236 u16 16) u80 80),(R u86 Z927 86),(R u86 Z927 86)⟩,(R u109 Z2121 109),Z3318,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5107 u39 39) u87 87) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1375,(R (R Z6749 u16 16) u80 80),Z1375,Z1375⟩,(R u45 Z2395 45),Z3735⟩,⟨⟨(R u65 Z447 65),(R Z5553 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1557 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2604 113),Z4072⟩,⟨⟨(R u108 Z595 108),Z5801,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u108 Z1859 108),(R (R Z7477 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3022 u60 60),Z4486⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z6308 u16 16) u80 80),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,(R Z2211 u44 44),Z3375,(R Z4831 u72 72)⟩⟩,⟨⟨⟨Z159,(R (R Z5171 u39 39) u103 103),Z159,Z159⟩,⟨Z1414,(R (R Z6784 u16 16) u80 80),Z1414,Z1414⟩,(R u108 Z2467 108),Z3797⟩,⟨⟨Z502,(R Z5603 u96 96),Z502,Z502⟩,⟨Z1659,(R (R Z7299 u16 16) u80 80),Z1659,Z1659⟩,(R u49 Z2688 49),(R Z4148 u96 96)⟩,⟨⟨Z715,Z5988,Z715,Z715⟩,⟨Z1954,Z7689,Z1954,Z1954⟩,(R u124 (R u108 Z3084 108) 124),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,(R u124 (R u108 Z2276 108) 124),Z3465,(R (R (R Z4876 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4979,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),Z6524,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨Z282,Z5268,Z282,Z282⟩,⟨(R u93 Z1484 93),Z6851,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2519 113),Z3874⟩,⟨⟨Z539,Z5688,Z539,Z539⟩,⟨Z1763,(R (R Z7415 u16 16) u80 80),Z1763,Z1763⟩,(R u56 Z2852 56),Z4226⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6172,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 Z2049 56),(R Z7807 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R (R Z3233 u61 61) u64 64),Z4676⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5030 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1353,Z6620,Z1353,Z1353⟩,(R u109 Z2356 109),Z3637⟩,⟨⟨Z357,(R Z5520 u87 87),Z357,Z357⟩,⟨(R u29 Z1503 29),Z7022,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2556 113),(R Z4016 u72 72)⟩,⟨⟨Z563,(R Z5742 u96 96),Z563,Z563⟩,⟨Z1830,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1830,Z1830⟩,(R u124 Z2976 124),Z4444⟩,⟨⟨(R Z959 u20 20),Z6260,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2144,Z3326,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5122,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1383,Z6755,Z1383,Z1383⟩,(R u109 Z2412 109),Z3761⟩,⟨⟨Z471,(R (R (R Z5560 u39 39) u87 87) u103 103),Z471,Z471⟩,⟨(R u29 Z1567 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2615 113),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R u108 Z611 108),(R (R Z5822 u39 39) u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1894 u39 39),(R (R Z7484 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u124 Z3028 124),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z6316 u16 16) u80 80),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R u108 Z2223 108),Z3417,(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5224 u87 87) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6789 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,Z2475,Z3826⟩,⟨⟨Z507,Z5616,Z507,Z507⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7305 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u62 (R u56 Z2736 56) 62),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R Z721 u80 80),Z6008,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1963,(R Z7722 u64 64),Z1963,Z1963⟩,(R u124 Z3091 124),Z4604⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),Z6408,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,(R u108 Z2281 108),Z3493,(R Z4888 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17669 ok17669)
