import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s12844 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 4362575917) (lf 15906726061) (lf 85771570872336)) (node (lf 25840603766799) (lf 57729259970569) (lf 3522833) (lf 117658348077086)) (node (lf 48929945346069) (lf 9003002018649834406036) (lf 3211625) (lf 1130517865209397262)) (node (lf 1417261) (lf 1843423) (lf 774708756708950046) (lf 127552744914956))) (node (node (lf 4630683653) (lf 4228309023) (lf 7986896947) (lf 954848888546885656)) (node (lf 10671480967) (lf 15906414733) (lf 3162407) (lf 11677466670)) (node (lf 990878240020267148) (lf 1777753) (lf 3383707) (lf 16846225512)) (node (lf 8707709976289488437388) (lf 141302345474265) (lf 1008900885470511148) (lf 1153018271562596372))) (node (node (lf 4764917767) (lf 1728707) (lf 2007273) (lf 13422362648)) (node (lf 114908697043081) (lf 5436416017) (lf 3408193) (lf 15033172022)) (node (lf 1368227) (lf 15101272277) (lf 9664225296) (lf 1130534360165761072)) (node (lf 35737416622097) (lf 1925283) (lf 1335350) (lf 134152230699056))) (node (node (lf 9597722763) (lf 8486466154191170060422) (lf 3195139) (lf 109961632350236)) (node (lf 117108525670547) (lf 64327403610181) (lf 3539285) (lf 1130511267736879112)) (node (lf 1450151) (lf 794717) (lf 116561319460888) (lf 1130533263338471512)) (node (lf 11363716799950764785684) (lf 7047274535) (lf 14227767363) (lf 127557845188696)))) (node (node (node (lf 1335431) (lf 4094074909) (lf 16040943791) (lf 7379481334988652527632)) (node (lf 96216999387275) (lf 99135164195684672269221896) (lf 3391773) (lf 11543150636)) (node (lf 1261056275853262868) (lf 65426915254343) (lf 3482023) (lf 16845684774)) (node (lf 59926672416781) (lf 1826975) (lf 954849988058832926) (lf 107761669537806))) (node (node (lf 10000375941) (lf 1441187619047702576) (lf 7852433461) (lf 94562295316504)) (node (lf 1187857) (lf 129757137731724) (lf 3326247) (lf 123156980039726)) (node (lf 10551816850382935736334) (lf 53332287348761) (lf 878287698908119056) (lf 2097307)) (node (lf 61026049810471) (lf 1153045214564942040) (lf 95668450885678) (lf 107763145932836))) (node (node (lf 13355786375) (lf 14295834821) (lf 2105561) (lf 86871887822876)) (node (lf 1543675923) (lf 1712273) (lf 3522881) (lf 15033172032)) (node (lf 10773348923200854310916) (lf 761883) (lf 89620801110040) (lf 1130517868833275972)) (node (lf 4362477613) (lf 7047258181) (lf 1335360) (lf 114362363281476))) (node (node (lf 9887652990688889487364) (lf 57729259987013) (lf 3350935) (lf 123155772080156)) (node (lf 116558232961156) (lf 102762974726248130400632900) (lf 3490139) (lf 1130533257969762312)) (node (lf 1908901) (lf 761885) (lf 548888) (lf 81372987424776)) (node (lf 516157) (lf 7986798631) (lf 15033172003) (lf 17181802604)))) (node (node (node (lf 1597587) (lf 499741) (lf 7449976913) (lf 9664118800)) (node (lf 9731956871) (lf 8560262142083443769540) (lf 3359007) (lf 109962706092076)) (node (lf 1286299) (lf 135804250415315) (lf 3187075) (lf 13154607172)) (node (lf 97318390292621) (lf 1585320401457348696) (lf 10940039198) (lf 96766955749396))) (node (node (lf 13221798021) (lf 175926223011888) (lf 2023543) (lf 95661806960664)) (node (lf 26939175854089) (lf 16040730767) (lf 3391797) (lf 13422362676)) (node (lf 855771350710796430) (lf 53332287234073) (lf 89619861782544) (lf 1130537657895387172)) (node (lf 131404458762415) (lf 106994141370981130044981282) (lf 10939269172) (lf 96768163708966))) (node (node (lf 13355901063) (lf 12027664485213765386246) (lf 2056427) (lf 8264925057125391384604)) (node (lf 14161207443) (lf 15101206673) (lf 3293509) (lf 117661971955796)) (node (lf 56628540203047) (lf 1810643) (lf 10939170840) (lf 140754334285892)) (node (lf 97318524526737) (lf 7852564517) (lf 963880277192015939) (lf 17181474884))) (node (node (lf 95118293082253) (lf 57730333745223) (lf 3547567) (lf 8264925058224903012382)) (node (lf 47830836387863) (lf 134704470319301) (lf 3408225) (lf 1130494775330652172)) (node (lf 1908873) (lf 1810645) (lf 89620667088924) (lf 107761266884616)) (node (lf 1548459) (lf 16040911015) (lf 702640708586242064) (lf 1153018272636338212)))) (node (node (node (lf 4630585349) (lf 4362592311) (lf 7047094321) (lf 117657408552976)) (node (lf 96217938911371) (lf 14027366541) (lf 3195173) (lf 117659287601196)) (node (lf 1286173) (lf 119311441649815) (lf 3441021) (lf 13959913552)) (node (lf 6936768500368374268044) (lf 123710025179345) (lf 94568939257900) (lf 127553281785876))) (node (node (lf 1543626759) (lf 614467) (lf 2105591) (lf 442392)) (node (lf 10035389090457605734408) (lf 130856783577230) (lf 3391803) (lf 15033172020)) (node (lf 8191210140077751713934) (lf 14564384981) (lf 963859940119330832) (lf 1130511270421233712)) (node (lf 8781505959233624260750) (lf 1876131) (lf 123158389325876) (lf 107763951239216))) (node (node (lf 9731907717) (lf 14430052551) (lf 1711431637323710524) (lf 10469425180)) (node (lf 29139004497941) (lf 14295916691) (lf 3342663) (lf 1130485978969063432)) (node (lf 11745419399) (lf 2056415) (lf 10939269144) (lf 1130538759688732742)) (node (lf 3691421747) (lf 16443547813) (lf 963886881576763476) (lf 17181491270))) (node (node (lf 11610988677) (lf 57729796874309) (lf 3178765) (lf 10603642910)) (node (lf 118208171532423) (lf 121510330671253) (lf 3514795) (lf 140746883817484)) (node (lf 3154468875) (lf 6510338135) (lf 954852741669879836) (lf 81373255860236)) (node (lf 2056363) (lf 1908937) (lf 954842291477086224) (lf 1153056756349190192))))) (node (node (node (node (lf 1204357) (lf 4362575901) (lf 15906676909) (lf 86871082516496)) (node (lf 25840603750411) (lf 57730333810761) (lf 3408153) (lf 123155906297886)) (node (lf 48929945329673) (lf 9002984002601856041108) (lf 3309929) (lf 1130522263255973902)) (node (lf 59926403964965) (lf 15101321375) (lf 86865915314206) (lf 17181016076))) (node (node (lf 4630814725) (lf 4228243487) (lf 16443662547) (lf 963856087935844376)) (node (lf 11745222791) (lf 129757137731780) (lf 3211559) (lf 109962840309806)) (node (lf 990895282651873428) (lf 53332287348821) (lf 89619861536784) (lf 16846274670)) (node (lf 1433647) (lf 141302345474257) (lf 13087637548) (lf 96767089967126))) (node (node (lf 4765048839) (lf 11953940559313576148996) (lf 2007257) (lf 14227767320)) (node (lf 114910844559497) (lf 6510223377) (lf 3440961) (lf 13422362688)) (node (lf 1400995) (lf 14564368585) (lf 13087408144) (lf 1130537658700693552)) (node (lf 4362477615) (lf 1990819) (lf 548918) (lf 135251742343216))) (node (node (lf 765696608578928779) (lf 1646665) (lf 3219847) (lf 7896161312436369653788)) (node (lf 117108525670533) (lf 48933972254741) (lf 3424599) (lf 1130512367248523272)) (node (lf 1368201) (lf 6510321693) (lf 117660831105048) (lf 1130534362850115672)) (node (lf 30239992635415) (lf 7449927751) (lf 14228676692) (lf 17181638744)))) (node (node (node (lf 1597575) (lf 499765) (lf 16040911023) (lf 95667175669776)) (node (lf 9731956875) (lf 128106595147973) (lf 3440925) (lf 11543167020)) (node (lf 237595) (lf 65426780905495) (lf 3277173) (lf 11811553307)) (node (lf 59926403915789) (lf 1843297) (lf 954870333990141982) (lf 127552879132686))) (node (node (lf 11074117765) (lf 175926223028284) (lf 13724904574675183108148) (lf 954857684640038936)) (node (lf 9346855575561) (lf 129757137633420) (lf 3391789) (lf 442420)) (node (lf 10551960982613777399830) (lf 48934106505241) (lf 774708755769425936) (lf 2097403)) (node (lf 61026049777679) (lf 1153045214564942032) (lf 954858789453594670) (lf 127554355527716))) (node (node (lf 10134610055) (lf 14295801989) (lf 1908953) (lf 8264916049926136627228)) (node (lf 3422724115) (lf 15101206673) (lf 3547567) (lf 116561655005256)) (node (lf 10773348927598900822020) (lf 778323) (lf 94568939094040) (lf 1130522266879852612)) (node (lf 3288702993) (lf 7047258149) (lf 548928) (lf 118760409858116))) (node (node (lf 9887652997285959254020) (lf 40136939708425) (lf 3449251) (lf 8264916051025648255006)) (node (lf 116558702747780) (lf 102762089264516544363790356) (lf 3539291) (lf 1130534357481406472)) (node (lf 1450121) (lf 15101305045) (lf 1597464) (lf 7231790284410349322248)) (node (lf 516147) (lf 6912794663) (lf 15033720928) (lf 17181818990)))) (node (node (node (lf 7158066364012550996100) (lf 12684992669) (lf 7449944145) (lf 9664200720)) (node (lf 96217938927759) (lf 8560262142083443753096) (lf 3408159) (lf 8265096202707324796972)) (node (lf 1302683) (lf 119311441748119) (lf 3219847) (lf 16845930564)) (node (lf 103915728511117) (lf 1585320401457348688) (lf 10603749406) (lf 107762072190996))) (node (node (lf 1105927) (lf 1597507) (lf 1684411689229664310) (lf 11677319192)) (node (lf 44533509398543) (lf 16040648847) (lf 3424565) (lf 963886874261880884)) (node (lf 999886538786652302) (lf 12691760790363645214744) (lf 89619861864464) (lf 1130512369261789222)) (node (lf 131403384938639) (lf 1892581) (lf 109962102112308) (lf 107763280150566))) (node (node (lf 13356032135) (lf 12027736542807803314182) (lf 208914994790460) (lf 95667980976156)) (node (lf 1220629) (lf 5839167571) (lf 3162439) (lf 123159530176596)) (node (lf 10847144912193109418018) (lf 2056413) (lf 4496719896) (lf 1130517868967493702)) (node (lf 11879702673) (lf 6778560549) (lf 13422362691) (lf 114362497499206))) (node (node (lf 10537279629) (lf 48933166964745) (lf 3178761) (lf 95668115193886)) (node (lf 47832447000599) (lf 117112149942421) (lf 3440993) (lf 1130512367516958732)) (node (lf 1044931881714614408) (lf 14832803997) (lf 89620667170844) (lf 114358336749576)) (node (lf 2056381) (lf 15503777959) (lf 783705503086870544) (lf 1153029268558086192)))) (node (node (node (lf 1409392645) (lf 4362592303) (lf 1657385143260282928) (lf 123154966773776)) (node (lf 10671480971) (lf 15906611409) (lf 3260709) (lf 123156845821996)) (node (lf 10478164998020038606868) (lf 118211661586583) (lf 3473789) (lf 16846028880)) (node (lf 8707709976289488486564) (lf 141302345490649) (lf 900814494413422636) (lf 134150351650836))) (node (node (lf 2617368583) (lf 680003) (lf 16577798361) (lf 116553870213144)) (node (lf 79724190736521) (lf 1712209) (lf 3506491) (lf 524342)) (node (lf 303139) (lf 15101272279) (lf 963877532305375248) (lf 1130512369932877872)) (node (lf 1450033) (lf 1892547) (lf 426019) (lf 108863462883376))) (node (node (lf 13490069641) (lf 118210990497927) (lf 2105568) (lf 10469507100)) (node (lf 46731190542357) (lf 16309215443) (lf 3424585) (lf 16845438984)) (node (lf 1035923583015338118) (lf 1826971) (lf 109955995164696) (lf 1130522267685158992)) (node (lf 64324987412517) (lf 15369543845) (lf 1008922877850550356) (lf 118761215164496))) (node (node (lf 11611119757) (lf 44535120437257) (lf 3293453) (lf 10603724830)) (node (lf 86871553228934) (lf 134704470204565) (lf 3539297) (lf 1130484879860072462)) (node (lf 7181033515) (lf 6510338079) (lf 10940022812) (lf 90169349013516)) (node (lf 2056347) (lf 16040960235) (lf 9663873040) (lf 2056347))))) (node (node (node (node (lf 1335429) (lf 532541) (lf 130307833233580) (lf 94567664025616)) (node (lf 9961376916589078724614) (lf 57729796874249) (lf 3424537) (lf 7895990184446622285868)) (node (lf 1261021641035644936) (lf 9003002018649834291348) (lf 3285391) (lf 1130537656418992142)) (node (lf 26941055082509) (lf 1827031) (lf 89620801306654) (lf 1153012773467504652))) (node (node (lf 9463472261) (lf 12819226783) (lf 2007157) (lf 10469212184)) (node (lf 11745353871) (lf 120960239304844) (lf 3260711) (lf 116559910174766)) (node (lf 990895282651873420) (lf 48934106603545) (lf 79169333690384) (lf 16846340214)) (node (lf 26941189316623) (lf 141302345441489) (lf 95668450787374) (lf 17181098006))) (node (node (lf 9597689991) (lf 97926681115941660810297348) (lf 17248887001) (lf 14362001432)) (node (lf 7674638247921714299016) (lf 1712329) (lf 3473729) (lf 14227767360)) (node (lf 1466531) (lf 15101272265) (lf 89620666875928) (lf 140754334122032)) (node (lf 3288719377) (lf 8929278100447367282850) (lf 1597494) (lf 17181311024))) (node (node (lf 1155085) (lf 44535120453701) (lf 3285391) (lf 116558702215196)) (node (lf 85771907383428) (lf 64327403610133) (lf 3277145) (lf 1130517864806744072)) (node (lf 1450149) (lf 761941) (lf 123158389325848) (lf 1130534364192292972)) (node (lf 65424633159703) (lf 7449927719) (lf 1008923977362178134) (lf 17181769832)))) (node (node (node (lf 1335435) (lf 4094009373) (lf 131407344877742) (lf 954842291477315600)) (node (lf 87420906365063) (lf 110514274869385) (lf 3490077) (lf 963864884029161516)) (node (lf 253979) (lf 103366625961301253300994070) (lf 3277175) (lf 11812429872)) (node (lf 90673421238059478307651620) (lf 12986944728738600517712) (lf 963857187447791646) (lf 17181032462))) (node (node (lf 13221601413) (lf 1441187619047702576) (lf 16443547861) (lf 1008900880973791256)) (node (lf 26939175854093) (lf 16040730823) (lf 3457325) (lf 524340)) (node (lf 10551960982613777399822) (lf 53332287332425) (lf 783715955024183312) (lf 1130494776941264932)) (node (lf 91277957943850287122169894) (lf 1153045214564909264) (lf 11678277678) (lf 129753378816036))) (node (node (lf 11208351879) (lf 8412670170696942895236) (lf 1153056760913527000) (lf 94568469331996)) (node (lf 10134659219) (lf 15101206729) (lf 3178821) (lf 117661166649416)) (node (lf 11611185285) (lf 12765570287955020955674) (lf 95668450738200) (lf 1130534361507938372)) (node (lf 4362477585) (lf 7315693605) (lf 1597504) (lf 127556503011396))) (node (node (lf 9731940491) (lf 48933703852103) (lf 3482023) (lf 94568603549726)) (node (lf 1237015) (lf 102762974726248130400632852) (lf 3318163) (lf 1130537656016338952)) (node (lf 1908913) (lf 1843421) (lf 774708756574732316) (lf 7305577260705321746440)) (node (lf 11584834534455200006170) (lf 16577847527) (lf 15033172035) (lf 17181868148)))) (node (node (node (lf 872488965) (lf 12684984476) (lf 7449944113) (lf 109960827043856)) (node (lf 10671497359) (lf 14832771269) (lf 3440927) (lf 116559775957036)) (node (lf 1269907) (lf 122610110881991) (lf 3391869) (lf 13288824902)) (node (lf 130304812916909) (lf 1585320401457315920) (lf 94568939159596) (lf 108861583835156))) (node (node (lf 2617319431) (lf 565315) (lf 135805928259798) (lf 109955995041816)) (node (lf 26939175837705) (lf 130856783577286) (lf 3424567) (lf 14227767348)) (node (lf 999903581552459926) (lf 123709622509781) (lf 954852740864573456) (lf 1130522264866586662)) (node (lf 7010555477762724118670) (lf 1925349) (lf 116559171977268) (lf 127554489745446))) (node (node (lf 40133852274697) (lf 98531217821732469624815622) (lf 208914994659388) (lf 900805692213329948)) (node (lf 15944596496403) (lf 14430150867) (lf 3260743) (lf 1130481580922486792)) (node (lf 10847144907794593103878) (lf 1810587) (lf 13086654488) (lf 1130522267014070342)) (node (lf 11879686289) (lf 15906676933) (lf 13423370312) (lf 118760544075846))) (node (node (lf 11611021453) (lf 57729259986953) (lf 3211529) (lf 963857187447668766)) (node (lf 47832447049751) (lf 134704738771141) (lf 3473761) (lf 1130517865075179532)) (node (lf 1400875) (lf 1810589) (lf 900805692213452828) (lf 127552476479496)) (node (lf 1564827) (lf 9076870068535266164902) (lf 79168327057424) (lf 1153040263674527792)))) (node (node (node (lf 2483134469) (lf 4362592287) (lf 1657385142991847472) (lf 85766202163224)) (node (lf 11745222795) (lf 14832771213) (lf 3309861) (lf 11677368366)) (node (lf 10478164998020038606860) (lf 9076798002144061571270) (lf 3506557) (lf 14496784472)) (node (lf 8707655931444491223180) (lf 141302345490641) (lf 954857689941966892) (lf 135249863294996))) (node (node (lf 4764852231) (lf 1614019) (lf 2023657) (lf 524312)) (node (lf 114908697059465) (lf 6510223433) (lf 3350935) (lf 13422362678)) (node (lf 319523) (lf 14564384969) (lf 1008895936393117712) (lf 1130517867491098672)) (node (lf 35737416622125) (lf 1892515) (lf 1335348) (lf 127555160834096))) (node (node (lf 900799099506311300) (lf 15503909063) (lf 3162371) (lf 7822320292945868685340)) (node (lf 46732801155093) (lf 8929188018558074372242) (lf 3539273) (lf 1130493675550572552)) (node (lf 1368229) (lf 1126021967398977690) (lf 116559171977240) (lf 1130533262801600592)) (node (lf 64324987297813) (lf 7986815079) (lf 14227767331) (lf 127557308317776))) (node (node (lf 6346382602072256233604) (lf 57730333745221) (lf 3211535) (lf 109961766567966)) (node (lf 117657878806662) (lf 9003002018649834406084) (lf 3342691) (lf 1130511268139532302)) (node (lf 11745468587) (lf 6376054815) (lf 10469531676) (lf 96766418878476)) (node (lf 9224227824150015983770) (lf 1941613) (lf 702640710196887568) (lf 9224227824150015983770))))) (node (node (node (node (lf 1597573) (lf 4094074925) (lf 1957999) (lf 783705503489703952)) (node (lf 87420906365067) (lf 57730333745161) (lf 3375389) (lf 95669054717996)) (node (lf 10330573011789929414664) (lf 1761367) (lf 3457393) (lf 16845668388)) (node (lf 59926672416805) (lf 14967038111) (lf 900806791725080606) (lf 1153049057351761932))) (node (node (lf 13221568645) (lf 1441187619047702576) (lf 7852679221) (lf 10603446296)) (node (lf 6420178585566483398790) (lf 129756332327052) (lf 3309863) (lf 117659421818926)) (node (lf 1302559) (lf 53332287348809) (lf 734172510832263184) (lf 2097179)) (node (lf 61026184060967) (lf 1013431976714764496) (lf 95668450803758) (lf 96768029491236))) (node (node (lf 10134560903) (lf 11953940565910645915652) (lf 2105577) (lf 15033171992)) (node (lf 936845489248239752) (lf 1843409) (lf 3506497) (lf 14362001472)) (node (lf 1351717) (lf 778333) (lf 85766403489816) (lf 1130512371275055172)) (node (lf 35737416605713) (lf 7852597349) (lf 116553870237760) (lf 108864805060676))) (node (node (lf 24740957921293) (lf 48933166964805) (lf 3293443) (lf 117658213859356)) (node (lf 116558702747794) (lf 64327135043605) (lf 3391835) (lf 1130522262853320712)) (node (lf 1351817) (lf 6241820701) (lf 286744) (lf 1152998479547695112)) (node (lf 11437512784544503578646) (lf 7986798663) (lf 14362001475) (lf 135255768875116)))) (node (node (node (lf 1335443) (lf 499757) (lf 7449976937) (lf 9664102416)) (node (lf 96216999387271) (lf 119310502109321) (lf 3522845) (lf 11543248940)) (node (lf 221195) (lf 119311441748167) (lf 3449251) (lf 16845766704)) (node (lf 90673421238059478307651596) (lf 12986944728738600517712) (lf 963877533244899358) (lf 90169885884436))) (node (node (lf 13221666949) (lf 175926223028272) (lf 134706416615636) (lf 11543085080)) (node (lf 44531361898509) (lf 14027382927) (lf 3359023) (lf 954873077803057204)) (node (lf 105014031999119) (lf 53332287332377) (lf 89619861766160) (lf 1130512369127571492)) (node (lf 91277957943850287122169870) (lf 1153045214430691536) (lf 11677491246) (lf 17181212708))) (node (node (lf 13355835527) (lf 12027736550504451858498) (lf 2056435) (lf 7895990175650529263644)) (node (lf 14161191059) (lf 14027399313) (lf 3195205) (lf 123158724870216)) (node (lf 1026915284114751620) (lf 1827037) (lf 95662008287256) (lf 1130537660042870852)) (node (lf 11879702701) (lf 7852564549) (lf 954873077803057219) (lf 134153572876356))) (node (node (lf 9731940485) (lf 57729796874311) (lf 3514795) (lf 7895990176750040891422)) (node (lf 30238650343447) (lf 119311307530437) (lf 3375457) (lf 1130538755527983112)) (node (lf 15637815433) (lf 15101304989) (lf 89620667072540) (lf 8559955857719852957704)) (node (lf 1564861) (lf 16040911047) (lf 15033983072) (lf 17181884534)))) (node (node (node (lf 2483101701) (lf 1564735) (lf 7315726385) (lf 116557896908816)) (node (lf 11745239183) (lf 15906513093) (lf 3178789) (lf 8265105209906579554348)) (node (lf 1269899) (lf 122610110881943) (lf 3416479) (lf 16845946950)) (node (lf 130303739076749) (lf 1585320401323098192) (lf 94568939175980) (lf 118757188632596))) (node (node (lf 4764803079) (lf 581699) (lf 2023669) (lf 426008)) (node (lf 10035389090457605750792) (lf 122059750949006) (lf 3359035) (lf 14362001460)) (node (lf 999903581552459918) (lf 119311441764553) (lf 954870333050617872) (lf 1130538757541249062)) (node (lf 8781505959783715651726) (lf 1876163) (lf 117653516083252) (lf 17181229094))) (node (node (lf 9740205138888510980100) (lf 12027736550504384708614) (lf 208914457788476) (lf 10469408796)) (node (lf 29139004465171) (lf 16309199059) (lf 3293511) (lf 1130484879457419272)) (node (lf 10847144912192639614982) (lf 1827027) (lf 10939187224) (lf 1130533262130511942)) (node (lf 97318457409680) (lf 15906676901) (lf 963886874261880899) (lf 127556637229126))) (node (node (lf 10537246853) (lf 48933703852101) (lf 3293449) (lf 10603626526)) (node (lf 118208171532435) (lf 134705007206597) (lf 3490145) (lf 1130534357749841932)) (node (lf 3154485291) (lf 1826911) (lf 900827138327379996) (lf 17180983304)) (node (lf 2056383) (lf 1621353597059760200) (lf 79169132363792) (lf 1153049059767681072)))) (node (node (node (lf 2483200005) (lf 4228309039) (lf 7852679219) (lf 900805692213133336)) (node (lf 96217938911367) (lf 15906513037) (lf 3326245) (lf 11677384750)) (node (lf 846763051944411276) (lf 8191327264458147414166) (lf 3539325) (lf 16846094424)) (node (lf 8707709976289488486540) (lf 123709890961617) (lf 963864889196724268) (lf 17181081620))) (node (node (lf 2617434119) (lf 1630403) (lf 2105589) (lf 954873077803057176)) (node (lf 114910844559503) (lf 53331750363153) (lf 3375425) (lf 14362001462)) (node (lf 1351843) (lf 123709622493385) (lf 10939924496) (lf 1130522265537675312)) (node (lf 3288719405) (lf 1925315) (lf 117658683621430) (lf 129754184122416))) (node (node (lf 1006739467) (lf 14430036103) (lf 3187075) (lf 7896107269240841109532)) (node (lf 46732801187861) (lf 1744981) (lf 3424597) (lf 1130500272620437512)) (node (lf 11208532105) (lf 6510321749) (lf 116553870237720) (lf 1130534362313244752)) (node (lf 11363464594523139899412) (lf 7047274567) (lf 14228414548) (lf 17181573200))) (node (node (lf 1171471) (lf 48933166948361) (lf 3440913) (lf 116558836432926)) (node (lf 963857191810515078) (lf 8117540287063797563540) (lf 3178857) (lf 1130512367651176462)) (node (lf 11745452171) (lf 15101321431) (lf 13087506460) (lf 107761535320076)) (node (lf 4362575925) (lf 892973) (lf 7822122127965194256400) (lf 4362575925))))))
set_option maxRecDepth 524288 in
private def p12844 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe42427c363041a20941c94459825a0c962488390841b0834033811c83e30dec33d415986ca10a422c884f02b106e61bf833b074d0566169832505d9023e0f881ef02b2023a090c073024106de0db81610371146628c84df05d9219e1b588658682146a42cc20b085211521eac3d50499207e4048456902f0dac28d44b3841612cc22a45178426145a047c08f0369138624784e08a2f0dbc28b481584220da41fe8456883b11b420e480785aa0c7a402c3210a350e3628e84d30719148606c811a896712cc0f043a986fe0cec1d4448386820dac1d441058906041228bc0710249120e244848282b7012c402404d809a056a1e7c2e7079d14461f083f687e30f4c1f8431587961442187c315061e0d72289c3d10a2111e61f2886680d3147c22c4001800211e40344511803a0614422450f85aa205226ac27d07a62114268824486670ccc26a450d870a0ae21f8c023048a0b7c074415b83660fc40ad450587221174278435786ae0ae227ec35b056d13e61c5845a89ef21241ef43cf879e0912276c3d5055104ce1c4813289d700ec290415587c2055226dc4db07bd13a61c1880289cf0dbc09044db89b212a40aa40e786c6039a0c7c20f031d12de13884b685ef04ec17b411b8216046a094c10d025104b6086812c89af0dd440f414b8276052a08ec10b0239091e11a8246825704340954155827a05520a9c13d02a5132e112881684af08dc12b448f8996123a240c4cb0901119e27c846689a713e427b446589da119225ec4ed09ad11ee276847a8977143c26d445d8a2e11720f6c51703d912e6282850c8003144400043b189fa0ec21a6c4eb0699119e274834c88bb139c1a641ed897207b2000c45d00011196233800087e70444432427386de214a01bc273006d0f3609f885882930f340a443df8086144a08fc111023d04860888120829f04fc0a74261847e098216ec24105b904ce08981328273044c09c4131822604c217cc211100d014e02983f2834309f417c419d833a07c40d0434f869e0ada12ac3df04aa119442e448d891a07b427c84ba895312f42544255846e134c12a830701f92186039883f86ea0aa218bc3df062d117e1ef845e85f3008441f882305f121561e483df10a90be611a83c910c10bce17c82f2848b08d41224157827a055a239c3df08e5094e1ef825290d702740094867827a219a290c3e1034902d605a8056896f0f1c42e430186e20c02182c521096e07b20d2c13d0349094611b825086070c0c1a88304849b08f4126486586e6048201bc0370325133e11a8019048911d623a84ce90c7006443243e9827a0fa40f28156834b06940aa4193846e0f9c18482548323064c0c881fc862f218c2544313862e0c4c1ae4869909213fa433c1a702a9219611a83cf05c20912431c4bd09b2094a426c23f051a2132430c2e30489217e0f2885e88ef13b423b485f827a0f8401f81568a370b2c420431d870a096418e433f859a0cfa284c7ed0f5e07743cf446b843a0dec235433f86d60cfc1d344ad8a361424256485d87be0fda42dc177035d21661ed814e85e70bcc1ae48578136004a1dac3b3076a1032410c3d5104121561fb845f88be13fa0a4c13b003a062c0a44815870a0d721d7c113102a0d721d6c3af069e0eb225ac50f096904de1128136824b0444092485387060e9a239c47308bf117c26982528a270fac129c23704a506c60d8840c8a1708dc021825485df1414285428f85de0a3a23ac51308e92146142826f0dc50ba6174884f8a32137e28784de851f08f4147884d804e0932425c20508a5090e11a8242849f08dc12748498a22134a423c3550549211609d8148808f011c02e48438416114a211c44f084521061c083a68847108c1ae483f879209f41fb446b88d60e4241ec37104920a9241dc10d044203bc09544e58436139241cc20506c20de424ac39308d708b4231c4f709f2131a09ac113026903ae235849481cf042c1c882e50235000e073800301d51186000846308c11216287848485ef0f2c0a442f185e20bdc1ae483786e20aa2272c2050459119628884fe866711942728332906b06040eb483385aa0d72418c3bb07660b14126482f86e20d7224fc5010933144c24c446988d2127a031c11700c520b61b682c7054913be15782ad036d1246277849082b705040ad44ef8a4213ba415c0e301c2004a414c37105fd138e2718392826f0e2408980a5026d0fce0a083f302b5209e28984ce904b122427844ab8a2e12aa271c51509e111ae23584e289a31344276849c84630dd41184823899e144c2804609839a070c304482187f61012259c4b30a1e1462283c22f0a3911b62368506901b0834406481f80ee049240ec143028a07f20f3c21903cd206e404822a90331304244c517091108a64048228902f027c09b481581a204d2258c5170961204e120835c90230734116480f81a61094180418f87fe063a406c36907fe115a405c10b06d2046a084c0d30211202628a84c083cf07640f3480786d21152264c49709431444250447188e21322257c521095d201606680129007044c09b480185aa0c0228ac5170a291ffe08681cd043a08b409687fd897e11be29084908463044403d8213024908be237848c8247044409141e9846207a411747fb82160d8c101811a872f04341bd821d02550e561cb83470729) (ReplayFast.packedGroup 6 0xf6c018850308ee005408183ef02d20ac437f416989b600d422f803082070a6437b4031806a11e41ed84db02d2059420b803107da040a018c417006a11e427583db02060fbc01882970fcd040e14b87648063218c1ed8031006a0fd441882b105be1c1417d82f50df60fac37f81030665136e0b4872088a3114420681a309b51e1e3aa874b0ec60fbc1ed4785855a1baa129c84904a51d9e20a875e8eb710643a947598eb209a4138874a8eb31d5413e87468e9f0a5c14c819e8e830f7c3ac45f7838a17da39dc4130e760fbc3a043db88a2113c09f823d07b60f12381c4150e99134620c875e89931d8414b875a87d71cd439f84eb0e050c2e1e483c70e9d06961f581a50992134212bc3c904d22172020c0410616095a087c2c30102043a37cc21d06f61252369c20f07fe1132087c37b06c2043a341c37b089902d606d88bf104a1a0a00ac0150169015e00b80568a170fac28546c1915e1fea341c3231115191e0ff81c907fe210a2fec0ef044205b22f4c4f1096b122428a83d510fa019425a451983922322287c20503920ffc40f88c889eb106c23684f489c7118c1ca44ab879e10a428c44918412046a23dc01f0bf9114e104887484ab010c12a444d86c2138a218c31900a1109e32083270c890ece1bd83790d010ec61b08390868f0874444431f870a0c7a028c05104c105d60ba839281670dec243848908de13c409680b307250c9631783310d2108a61d9826083db0e540f3c46303d1066e09f819a83c30d6415a41cf840604720cdc143033506de332832f0c4905ee1ba82a282f301bc0094175892204aa0b6c37b064a04aa0a8c80903d1053e10282291169047e039814e821f0e4c248812c820b01d4164883681db0844244851507aa22c403281048163084c08f401d8d9207343e286b90d82076436488dd039a07a42608515079e1b4c0ff84b1097e11bc05880a9003a073c34d83ff08ae114c1a38349084a0c140ba80ed0d0620ec32340ed8d9207340f484c508da05b411281cd0d7207fc44680a501da06dc0f384070862106c22682c106861b3a00ec1d90bda17a435481d70302084c03d811f01a6077c0f083d1084e043c182817902f600740b5816102da1d9c3c28787002e05441d882f6821f084c08f80d303be01ec087801d0df101ae1028456803b007410981810232047c03580d308f6078424e83d11089076e1b9850e831b12ac0f681db0319206645285208cd3058c3bb421f81b203943c8410587fa0672058c21f0cd204dc34186c90d721b04323821d06d2082406c80ef0a420414243848908de130409480b1044d12ce214836501ba12ca149c3f906860a4a10fc21f0d51202e40582f901a6236a10fc21f0cd21ae436482030382089c260848906d21484323450791b2141c1e7414d9032148203cc14d00f2067246ec2190d8121ae14083f6843f087c35447ff913e1ffc260834710d5236e2128800820f015408344b587fa0a9a0f3c1e7096a089a46cc20906ce037c08d48d7898222da46ac489023501a61b4821100d20f52469c241047a0bf23b4c0db0ed12346162838704b2029415b48cf849220a2466c17f00c51026204840b0789232e244820c9193080411640fd80a203f2400c3391001231e1c38138918b0dc4151421f843e1b02034c48f00d1206640c822a91830d9c46048c386ce080c460c0db023522fe108880a917b009402e41058422041440548bb881a1faa45cc07b033120fe03d883e916f086411548b5840a1152033c0670ef900b601682fe86a30d4415548b3898208b242bc50707a9047e03d811e8143028442b48b186d2115a435c51508ad028e051886a914f0da410888b10235027e04f88a69163141c17c48af903208b2456c7fd025919c610d821d0ce122ae03283d491531fac3f2840f0fd1229e04c801291430dc445048a5903207a2451c3750fbe0a7c09248a184920a8a44fc1c109c9227616282a69137019444cc2c51079225e1b4820c912b20341b48507041922461ff87e890ef044443b44d58046135242ac26910a9218e1e384688bfb0f442fe415984160562290c2090a41069601d81a490b30e0444843d584220f520cbc36d032d023e0e9808e879f0d9442c427f84fe218a010c021079d210e114884289af044426b44cb8226132a446c389111900ae1eb802a879b00c41e6489386ca036c108811a91230b1c15c488f8a0211a2446c225014a04e2276c4ed0549222e1bc8363072122261be80f10255221e03f812c910b0e2404a880287ab0da408e4197858e0aa2017c02f05e60f520a7c375024900ae0158197029d055601a815487e3209c1f8483386e220ca38ec3710a1d17f60ee814a8527092414945f58e221c74133871484870f4c12144db8086136a121c023048517c615e871889a3008c1e988448487090c268884489b70fac26d44ef89de17d406d85fc89df037c06e85f080a713bc02948838792090a1fdc3fb07de1032271c4e308ad220616282b690ff0d141d3487d86d2084422b487b8ffa08aa0acc0dd02b121e61dc83c10809127e24f846987ba0fda1d8c469076111d6121847500ad11661bd845889870874115428b851a0a2c0b9433386120ccc0c944b5896a130a43bc37300c20d740f9812490eb0d8c290487381ee03e40094871847a0a8a437c3790d8d21b61b1820d104a)) (q (ReplayFast.packedGroup 6 0x904162827f012e22041c28011105208f411f8291001617bc22382b30fc509fe2f7845b0fbe001c161852883670dd40d9427786e6234a136c21d0406204205bc1cd016d099e1a387fd098509961b085fc84670d8c10186f882eb08f40ba87d08443118c11541e191b2138417641b380e60a92066c0cd0f2d04861ba8120834b081445b4175847e1f6414c82690fc9059e06185d482bf0b140af817a82cb13c428a83ce81ab0db406a415f8462101209dc0070aed030e061815f04e204ec11e82990f99057e11e813b047e1f1a09dc0c304ce09f411f82990fad030e06182990fc1030e061823d04d21f2a061c23f0fa901061f3804080d30dec110817480970894401400b86da001c005804b058e01a406180d7868a035616388408187002c2bb836f018608fc38b82eb1081030e00583bf077608fc120838106ba078415b840d0366114438440698016012c120872b075a0d142bb836f00d102f61b6887080d30e041ae404b822215dc166835b06aa21fa005c23f047a002a003c23f047a01a4003800b801602f402585f50e2a099414140bd847e1c5c13482990e41012e05e82410186012c1cd83a106b9012e11f82990095030e120839d07460d7205ec00b047e1f6413f826705061f8a005c165047e08f438987d10f8e1c4413682eb0f95001e11e8167047e1f1c034827705321f3413882b1072a13c424488bf04ea1dc413187c9034a006c11e823f0f8e08cc005800700ba030c05e87b90f1200f402f82e30276119406b80d50aa904ee09e813b02bd0ac615885b885c7129c24e84eb062a057e3d9815f0f510ac60b3823d0232004415887928023004400380e4856303642b241a582ce08f411f87c700d209dc14c87cd04ea1dc43e482630016001c3bf80c100b9059e03482770532098c158826b04d21f743ba800b000e017406180c1017a059c0b187bd0f021e2c3d587b5030a0692158c069047e0a643eb87d904fa11243ea4299847e0a6422387d885330a64133844708961f8a14cc23d088e1f4213bc069047e08f413f8299088a09dc3e3826d0f9509de13b82650fa90a6611f823d05321f1c13787cc8533099413c87d684ff08fc11e87d104ca1f62087c223021d09160e184e480d301a413f82450bb6141c2dc428385061c6438d82eb0fbd09fe15885d4848b17541a1823d048220a414c82e280d30b9413f85d505ce0e5419082450bc60b1403442e78baa08f427884890a2a0f5443e806507fa2272172c5d5058a0b92171c37111a505961718165047a0e741d187130e22204a172c27f05c708f43e442b1859a0b8a13fc5d504220da4172827f05620c8419e8345068617942b285db05a60b9a175c3a10736204a173c8c101b60b8624584df05d50ac6172832106d20ac4278833d05c10ac615d823d096909fe2ea82e505760da411e82b105ce09fc2f48321057608fc1c882e106ee0dec19b858b056e0254161853685cf0aec171427f8bb60dc413f42b18baa0b9419083690a0e0ac427882e7067a16e4170c2e107210b9e1a282e5857608f411f83f905210b8e1b6827e85c30de41bd8377057608fc2c782b7012a0b0c29d42b385661764197856285670c8c19485608563122428a88bf05ce0be214cc42501a6229a141c3a50e520e941cc839f0e56204a13fc23d10e20a941fe825780ca094e42b887c848b0b8417188a682cb08f43e84069847a09041b882fd118a0a9421283fd00ca01a20aec20f07fe0d8422b404b80961f843ed826f0fa90336066879305c21e6a066c2e505c61f3a025c04b0fba09c43e9404b850609b43eb404386d60e9a018c023048900ae108881b10f900861d3845a802b057438484db02ca059c00a825700421b84018885100561b92018c01502ce136c01884ff04ae1b8c0218252804300540b381650dbe136c01884ff094213ac36a82570dc6010c23c86eb04fe0fb4377885f0db2012c4248501104e0f24134819304aa1b9c06684430dae0084376427f82ce0f6c42a86e084af00540b381650dbe136c01884ff094213ac36a82b3002a059c37581650dbe105426d402184d20082018c01502ce00c437081650dbe136c20c84170dca040e14b86e88063059c0b280150dbe136c1f083c904ae0fdc3718279082a1e14372401589b600540188275006a0c5a018c015094213fc251882709b60594018829904fe040c1ed4299805609fe14c82b10e721cfc13f874285630c2c2888287050210543c34299889e0f6421782df087e1d441e48281099d05a620b87568063136c0b2803107b600ac081c10308321cea081c73d0ea60fbc3b34031802a128c41384db02ca00c4081828505021d22081c1030e7210643a441038032220a018c443002a128427f84db07c20594185886b0e721d1c1568702802b00d426d8165002a0a14140827500621ce4015873c806313ac23c803100561d1c156874c805700ac1e640318ebe1d4c1598700805707e40f9874e802b136c00a8031087e1d4400c802a8063136c00a8031020600d40b284db002a1c3c27f847909d61d3437e82b309ee1d1a081c4db002a00c400c8501104e220a018c30b0a2100ae1e4844f07b210bc16f82451046144200ac1650e1e00d426d84790062134401884db006a040c2398015082e05a401584190de905a620c875c82070f6c1f7875a806300d423c84db09d6) (q (ReplayFast.packedGroup 6 0x14004800f027e015c0c481cb0f8a1ec43e087a70872111c1e887c302e61ef402e826310c6140427f802309421ee442f828b0f4609543dd418983ce07b41b082730a960624035851f08e2146410e821b03b215220c4c13f00e6062414142618432086c13081b50b4d09ce1e083b9028204fc202827f02e6016c139828085071dec0c3877c8503165c2cd88b706620af4271427f87f209fc09f844708961ebc3e287e3030e0cc42cd427f888e1fa2139c3ff03921efa0ecc1b50a9905ee12081eb096503060ec84b280af0ee41e1842f087e10dc2208443018205ec1318005001e04fc12481cb00ae1fe43f987f10fee0f4c1f8888e8183050409f817304e6030413ec7e50f8a10643ef427387720f0c21782df027e0fcc17d87af0f061f943e287e30fa2061426a4261843a08642c2424d813e13020dac141028608940da41ed83fe08042ca40578f421fd43fb87f900ae1fca050c32f014105660f681590ab907b60f682610b69072e0e581cd039214aa0e5c533039616620fcc20f07fe0af422641e781d217aa0dac093036905ee0a08005001204fc220827282b305642a8415b86da056a0acc0df0a8903a6002800f03f205ec074812103f2079c0ac8522847f0dbc43241f98772001400783c301ca05ec21781f9049a08fc2da424d849a0374130c0d90af109363cd84290bbd05ee0f388670a7d05661b78005001e03541a080e90246084c19d832102b216542ce817b0b3d05661ff81210a5e14d40ac853883cf033422480d4819b03341c0836f07520444002800f0786120c07482dd024607cc1ae40cd8152079c1d6827d001e001407283b9078610bc0fc85df019a0b3412641e7801e001407283bd077200241e1834106760d1421781f904c2017412685df03da079c3cd84290b6503360f680cc83f307e42ae427d8702120a13bc0ed11ad027e2448515013d09ce02e817284e30874120c1a1079d08fe2bd85070b7907e62a885070a8907b606d80dd0add079e0f380dd03da1e54135879283db1db43b5826908961dba0f3c52f0ade01543b441e1830a065a0a6c2090299068628f847102bd065e2ca854b01b215b20c5c1890f5a06143df4189831606243d34193870a0964440412b90f604aa0b4c22509d1058e078832902d904ce04a813282c30ca41c8415b87020b1c1d5415586f202820a5c32911150496102881f0459040e12c831e81fb122428a880a81a3122428a88bf101e1152030c36701be078201ac01d0a7900a60ca84048033006413d803508e9001e0308029000d033e40181ef0249028e21182f1085d02861af8390805f0b1c139811107020db41a2833b002e00bc1ae82b70266034407e409f87aa21f403283fd032d001e003815a8137001c2044077800e028a029c007013d01160038872806f001c4154033800e0f12009c007002500c6024828d04c21c74426402586ca12aa010c6610d62141c365401783da005c0108031004a0ab40674025802e0084395802508921d6415d829702d209c420b84c90eb1009600b8037004200c4395843f087211240f3814b09fe212401287410e6d009604d80150296140427f8499094200cc3978733062a13ac37986ff018200940224033909200cc27b87348067005418481930a1600cc3968077062a1bc201bc0170376008439580150872058c02980370dba1bbc37183cb07ba0284224885d0dce13fc1848849049d00de3958021002e06ec0298103006d014e0fc81f700a500de39584390892005438387250e2e1c7c1e5803710d211a2050c0a10dc5040e143827508921d52050c2710141015e1ee81a0802f1c3c3958021048208fc2248161002e040c0b5805682070a1c13a82810eaa1d2c1568763081e0a5c3b040578dce09c413e86e30dc20ab4375840f0205005e1f083f70a0213fc2818499094211dc00b816b0db5005e01a801702aa015c17b81a3015220d20b0c1610e11090600a8706847f10fc0f341ed80621c820f3c01507960f1c398414b8a220fdc1ee873680431cac1ac835308920082067c723082a1c82050c4490dcd026e0dd801502e50116022805c8063111c39540238046209c24c80310852052a03bc0c1117900be003836f0702026c01781f703e604d426b815b024500be00382c706de04441c0835d005e01dc05080cf075e07bc091402f86de044415482a5005e139a059c21d04060d8c08e8489016622ca0d2c2a9005e0a920bcc1cd058612520b3c00700da05e2005c695065e18ba003c167000e15fc0058321034a09dc120800a834b10942e68361116a147c23881a50b89004616181cd03d9002e2e6800b0a860d840e681e7002208fc1c8839506ee0aec15a42418ad60cbc2f1417585860e520afc1ff045504ee1c3804a8017002c09d845b02e904ee2ea813b059e057a077c071033101a60778068847b232c27841b3871a05720bdc36505a603742554167801617ba025c0930095057e11e81b28187086c11640bd891222aa008c3bf02be0edc00880bd080a030c09d401182ce057c0088321080e08f42f782c3027605ec06183fd0b46072c27a839482cf0eec1df840d02be0edc11f823d0a86025c1a782a5054601d4202415f858e0b1422d81750ba904ee003857e818708f41ba807b054900460088167077e0edc11e815e80230efc1dd840d018604ec005823f047a) (ReplayFast.packedGroup 6 0x482012c027004a15a4097804306da0b440dc85e70ba6053c2c9404387060db4168885300860c840a8857c80870d0402140258476015409080d30aa601741908341004a157a02ec05506de02a402e405586de201411f836f059606e402a85d7023e03ac0f788850b110156067836f059606e41b2805501d605242c140558b1a09c42db402781aa15a419080a5025e009c2c380eb06761742013c541064207341c0812f0582015409480b909ba019424080b700fe0b1c41680ed004e1dca052c54101aa04bc052836d02260e0400b835d005e0c840e6812f0682051416081530a8e153c101821b049a08b20a2c1450b9d054e19082c706da015405c8065105a13b4147877282a3050c2f040a586da044c1c0888d014a2164076840b00a20c6c00b835c829f0cac0754149846a08ec1e7842905d105162ba81430ab504a611a823700aa0a2205cc055046a08dc05c8289097611fa02ec51b0a49009e013804900b903ae1be812901d60d1a0a1c23504760d9c06d82e11185050645083fd04ae20f209fc13f08ad016e02d8292827f0ff4450412f868a0352094c23b046e03c4186411b870e201a08bc23904761172081c2110899040619783cf004a14741a584d3014103ee1bd867e81db0b1c15b409b87020b1c15a4035806a026c30f80df0c7d026e06c80dd0cb900d632a863501b61aba002c0050069001e0028006805f00140174077800a059a029c005013501160028076807f00140294037800a0112019c005006d007e0028032802700140094009807e0fa2002c5c90012001200cc2d110a500260048231003100162bd80fb003e080c004813f000a08b426080ed00120062002c009000a060400c40fb8ae600241e083b9027e03ec0048181000a061207dc599080a0ffc0c58252803f03ec00485c90432098400f81cd0a6103ee2e480090af6060409f800501da13040f44009832e002416481d503a60ee41e084050fd21f7c1de84111175033e03983750712025406740ef85922182066c2c30da500260cb80cd0a7e03bc0ad801d0586172409f87af0e561ca40a087b7037605142bd800901f620740c881950f0616f43f48149029e125c10c84a103d2054c26283e107ca1072077c231019b14fc0cb80cd032e075c1dc83c1080a14fc0dd8101040a1fa41ff80ee820322442cc40ef8b420d8416186f901dd03fe16187de81df04dc2c040e985ae20ba072c20f0392054422b40bb8176114a05fc203097e13042378489072e040408d40a783fe099a02bc207031900d6164871d09fa045c08a825f02ce004c125884680570b24286400f85aa0cdc081400d84420e42002c005001a04fc0dd800f03360674109803500560564299402b837600aa01ac1bb00ae070403a857b027e00d429840578af604fc02b400f800a003400780a70386056429640a7838606ec09f8143005215ec02bc0350b4d003e1fe800d001e0ff40068143027e06ec0cc82130ae616c41b4887d0a3a08bc2908558800b00142e4402b827e01d40ce400f80ca01ec1298572800b0034053802b03760da400283fd10fa147411785bd0a42015a002c11901d20014007813f033a019407285bd07aa123c28f82f9084a116c28440a7828604fc0dd857b042622e2015c143027e06ec014857b037604fc101802b040604fc0da82770b0900d610182768057130c07684c08053084c077400d83760622004c21b0346070c0158009110a050c3958729028a07f43e2813f0f5e075c10980e90b7a15ec0a7803480131ca439583c1077a050c0a2802b03fa22ec0a087b707820ee4004800d034e06ac3e2878d014e02fc3ef841100521fa2015c5c902821edc0c380fb03561e340d481a70e4e085c10284e5097e11bc182802b0f4a04a409785908057061c0a087b707ca00fc0f18157094a12e40158421086503ee2e480ff042e07dc0fa80fb0b4a090438e85aa81f703ec015c7ef030e101c10b81ef087a1f944548413081e228c015857a81f708940a087b70012003c2e081e501f61e9207fc1410f6e0ef4004800f078616b411280ff086a1e943f781e50b7e16140788556830f061c0cb87ea830f061c0cbc0e908b5061e1e083bd036204fc3d781ef000a050c0048187030206640cd82a100ea0a7c3e887df0486098c13d805d0eed061e09f87af0f8a0f041dc84050fd2061c0c4c0190b3106162b985b1000a003c10f8558815f080c10e837b046608b405788ac8307080c360417383fe05e20acc1cd038a16a20a7c21106c21b040ee814e81771224278814a80fb0c9c4454067901a07240a84057839a148a011c3ff0055007e002800d00fa15c429880670b2d00660a080050012003c09f800d0046006403e80e5003e10fc21c8447030605cc02e826300ae1e6c3cc878f0f3a1de41e8849f0a25015e0cb81c70a4614bc06c8526803f003c00280e5027e1ebc3e2879f03c21e0a00cc02302820014007813f0152039402b87af0f6e1f143cf819702b2007c0c2818705be1e0c3f4829f05421f7c3e883d30032091c3bb84cd02e202ec25087e509d61e3202bc141027e10fc0c1844702e6016c02b41838f82008c007800501ca1e440ac82df032e1c3409f87a70e161c3c0f683d103ba11ec2b7849b05de10ac43c841f042a1efc0c5881d03060f5410b848c80af03a40f681c90a960a042d040238282)))) (q (q (ReplayFast.packedGroup 6 0x18bc0a580db0d2a027434c4025835a06bc09e802480fb042c06583048017002c2fd800b025618cc10d82c300fa026641c800280fb086c03e862e8017002c30383610436091428784c709a604a400186048017002c04c8003001a1a7a04cc00b01c61a1a005c1cd0586038c089821b048a20e426380450006134c0eb81750716116c00587450e3902160588485021100361bc8219040a0d84006403b80761b2200fc105015a007a029c371106e2084152403b8d72075401d81d30376033c029864b06d220643164053821a019c328403b837607540e9803b03fe19c411684c10a2a0f3c029810d0d51014e03981110cd61a4c316809d014e1a5a01dc6710d36008c0868650804b00ec01280848057025c1c2802b06ba0b6c029403f812a0e2416482b907f60ada019c24b054900b616a833506d60e0c2658169013200fc019802d00910186214806081a30844068412b825618c40e685f28257070c2fb412986f20582091c12103d222dc0e3868a80f301e40af400d86520032090c20103fe1a22012c02508f90476350867b0237088c0b140bf84060d8c1bd821d017e003208bc2c3109d01c611e839480af084c0be807100ad00a60be8028817f080c05f84c2818319fc33b80c10cf1040619886a281ff189c198867c80b3016406240fd816619041968642800f0cdc00340bf86c602fa074c11103b5030e1918154815b113c074400380060112021c28d008502ae10880fc81430874095407984360874339406b86c208140064057833e0f5c0cc404d8142209444940478382030a020c1cd00ad00f627d847100d500260048616806b19fc33b80af0c4d000e00182d5060e0ce427c803504c6096418e87e30fb2010412883df049e00f43db83e30f1a01343f54041897a140c21e84370fca12dc3f64035802e1ca438e40098c02141c307400384620e2c001803500120e2c22d82c501fd002611880030716002401ac0ed08b61e7a004c0170462000c1c583850202116c16187df0f3e1ca401a80470f4a01e43ec80090fde10ec18887e506ba09a414a87d08013010426c84a908961f9400482750cd21eda03cc729002e0c3c157829d0f1a1e0c05680ab0f8a05ac3bb40478e52005c18c83130fb20a6c14a87d104d209ac3f28777008e05bc03c41018462000c1c5845b0fc61e7c01a832d0662190a076c4ef0bfe17e406c860c81bb02c4088837500f6069200fc4030802007a064c3cf0c8502ce198832f0d9502be06e8100813b1c7444c8016807f0e1c1128803026a03dc01f409b82ca0e4a040c645065e1b42035c2050985015e05780b2809f12b40c740458c321b1c07680810d32071c06488c90982122444b866700d61b1c02b80ed01021a6430c8381038e032446484c508da130428a83ff0a1e212c1b284250da20d04022840708360b0419f86cc808b0b1c04d8859009e027401983010606092c02240ed8d8e01ac30c82050462199c076809f09822042076c2190d7d032610e8680810304dc02bc0ed0d8e045c35380c90c321a6444f84c1038205dc1ff8057010219d208bc0ed0c3201ac08b8685112a00bc32740ed80d61b1c08d86190462193c04f84c101d9046e363861900d6046c08b806b0d8e0b1c30c811d07fa20fc333411d81021a0208bc6190d8e01ac08b811b849a227a08bc06b005e199a012c02508c1020610280810ffd032610e821b0cdd01161ab82d9008901ae064801d0c31015e28a806b00ae212a086c2050436089c260850f07fe05dc32380578692015a064c0c90c8903b644f86a6819303b406480e386c2028a064c0ed0192186434c86b7002205ec19886d101c61b32076c619019208c4346886f019903ae071807b01620aac00b82f281c701ec44c40c98c8a032430c81370cce1b1c353889f098e134c16180e281cb086c0a640e3872a0cbc19886d101ce1b32064c61901920072070c37b019903261b0861907661a04363821d040a05e2000c489000101f61b0850e80ab06f42724001804a08441b488bf023a032400d8000804b172c01285e101c215a2012c0250b96080c02a836301ca16bc0e1821b045a1304263848909a6047403280eb01c6179c24a807d057620f42e940eb804a172c10180ea81cb04dc07240eb86e203f2072c0e50b25039e162814081cb01541bd802506c6042c11d823901d608441a68467022e123c28e84f105f2039c07285c681d700941088025021608e411d805506c60dec233851d102a009402a836306f608e411d810b069a123c08e8065022e13c41c982bb106d0396012810b047208ec02a836306f60d3423884c281c701541bc85e681c30154012832f028502e61c4809505920ae205bc1c3024900de1c38037027100960128054814b06840354087858a2282003c2d50326233c003883c804b15f401280870ad20cbc2f0408786c20c842b483310652021c2c9810d06f6045c249883b0b85028e1ff80e4810f174c04385e6811b0b3c41e4087870e0b541b98111010e200409182ff085a07cc0514087870e0b5407080e300ba21dc01b801304b6046a02ec38705aa0dcc088880303ee0d72012c0250bda15f4043854100ba033c2c94087804a17b400885ca80bb0dec086823904760d842824055804a17b2024c03307e5007622d801c804f02340134043809208a44264025804a172a013c0870066) (ReplayFast.packedGroup 6 0x4242fd400b80c2190a003c0070016004400040078016003c0038001002a0ca419783310d660244357401584620054005800f019e19dc3448121013a1ad200ac00f0d59002e005800f002a19dc07082310d110056307800f800200ac007801180e6018c08f808f0091003e0158111001e01140038329002a00441b0807b01461812018c0af0cfd00ae00a802b04620d840518694805702bc0034029916e048c308402781ea1a5200ac007015e044436286bb002a184c0568361000e0de4194812901e6031427980850d1d00560398015057a2264361401586c2001c00080150d8e04ec034867a802b0de436982310d1d001e0038627001704dc00040078c6e001c1bd83610c7a08740b940078bf6000431e80070c8a04ec313821d06c2002c287862e801700041ba81110052015c00a802a800f17ec31b863d03fe0de40198627012e18e2000c001000e044c0058653006a1a9c00780fa8017044c067860b0c661a840088329065e1a9c00786a4800f00c401380a90002002c00380af06c2044c023808b06f202ec19480530cb500c60038001001602bc013803106ea02a4105836102260e24007804506f20ca4094805309e2145406684570d1e0ff4075403181521b1410d81c101c60b0c04c8694804f00c4000800b000e009c000800b000e0d8405780470002002c1c48095017200fc1648013056e041404383ef00a204c410b804f0cce0534363404f8002002c1bc80bb0179011e36280e50cc900c60188361000e00040058113019e003c3098045043601ec2878604806300040058007015e033c30b402786c218040728612800f18f4000800b000e1894283864306e20d8410d80db004e1914085888b07260aec00d40278002002c10580ab098208aa003c0010016044c10580070c7a00c400f802700ba1912018c21b06c217ec02381c1098e049426983fd001e021c02280c30c81001e000800b0c860f3c28f84710c7a015401840018002001c33b862706c202bc33f801302061a02000c0010d3a18cc1b0820b015e1a94027865301b201dc0738100809f000434e80070c6602bc352837b01121a840358331009e1a8a026c0130c45001600986668003001c03c8361011a046c08c82230152000400280f901ce0cc43584005859208441b0837b08a60364243848f00ee11bc28f8331025a04fc03f8017000a1b32000c37b009a0d8408d822300e2177435a800108a603f407b8486811b02a431b85670a0e000416486430036050432286410be2003a03cc3610446001c03c811b011a195c33380af00261992046c361022203bc1fe809b014a0234056c00f0d8d026e1b080b70d5902361b080af014a1b1203cc36104461894077863d07fa02da038c6b70da2020406f4013801e04540fd80130009013e039808c806b1a7432980bb0c65001e03c8003006a026c02786810cda02b4161864906c601c400380fe80f3013c33b804f01360b0c3138329072a13ec23880790cf500d602780348137180c027c10f009e0dec04d86a50162000c3538687022e02b432940b1821e013c04d86a505861a741bd80b506c2082c341839307fa13cc242863301760ca40788653010e02c435180d3020d026e161869d06f60d7c04d40e981d20112087c10f009d032e0038660809f182c1bd860f024e000c30285fb009e07e405780ca824f0d8408d85fa823b039c30a410d8432036a03dc36106f207fc1948129016201ec03584f109f6034c0f584b10a2a11c40ef845703d2051c1fe81bb0339042e1bc86448213083446c869481870de415f8327071d018619182d300c1014e10d806a806718dc00fc0cf02260b2404a838901720adc1f780c30066187431d801f0c52014c1ff825680670b2406180b90712025415b83ef060e00cc44680510c4a017c321403381860de4319821b0c4a036c32180330761016e167805a82070ca41bc839109f611c403c811c81f71a7428386a481b708241104089843a036a02bc1d100ad00a60e8802880fb0e4c03e808881bf08241af80df00ef0dec03b839081f3195c2dd800081ef11bc443819281eb03ec06640138592004a06dc2230d41032e30a889b0c2d030e0b280c2818b0b0c0d940a1838e11aa04bc0f50141022606884f081030094040406d8122187a031c17f011201b40314091812e064a045c00f008901de46a84f0806f024c11288c701f203dc01b8077119901660e980588067006c312401386e2024404580770066004a05ec64d03f21982041c36306be1992027c177037e013c0ae40398cc60cbc311400186c6088c1bd816d08b20e4401c808309e214544068000816b182c0668686815b0444007409d83920d7c235400b80161ab203ec3610586040c1c983fd09e202f41a8406586461882018c2310c5d003e38e8017000f0b14003800e804b0ca4191864280370ca419381410c81002e34e801b0016033c32b401b8016006c01286370d6a02d435b40258712025416482b705720fbc1018113003e009200dc3870406002c05481270226025416482b703260ae412e8017080e006c3448075007e0ed4153803103aa031202fc2cf028100961c48095043602a4093811305920ae4203801b0386019200dc363043606f40bb8055030612fc26084af00fa122442d81cf00be006c012406586c608b40c184c1098e122426981cf00ca)) (q (ReplayFast.packedGroup 5 0x4164800700ea031c0b8827c800f003400881c9000d004600280030f8a0006000815b08920354000400984f20022007c26f0011002e14280098d860024008800b0d46070c27284c10a2a004c36583cf0d61002600886a30436003c005837f060e182400b84e50982027c163866101d2037436580090d21004600a821d00220064011866080330444007800b06fe005410e80110a1e005c1b288330d950056008800f001619f400c8661005a1b2c00a80088033019c008c691001e002c1bf80170022198416380dc802304dc33e80190022003a00cc6150d22003c28b800b0676205c010400b8d62003c0058661003200bc33e40198c821b3405386c280171b0c00586150c821ac41b481cd1031002e10886410d9a002c133867c802b086435e400b801e0e0c165809502660db400580b9056e035c1f78430802309341364001800200ea007c0010d9d003600086c880170db400c400986ca143a003c0010d350016000801c8007186c000c003000a000400386ad01260b2400486b7006e01bc02c40098c6e00343554007800e000c3568637017e19da003c0070006195a002c0070006000430786570d5a010409b867680070024001800500160ca4198800f00be004c366400f80160014001808100020244059400b8012000c002800b00be004c213400b8012141c3214009800a000c0048331065e0ca4003800b00b6004c32f400b800e000400780108013001400180070012016c30f83270099002600380010c42002c0084003800a005428380090036000c022801f01ce2254192401f800203f4468802680370d8c190837906520c9c012801b0c820dc415d824900f900260028015000e00242fd83310239005600381b70c4a0ca419880cb0089004601c832900c9003e048865c80170cb40364005801e002c000800506c60044229848909e20e441bb804b0766004c01840118016003c0008627003e04ec322400f86f6002c003801106c6082406f8077072203642788643001e0dc40558644802318941328658801f222c0198627007a18f2002c00b000e00d4002820b06c2001c312812909e2145422b815d07fa0414326400b8016082c0078363002a000c022801105aa0ce41b880d1098200a200ac0bb111618e4086863c801f001c10586250cb2196c1b0800d00060052005c0070002002401a800b008a00ac007837b0912123c278851f072a032415f80c111a2008201ac0070cca02bc312402b8006001c1b1839109e21224229849111b203b4436862a802b001c00081370c0219340508648801702ec0054011800e196c309868f10da000409b81f0801f000c003808308a6) (q (ReplayFast.packedGroup 1 0x2400587d100861dda007c0070892112c00187df0fca003c3ec400186820002006c33b0001001e1638000800b03540004003868a000622d80050006) (ReplayFast.packedGroup 0 0x5000e11242258003001a000400787df0fca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12844 : (runProg 6 (evenMask 217) (s12844,get4 s12844 0) p12844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s12844 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u29 Z1502 29),(R u102 Z2770 102),(R (R Z4767 u63 63) u127 127)⟩,⟨Z308,Z1834,Z3399,(R (R Z5302 u63 63) u127 127)⟩,⟨Z569,Z2185,Z3794,Z6140⟩,⟨Z1095,(R u109 (R u103 Z2410 103) 109),Z4194,(R (R Z6940 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z44 1),(R u29 Z1565 29),(R u49 Z2908 49),(R Z4914 u76 76)⟩,⟨(R u103 Z344 103),(R u102 Z1969 102),Z3498,(R (R (R Z5541 u63 63) u96 96) u127 127)⟩,⟨(R Z719 u80 80),Z2242,Z3881,(R (R Z6328 u16 16) u80 80)⟩,⟨Z1147,Z2473,Z4350,(R Z7237 u64 64)⟩⟩,⟨⟨(R u1 Z103 1),(R u113 (R u65 Z1705 65) 113),(R u124 (R u92 Z3093 92) 124),(R (R (R Z5020 u63 63) u76 76) u127 127)⟩,⟨Z392,(R u56 Z2049 56),Z3615,(R (R (R Z5701 u63 63) u91 91) u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u124 Z2280 124),(R (R Z4047 u63 63) u127 127),Z6480⟩,⟨Z1209,(R u113 Z2517 113),(R (R (R Z4510 u63 63) u91 91) u127 127),(R (R Z7431 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z1815,Z3319,(R (R Z5156 u63 63) u127 127)⟩,⟨Z492,Z2150,Z3715,Z5992⟩,⟨(R u92 (R u84 Z1020 84) 92),(R u62 (R u45 Z2332 45) 62),(R Z4096 u76 76),Z6636⟩,⟨(R Z1330 u28 28),(R u49 Z2579 49),(R (R Z4671 u63 63) u127 127),(R (R Z7468 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u29 Z1506 29),(R u103 Z2829 103),Z4816⟩,⟨Z329,Z1840,Z3452,(R (R (R Z5442 u63 63) u90 90) u127 127)⟩,⟨(R (R Z588 u16 16) u28 28),Z2197,Z3830,(R (R Z6300 u16 16) u80 80)⟩,⟨Z1111,(R u109 (R u103 Z2423 103) 109),Z4227,(R (R Z7072 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1628 u28 28) u64 64),(R u62 Z2965 62),(R (R Z4955 u76 76) u96 96)⟩,⟨Z353,(R u102 (R Z1974 u101 101) 102),Z3506,(R (R Z5580 u63 63) u127 127)⟩,⟨(R Z745 u16 16),Z2249,Z3980,(R (R (R Z6346 u16 16) u64 64) u80 80)⟩,⟨Z1161,(R Z2484 u80 80),(R Z4378 u96 96),(R (R Z7401 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z118 65),(R u102 Z1749 102),(R u124 (R u92 Z3097 92) 124),(R (R Z5072 u63 63) u127 127)⟩,⟨(R u1 Z408 1),(R u103 (R u102 Z2060 102) 103),Z3619,(R (R (R Z5746 u63 63) u96 96) u127 127)⟩,⟨(R Z906 u20 20),(R u45 Z2301 45),(R Z4054 u76 76),Z6540⟩,⟨(R u56 Z1216 56),(R u49 Z2525 49),(R (R (R Z4550 u63 63) u96 96) u127 127),(R (R Z7445 u16 16) u80 80)⟩⟩,⟨⟨(R Z270 u38 38),Z1821,Z3328,(R (R Z5186 u63 63) u127 127)⟩,⟨(R (R Z509 u76 76) u90 90),Z2157,Z3739,Z6012⟩,⟨(R u92 (R u84 Z1030 84) 92),(R u62 (R u45 Z2339 45) 62),(R (R (R Z4119 u63 63) u76 76) u127 127),(R (R Z6749 u16 16) u80 80)⟩,⟨(R u29 Z1468 29),(R u49 Z2590 49),(R (R Z4705 u63 63) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R u29 Z1510 29) 62),(R u56 Z2843 56),(R (R (R Z4848 u63 63) u91 91) u127 127)⟩,⟨(R u103 Z333 103),Z1865,Z3460,(R (R Z5472 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z654 93) 109),Z2218,Z3866,(R (R Z6310 u16 16) u80 80)⟩,⟨Z1124,(R (R Z2458 u16 16) u64 64),(R (R Z4250 u63 63) u127 127),(R (R Z7190 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2999,(R (R Z4968 u76 76) u96 96)⟩,⟨Z359,(R u103 Z2013 103),Z3564,(R (R (R Z5616 u63 63) u90 90) u127 127)⟩,⟨(R Z771 u80 80),Z2260,(R Z4002 u91 91),Z6392⟩,⟨Z1183,(R u49 Z2505 49),(R (R Z4426 u90 90) u96 96),(R (R Z7411 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1787 u39 39),(R u109 (R u93 Z3151 93) 109),Z5110⟩,⟨(R u65 Z447 65),(R u102 Z2071 102),Z3639,(R (R Z5842 u63 63) u127 127)⟩,⟨Z954,(R u109 Z2314 109),(R (R Z4070 u76 76) u90 90),(R Z6568 u64 64)⟩,⟨Z1230,(R u49 Z2531 49),Z4567,(R (R (R Z7452 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z287,Z1826,Z3339,Z5230⟩,⟨Z519,Z2170,Z3759,Z6052⟩,⟨(R u92 (R u84 Z1035 84) 92),(R u109 (R u102 Z2360 102) 109),(R Z4142 u91 91),(R (R Z6783 u16 16) u80 80)⟩,⟨(R u93 Z1486 93),(R u113 Z2614 113),(R Z4733 u76 76),(R Z7511 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u29 Z1554 29),(R u56 Z2859 56),(R (R Z4893 u63 63) u127 127)⟩,⟨Z340,(R u102 Z1963 102),Z3489,(R (R Z5498 u63 63) u127 127)⟩,⟨Z671,Z2224,Z3876,(R (R Z6318 u16 16) u80 80)⟩,⟨Z1142,Z2466,(R Z4326 u96 96),(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z99 1),(R u49 (R u1 Z1678 1) 49),(R u124 (R u92 Z3085 92) 124),(R (R (R (R Z5001 u63 63) u76 76) u91 91) u127 127)⟩,⟨(R Z379 u16 16),(R u103 (R Z2027 u101 101) 103),Z3591,(R (R (R Z5646 u63 63) u90 90) u127 127)⟩,⟨Z776,(R u124 Z2271 124),Z4026,Z6456⟩,⟨Z1200,(R u113 Z2510 113),(R Z4452 u90 90),(R (R Z7424 u16 16) u80 80)⟩⟩,⟨⟨(R u84 Z179 84),(R u103 Z1796 103),(R u62 (R Z3183 u61 61) 62),(R (R (R Z5137 u63 63) u91 91) u127 127)⟩,⟨Z471,(R u109 Z2116 109),Z3651,Z5968⟩,⟨(R u84 Z968 84),(R u109 Z2320 109),(R (R Z4078 u76 76) u96 96),Z6596⟩,⟨(R u29 Z1255 29),(R u113 Z2557 113),Z4652,(R (R (R Z7460 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u102 Z292 102),Z1830,Z3372,(R (R (R Z5257 u63 63) u91 91) u127 127)⟩,⟨Z556,Z2180,Z3763,(R Z6097 u64 64)⟩,⟨(R u29 Z1056 29),(R u45 Z2383 45),Z4162,(R (R Z6902 u16 16) u80 80)⟩,⟨(R u93 Z1497 93),(R u124 (R u84 Z2674 84) 124),(R Z4744 u76 76),(R Z7687 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1503 29),(R u102 Z2779 102),(R (R Z4783 u63 63) u127 127)⟩,⟨Z314,Z1835,Z3433,(R (R Z5306 u63 63) u127 127)⟩,⟨Z580,Z2186,Z3799,Z6144⟩,⟨Z1102,(R u109 Z2412 109),(R Z4203 u90 90),(R (R (R Z6945 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u1 Z45 1),(R u29 Z1567 29),(R u113 Z2927 113),(R Z4915 u76 76)⟩,⟨(R u103 Z345 103),(R u102 (R Z1971 u101 101) 102),Z3500,(R (R Z5550 u63 63) u127 127)⟩,⟨(R Z720 u80 80),Z2243,(R Z3974 u76 76),(R (R Z6336 u16 16) u80 80)⟩,⟨Z1148,Z2475,(R (R Z4368 u63 63) u127 127),(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1735 u38 38),(R u124 (R u92 Z3094 92) 124),(R (R (R Z5041 u63 63) u76 76) u127 127)⟩,⟨Z398,(R u56 Z2050 56),Z3616,(R (R (R Z5716 u63 63) u96 96) u127 127)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u124 Z2282 124),(R (R Z4048 u63 63) u127 127),Z6484⟩,⟨(R u56 Z1210 56),(R u113 Z2519 113),(R (R (R Z4511 u63 63) u91 91) u127 127),(R (R Z7432 u16 16) u80 80)⟩⟩,⟨⟨(R Z244 u101 101),Z1818,Z3320,Z5172⟩,⟨Z503,Z2151,Z3719,Z5996⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u45 Z2333 45),(R Z4100 u76 76),Z6640⟩,⟨Z1374,(R u49 Z2587 49),(R (R Z4672 u63 63) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u62 (R u29 Z1507 29) 62),(R u103 Z2832 103),(R (R Z4825 u63 63) u127 127)⟩,⟨(R u103 Z330 103),Z1847,Z3454,(R (R (R Z5453 u63 63) u91 91) u127 127)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2209,Z3847,(R (R Z6301 u16 16) u80 80)⟩,⟨Z1114,Z2435,Z4228,(R (R Z7076 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2970 u60 60),(R Z4959 u76 76)⟩,⟨Z354,(R u102 (R Z1975 u101 101) 102),Z3528,(R (R (R (R Z5597 u63 63) u90 90) u91 91) u127 127)⟩,⟨(R Z747 u16 16),Z2251,Z3990,(R (R (R Z6348 u16 16) u64 64) u80 80)⟩,⟨Z1167,(R Z2485 u80 80),Z4394,(R (R Z7405 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z125 65),(R u102 Z1756 102),(R u124 (R u92 Z3098 92) 124),Z5097⟩,⟨(R u1 Z414 1),(R u103 Z2065 103),Z3620,(R (R Z5773 u63 63) u127 127)⟩,⟨(R Z907 u20 20),(R u45 Z2302 45),(R Z4062 u76 76),Z6544⟩,⟨(R u56 Z1217 56),(R u49 Z2526 49),(R (R (R Z4551 u63 63) u96 96) u127 127),(R (R Z7446 u16 16) u80 80)⟩⟩,⟨⟨(R Z272 u38 38),Z1822,Z3333,Z5217⟩,⟨(R (R Z511 u76 76) u90 90),Z2158,Z3741,Z6016⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u109 Z2356 109),(R (R (R Z4120 u63 63) u76 76) u127 127),Z6754⟩,⟨(R u29 Z1473 29),(R u49 Z2591 49),(R (R Z4706 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u93 Z1534 93),(R u56 Z2846 56),(R (R (R Z4858 u63 63) u96 96) u127 127)⟩,⟨Z334,Z1870,Z3462,Z5489⟩,⟨(R u109 (R u93 Z660 93) 109),Z2219,Z3868,(R (R Z6312 u16 16) u80 80)⟩,⟨Z1135,(R (R Z2459 u16 16) u64 64),(R (R Z4251 u63 63) u127 127),(R (R Z7192 u16 16) u80 80)⟩⟩,⟨⟨Z88,Z1659,(R (R Z3021 u60 60) u63 63),(R (R (R Z4978 u63 63) u76 76) u127 127)⟩,⟨Z363,(R u103 Z2022 103),Z3566,(R Z5632 u90 90)⟩,⟨(R Z772 u80 80),(R Z2266 u60 60),(R Z4006 u96 96),Z6416⟩,⟨Z1193,(R u113 Z2506 113),(R Z4430 u90 90),(R (R Z7413 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1788 u39 39),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z5114 u63 63) u127 127)⟩,⟨Z459,(R u45 Z2084 45),Z3642,(R (R Z5846 u63 63) u127 127)⟩,⟨(R Z958 u20 20),(R u109 Z2316 109),(R (R Z4071 u76 76) u90 90),Z6572⟩,⟨(R u84 Z1233 84),(R u49 Z2532 49),(R (R Z4587 u63 63) u127 127),(R (R Z7453 u16 16) u80 80)⟩⟩,⟨⟨(R u102 Z288 102),Z1827,Z3351,(R (R Z5234 u63 63) u127 127)⟩,⟨Z522,Z2171,Z3760,Z6068⟩,⟨(R u84 Z1038 84),(R u109 Z2362 109),(R Z4146 u96 96),(R (R Z6785 u16 16) u80 80)⟩,⟨(R u93 Z1488 93),(R u113 Z2617 113),(R Z4737 u76 76),(R Z7651 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u29 Z1555 29),(R (R u56 Z2864 56) u64 64),(R (R Z4897 u63 63) u127 127)⟩,⟨(R u103 Z341 103),(R u102 Z1964 102),Z3493,(R (R Z5502 u63 63) u127 127)⟩,⟨(R Z694 u16 16),Z2230,Z3877,(R (R Z6320 u16 16) u80 80)⟩,⟨Z1143,Z2467,Z4330,(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z100 1),(R u49 (R u1 Z1679 1) 49),(R u124 Z3086 124),(R (R Z5005 u76 76) u96 96)⟩,⟨Z380,Z2030,Z3595,(R (R (R (R Z5662 u63 63) u91 91) u96 96) u127 127)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u124 Z2274 124),Z4028,Z6460⟩,⟨Z1201,(R u113 Z2513 113),(R (R (R Z4465 u63 63) u90 90) u127 127),(R (R Z7425 u16 16) u80 80)⟩⟩,⟨⟨(R u84 Z186 84),Z1800,(R (R (R (R Z3314 u96 96) u120 120) u126 126) u127 127),(R (R (R Z5147 u63 63) u96 96) u127 127)⟩,⟨Z472,(R u109 Z2121 109),Z3654,(R (R Z5972 u16 16) u80 80)⟩,⟨(R Z988 u91 91),(R u109 Z2321 109),(R Z4083 u76 76),Z6604⟩,⟨Z1316,(R u113 Z2558 113),Z4656,(R (R Z7461 u16 16) u80 80)⟩⟩,⟨⟨(R u102 Z293 102),Z1831,Z3378,(R (R (R Z5267 u63 63) u96 96) u127 127)⟩,⟨(R (R Z559 u76 76) u91 91),Z2182,Z3764,Z6104⟩,⟨(R u29 Z1057 29),(R u45 Z2386 45),(R (R Z4186 u63 63) u127 127),(R (R Z6932 u16 16) u80 80)⟩,⟨(R u93 Z1498 93),(R u113 Z2708 113),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u93 Z1498 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R u29 Z1504 29) 62),(R (R Z2782 u120 120) u126 126),(R (R Z4812 u63 63) u127 127)⟩,⟨(R Z322 u39 39),Z1837,Z3434,Z5425⟩,⟨(R (R Z586 u16 16) u28 28),Z2188,Z3823,Z6160⟩,⟨Z1107,(R u109 (R u103 Z2419 103) 109),(R Z4206 u91 91),(R Z6970 u64 64)⟩⟩,⟨⟨(R u65 Z62 65),(R u93 Z1593 93),Z2946,(R (R (R Z4920 u63 63) u76 76) u127 127)⟩,⟨(R u103 Z346 103),(R u102 (R Z1972 u101 101) 102),Z3503,(R (R Z5571 u63 63) u127 127)⟩,⟨(R Z721 u80 80),Z2246,(R Z3975 u76 76),(R (R Z6344 u16 16) u80 80)⟩,⟨Z1154,Z2478,(R Z4370 u90 90),(R (R (R Z7306 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u65 Z115 65),Z1736,(R u124 Z3095 124),(R (R (R Z5046 u63 63) u76 76) u127 127)⟩,⟨Z402,(R u103 (R u102 Z2057 102) 103),Z3617,(R (R (R Z5737 u63 63) u96 96) u127 127)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u124 Z2285 124),(R Z4050 u76 76),(R Z6492 u64 64)⟩,⟨(R u56 Z1211 56),(R u113 Z2521 113),(R (R (R Z4512 u63 63) u91 91) u127 127),(R (R (R Z7433 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z247,Z1819,Z3324,(R (R Z5177 u63 63) u127 127)⟩,⟨(R (R Z506 u76 76) u90 90),Z2152,Z3729,Z6000⟩,⟨(R u92 (R u84 Z1026 84) 92),(R u62 (R u45 Z2335 45) 62),(R Z4104 u76 76),Z6676⟩,⟨Z1380,(R u49 Z2588 49),Z4676,(R (R (R Z7478 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u29 Z1508 29),(R (R Z2835 u120 120) u127 127),(R Z4831 u90 90)⟩,⟨Z331,Z1848,Z3456,(R Z5458 u96 96)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2211,Z3855,(R (R Z6302 u16 16) u80 80)⟩,⟨Z1117,(R Z2456 u64 64),Z4231,(R (R (R Z7081 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1630 u16 16) u64 64),(R u124 Z2986 124),(R Z4961 u76 76)⟩,⟨Z356,(R u103 Z2009 103),Z3531,(R (R (R (R Z5607 u63 63) u90 90) u96 96) u127 127)⟩,⟨(R Z748 u16 16),Z2253,Z3994,Z6352⟩,⟨Z1170,(R Z2486 u80 80),(R (R Z4418 u63 63) u127 127),(R (R Z7406 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z126 65),Z1762,(R u124 Z3099 124),(R (R Z5101 u63 63) u127 127)⟩,⟨(R u65 Z434 65),(R u102 Z2067 102),Z3632,(R (R Z5778 u63 63) u127 127)⟩,⟨(R u84 Z921 84),(R (R u45 Z2312 45) u61 61),(R Z4066 u76 76),Z6556⟩,⟨(R u56 Z1221 56),(R u49 Z2529 49),(R (R (R Z4552 u63 63) u96 96) u127 127),(R (R Z7447 u16 16) u80 80)⟩⟩,⟨⟨(R u102 Z277 102),Z1823,Z3335,(R (R Z5221 u63 63) u127 127)⟩,⟨Z512,Z2159,Z3756,Z6020⟩,⟨(R u92 (R u84 Z1033 84) 92),(R u109 (R u102 Z2357 102) 109),Z4130,Z6755⟩,⟨(R (R u29 Z1483 29) u61 61),(R u113 Z2612 113),(R (R Z4707 u63 63) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1552 u90 90) u96 96) u126 126),(R u56 Z2847 56),(R (R Z4867 u63 63) u127 127)⟩,⟨(R u103 Z335 103),(R u102 Z1961 102),Z3463,(R (R Z5493 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2220,Z3874,(R (R Z6314 u16 16) u80 80)⟩,⟨Z1136,(R (R Z2460 u16 16) u64 64),(R Z4318 u90 90),(R (R Z7193 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z91 1),(R u49 (R u1 Z1669 1) 49),(R (R Z3051 u91 91) u127 127),(R (R Z4981 u76 76) u90 90)⟩,⟨Z365,(R u103 (R Z2024 u101 101) 103),Z3575,(R (R (R Z5637 u63 63) u90 90) u127 127)⟩,⟨(R Z773 u80 80),Z2269,Z4022,Z6424⟩,⟨Z1195,(R u113 Z2507 113),(R Z4442 u90 90),(R (R Z7417 u16 16) u80 80)⟩⟩,⟨⟨Z159,Z1789,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z5117 u90 90)⟩,⟨Z460,(R u109 Z2110 109),Z3647,Z5960⟩,⟨(R Z959 u20 20),(R u109 Z2317 109),(R (R Z4072 u76 76) u90 90),Z6576⟩,⟨(R u84 Z1239 84),(R u113 Z2554 113),(R (R Z4588 u63 63) u127 127),(R (R Z7454 u16 16) u80 80)⟩⟩,⟨⟨(R u102 Z289 102),Z1828,Z3352,(R Z5241 u90 90)⟩,⟨Z531,Z2176,Z3761,Z6072⟩,⟨Z1042,(R u109 (R u102 Z2364 102) 109),Z4151,(R (R Z6787 u16 16) u80 80)⟩,⟨(R u93 Z1491 93),Z2626,(R (R Z4738 u76 76) u90 90),(R Z7672 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u29 Z1556 29),(R (R u56 Z2865 56) u64 64),(R (R Z4910 u76 76) u96 96)⟩,⟨(R u103 Z342 103),(R u102 Z1965 102),Z3495,(R (R (R Z5520 u63 63) u90 90) u127 127)⟩,⟨(R Z695 u16 16),Z2236,Z3878,(R (R Z6322 u16 16) u80 80)⟩,⟨Z1144,Z2469,Z4342,(R (R Z7200 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z101 1),(R u113 (R u65 Z1695 65) 113),(R u124 (R u92 Z3087 92) 124),(R (R (R (R Z5011 u63 63) u76 76) u96 96) u127 127)⟩,⟨Z386,(R u56 Z2047 56),Z3613,(R (R (R Z5671 u63 63) u91 91) u127 127)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u124 Z2276 124),Z4030,Z6464⟩,⟨Z1203,(R u113 Z2514 113),(R (R (R Z4466 u63 63) u90 90) u127 127),(R (R Z7428 u16 16) u80 80)⟩⟩,⟨⟨(R Z189 u76 76),(R u103 Z1808 103),Z3317,Z5150⟩,⟨Z475,Z2133,Z3660,Z5976⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u109 (R Z2328 u101 101) 109),(R Z4094 u76 76),Z6612⟩,⟨Z1327,(R u49 Z2577 49),(R (R Z4669 u63 63) u127 127),(R (R Z7462 u16 16) u80 80)⟩⟩,⟨⟨Z294,Z1832,Z3384,(R (R Z5276 u63 63) u127 127)⟩,⟨(R (R Z562 u76 76) u91 91),Z2183,Z3774,Z6132⟩,⟨(R u93 Z1070 93),(R u45 Z2395 45),(R (R Z4187 u63 63) u127 127),(R (R Z6934 u16 16) u80 80)⟩,⟨(R u93 Z1499 93),Z2734,(R Z4755 u90 90),(R u93 Z1499 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u29 Z1505 29),Z2787,(R Z4813 u90 90)⟩,⟨Z328,Z1838,Z3451,(R (R Z5430 u63 63) u127 127)⟩,⟨(R Z587 u16 16),Z2189,Z3829,(R (R Z6296 u16 16) u80 80)⟩,⟨Z1108,(R u109 Z2421 109),Z4215,(R Z7026 u64 64)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1627 u16 16) u28 28),(R u62 Z2953 62),(R (R (R Z4936 u63 63) u76 76) u127 127)⟩,⟨Z347,(R u102 (R Z1973 u101 101) 102),Z3505,(R (R Z5576 u63 63) u127 127)⟩,⟨Z724,Z2247,Z3978,(R (R (R Z6345 u16 16) u64 64) u80 80)⟩,⟨Z1155,(R Z2483 u80 80),(R Z4374 u91 91),(R (R Z7399 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1737 u38 38),(R u124 (R u92 Z3096 92) 124),(R (R (R Z5050 u63 63) u76 76) u127 127)⟩,⟨(R Z405 u80 80),(R u103 (R u102 Z2058 102) 103),Z3618,(R (R (R Z5742 u63 63) u96 96) u127 127)⟩,⟨Z883,(R u45 Z2297 45),(R Z4051 u76 76),Z6536⟩,⟨Z1215,(R u49 Z2524 49),(R Z4527 u96 96),(R (R Z7444 u16 16) u80 80)⟩⟩,⟨⟨Z261,Z1820,Z3325,(R (R Z5182 u63 63) u127 127)⟩,⟨(R (R Z508 u76 76) u90 90),Z2156,Z3735,Z6004⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u45 Z2336 45),(R (R (R Z4117 u63 63) u76 76) u127 127),(R Z6730 u64 64)⟩,⟨(R Z1383 u28 28),(R u49 Z2589 49),(R (R Z4691 u63 63) u127 127),(R (R Z7481 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R u29 Z1509 29) 62),(R u56 Z2841 56),(R (R (R Z4837 u63 63) u90 90) u127 127)⟩,⟨Z332,Z1859,Z3458,(R (R (R Z5463 u63 63) u96 96) u127 127)⟩,⟨(R u45 (R u29 Z638 29) 45),Z2217,Z3861,(R (R Z6304 u16 16) u80 80)⟩,⟨Z1119,(R Z2457 u16 16),Z4232,(R (R Z7188 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2997 u90 90) u126 126),(R (R (R Z4965 u63 63) u76 76) u127 127)⟩,⟨Z357,(R u103 Z2010 103),Z3536,(R Z5610 u90 90)⟩,⟨Z767,Z2255,(R Z3998 u90 90),Z6368⟩,⟨Z1172,(R Z2487 u80 80),(R (R Z4419 u63 63) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1786 u39 39),(R u109 (R u93 Z3150 93) 109),Z5109⟩,⟨(R u65 Z441 65),(R u102 Z2069 102),Z3633,(R (R Z5782 u63 63) u127 127)⟩,⟨(R Z934 u90 90),(R u109 Z2313 109),(R Z4067 u76 76),Z6560⟩,⟨(R u84 Z1228 84),(R u49 Z2530 49),Z4563,(R (R Z7450 u16 16) u80 80)⟩⟩,⟨⟨(R u102 Z286 102),Z1824,Z3337,Z5229⟩,⟨Z518,Z2164,Z3758,Z6024⟩,⟨(R u84 Z1034 84),(R u109 Z2359 109),(R Z4138 u90 90),Z6758⟩,⟨(R u93 Z1484 93),(R u113 Z2613 113),(R (R Z4708 u63 63) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1553,(R u56 Z2853 56),(R (R Z4888 u63 63) u127 127)⟩,⟨(R u103 Z336 103),(R u102 Z1962 102),Z3488,Z5494⟩,⟨(R u109 (R u93 Z664 93) 109),Z2222,Z3875,(R (R Z6316 u16 16) u80 80)⟩,⟨Z1140,(R (R Z2461 u16 16) u64 64),(R Z4322 u91 91),(R (R Z7195 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z92 1),(R u49 (R u1 Z1675 1) 49),(R u124 (R u92 Z3082 92) 124),(R (R (R (R Z4990 u63 63) u76 76) u90 90) u127 127)⟩,⟨(R Z378 u16 16),(R u103 (R Z2025 u101 101) 103),Z3589,(R (R (R Z5642 u63 63) u90 90) u127 127)⟩,⟨(R Z774 u80 80),Z2270,Z4024,Z6444⟩,⟨Z1198,(R u113 Z2509 113),(R Z4447 u90 90),(R (R (R Z7422 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1791 u39 39),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z5126 u63 63) u90 90) u127 127)⟩,⟨Z465,(R u109 Z2115 109),Z3649,Z5964⟩,⟨(R Z960 u20 20),(R u109 Z2318 109),(R (R Z4074 u76 76) u91 91),Z6584⟩,⟨(R (R Z1251 u96 96) u120 120),(R u113 Z2555 113),Z4651,(R (R Z7455 u16 16) u80 80)⟩⟩,⟨⟨(R u102 Z291 102),Z1829,Z3357,(R (R (R Z5246 u63 63) u90 90) u127 127)⟩,⟨Z551,Z2179,Z3762,Z6088⟩,⟨(R u29 Z1044 29),Z2382,Z4152,(R (R (R Z6792 u16 16) u64 64) u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z2652 u20 20) u60 60),(R (R Z4740 u76 76) u96 96),(R Z7677 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u29 Z1564 29),(R u49 Z2902 49),(R Z4911 u76 76)⟩,⟨Z343,(R u102 Z1966 102),Z3496,(R (R (R Z5531 u63 63) u91 91) u127 127)⟩,⟨(R Z718 u80 80),Z2237,Z3879,(R (R Z6324 u16 16) u80 80)⟩,⟨Z1145,Z2472,Z4346,(R (R (R Z7201 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u1 Z102 1),(R u113 (R u65 Z1701 65) 113),(R u124 (R u92 Z3091 92) 124),(R Z5014 u76 76)⟩,⟨Z389,Z2048,Z3614,(R (R (R Z5697 u63 63) u91 91) u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2279,(R (R Z4046 u63 63) u127 127),Z6468⟩,⟨(R u56 Z1205 56),(R u113 Z2516 113),(R Z4490 u91 91),(R (R Z7429 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z195 1),(R u103 Z1809 103),Z3318,Z5151⟩,⟨Z478,Z2136,Z3710,Z5984⟩,⟨(R u84 Z1018 84),(R u45 Z2330 45),(R Z4095 u76 76),Z6616⟩,⟨(R Z1328 u28 28),(R u49 Z2578 49),(R (R Z4670 u63 63) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z300,Z1833,Z3394,(R (R Z5297 u63 63) u127 127)⟩,⟨(R Z564 u91 91),Z2184,Z3793,Z6136⟩,⟨(R u93 Z1082 93),(R u109 Z2409 109),(R (R Z4188 u63 63) u127 127),(R (R Z6936 u16 16) u80 80)⟩,⟨(R u29 Z1501 29),(R u62 (R u56 Z2749 56) 62),Z4761,(R u29 Z1501 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12844 ok12844)
