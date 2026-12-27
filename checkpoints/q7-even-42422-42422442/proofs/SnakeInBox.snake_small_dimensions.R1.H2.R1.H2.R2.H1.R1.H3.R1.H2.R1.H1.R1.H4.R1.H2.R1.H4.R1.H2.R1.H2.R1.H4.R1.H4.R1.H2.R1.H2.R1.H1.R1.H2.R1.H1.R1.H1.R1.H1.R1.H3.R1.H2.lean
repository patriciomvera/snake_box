import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33390 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391773) (lf 8707908145663846449220) (lf 155655)) (node (lf 972861642219094152) (lf 8264952072126085890064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 123156577386536) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 91268994875406) (lf 6376054863) (lf 6376054863))) (node (node (lf 92918464454791) (lf 3375445) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218610196615) (lf 9297969744653746339864) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852101) (lf 131953073193006) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 101165136543766) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 1134996725959720976) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304812884133) (lf 7896017197248293535772) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704933395) (lf 15033172046) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 134154378182736) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 589891) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 8264961087021922041886) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 129755526299716) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 9076843028238220197958) (lf 2483101701)) (node (lf 990895282651824268) (lf 117657408552976) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 7969930266636251168782) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 57727112241189) (lf 10201186328) (lf 57727112241189) (lf 57727112241189)) (node (lf 1925323) (lf 7896161325630509187124) (lf 1925323) (lf 1925323)) (node (lf 62129453998121) (lf 91270471270436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724190736521) (lf 810737553593761820) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384971431) (lf 954848888547295260) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726246480931749908) (lf 131956428636256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 108862657576996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546408279848181778) (lf 16912449603) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 100617327796375) (lf 116558836432926) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 7969876220142187741192) (lf 5973385241) (lf 5973385241)) (node (lf 1693417238545760312) (lf 135253889826896) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 9076843038133824847960) (lf 13221798021)) (node (lf 417827) (lf 7822131139562495524888) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 9298122878036193493036) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 6789140490831622602772) (lf 1892515) (lf 1892515))) (node (node (lf 10537246859) (lf 3457393) (lf 10537246859) (lf 10537246859)) (node (lf 128104447402121) (lf 6641539521041959993372) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298791108) (lf 1080963973643878454) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 62129722712109) (lf 1605700) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 945853788350218387) (lf 10603749406) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12282388627) (lf 9298239962830412316700) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 82472499068936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 114360350015526) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118208171532423) (lf 6641530507245635469328) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 8855220874082240544808) (lf 31339638497305) (lf 31339638497305)) (node (lf 761939) (lf 9076734907762302648328) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 7969876246530466807864) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 95662746697774) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 9002947938064399990804) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452171) (lf 92369446043676) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434569) (lf 1008923970718318664) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484269) (lf 108864805060676) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516071190675) (lf 11678277678) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 6641611579735509680158) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653084887) (lf 6125057697579801018376) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041812513849524) (lf 8707836071577133973542) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48932092846089) (lf 9297915697060171284496) (lf 48932092846089) (lf 48932092846089)) (node (lf 499755) (lf 1008898681950765096) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 134149814779916) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 9076843020541638803512) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 8560226107782356140102) (lf 1204357)) (node (lf 972878684850651272) (lf 100065222246416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548461) (lf 6715398563727063498796) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 114358739402766) (lf 15101321375) (lf 15101321375))) (node (node (lf 92919001325701) (lf 3539285) (lf 92919001325701) (lf 92919001325701)) (node (lf 127004935774343) (lf 9297978751853001097240) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166948361) (lf 100067638165556) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 134150485868566) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 9664225296) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062944631225090188) (lf 98966515908636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 134154915053656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309060) (lf 131948912164931) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 954849988058873886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 127552476479496) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 114362497499206) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 9002983999846767853648) (lf 4630618117)) (node (lf 1288081174635470862) (lf 138548129792016) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292335) (lf 1080958476085690412) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 9002947934765865107470) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 31338833158153) (lf 9298113859841822457880) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027415693) (lf 8265105214304626065460) (lf 14027415693) (lf 14027415693)) (node (lf 1080992019110461608) (lf 114360215797796) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 79724123619464) (lf 954848888547205148) (lf 79724123619464) (lf 79724123619464)) (node (lf 855780147877691534) (lf 10469621788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 76974940848136) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 134151425392676) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834835) (lf 6641512492847125954576) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 9298167906335885885470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 9076680864566774104072) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585662906428) (lf 134154915053656) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 9076897090125446414440) (lf 1543577607)) (node (lf 1466531) (lf 9297870665461944008728) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9298239971626505338924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940485) (lf 3391859) (lf 9731940485) (lf 9731940485)) (node (lf 128105521160329) (lf 7895918118056491204636) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970471896088716) (lf 8855401025763917086774) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429788191944845590572) (lf 1900648) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465171) (lf 1134999473396146216) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 756691603649003550) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 135251071254566) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 8855139796094808195088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 810740297138339880) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154291384394) (lf 8707908112678497615880) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3293443) (lf 8560181064089500958776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 6715398552731947221016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 963865983540903982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 9003056024455457079316) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789794827) (lf 3441021) (lf 43432789794827) (lf 43432789794827)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 15033172040) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856897103) (lf 129755526299716) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 7969732104954111623176) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896983) (lf 107764488110136) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330573028832560971784) (lf 9297933711458680799248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1414164371881738282) (lf 1080956277062484008) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843421) (lf 82472901722126) (lf 1843421) (lf 1843421)) (node (lf 3490065) (lf 8560181070686570725444) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 9076734941847163109446) (lf 1335431)) (node (lf 1279072875734867988) (lf 1134986279256653840) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12685058205) (lf 7895990184446622285868) (lf 12685058205) (lf 12685058205)) (node (lf 53332555800657) (lf 130851414065166) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 756683911430455428) (lf 3539287) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 963853888912949272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 1080962874132201524) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8560172038198548529174) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 819738698689306648) (lf 44531361898505) (lf 44531361898505)) (node (lf 1433647) (lf 8264961085922410414108) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 91270471270436) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 30238650343447) (lf 1135023662652096579) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 10603790366) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 135249057988616) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852597337) (lf 130855172161606) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 9003056057440805912656) (lf 10000343173)) (node (lf 104464276177038) (lf 6715317487938654404632) (lf 104464276177038) (lf 104464276177038)) (node (lf 1548473) (lf 1008900880974069804) (lf 1548473) (lf 1548473)) (node (lf 1892581) (lf 82473304375316) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (node (lf 89464347826474012186542088) (lf 117657945423896) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14832771269) (lf 9298167918430513791028) (lf 14832771269) (lf 14832771269)) (node (lf 7449976939) (lf 101166210285606) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 1134992876326379548) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 9298113862040845713436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771141) (lf 81372987424776) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 8560262117887677497380) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171548823) (lf 7822104113566684741648) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 138549069316126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 8707754990291166740488) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139544861982818492) (lf 134155988795496) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 2617368583) (lf 2617368583)) (node (lf 55528894341157) (lf 7822176175558769311768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 7822230230848925761582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 7969822183543728963604) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560118005452542083208) (lf 6420223628153316507676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028331806735) (lf 131953610063926) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 2015350) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 954857684640227372) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 9297915704756752678942) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 107761266884616) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 7674728331454972461094) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 711647910793822224) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 9297969753449839362088) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 78074720927756) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 8781587028970692018232) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 7895990173451506008088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 11677581358) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1228822) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068316684945203691532) (lf 7822203199355556839452) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192721) (lf 1080980466318344270) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 127556637229126) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 1008913531129298998) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 810734799177547806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 91268592222216) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 7822203192758487072784) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 8855392010868080934952) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 107761669537806) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 7969930296323065118788) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 9076770970644182138950) (lf 1597579)) (node (lf 103364630315148) (lf 1134986279256702992) (lf 103364630315148) (lf 103364630315148)) (node (lf 16980091037) (lf 810742496161595436) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 7674728318260832927758) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 954846689524039704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877768) (lf 963869282075787316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584161895) (lf 8560262110191096102934) (lf 7584161895) (lf 7584161895))) (node (node (lf 10035389073414974177288) (lf 1134990677303123992) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11142328842320922066958) (lf 954848888547246108) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762974726248130400632900) (lf 123159664394326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 8707610890496253411364) (lf 16175194345) (lf 16175194345))) (node (node (lf 30238650327047) (lf 15033172035) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505339063) (lf 1080950779504345118) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 7969822176946659196936) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862825560) (lf 127557308317776) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 9076897076931306881104) (lf 11074117765)) (node (lf 999903581552427150) (lf 9297861658262689251352) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 614467) (lf 7896161321232462676012) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 114359142055956) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720907) (lf 3342703) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906513037) (lf 963870381587365942) (lf 15906513037) (lf 15906513037)) (node (lf 16040943787) (lf 118758396592166) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 86866250981406) (lf 14161191059) (lf 14161191059)) (node (lf 7717937171) (lf 9298122869240100470812) (lf 7717937171) (lf 7717937171)) (node (lf 121510330671253) (lf 8559955857719852957704) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 9003056033251550101540) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 83572547584016) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 6641611585233067819048) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647448) (lf 8560226073697495678984) (lf 119311374647448) (lf 119311374647448)) (node (lf 1974497) (lf 134156391448686) (lf 1974497) (lf 1974497)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 6420241640352802766872) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 7822239238048180518958) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 8560181044298291658772) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485291) (lf 7822176177757792567324) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929432590) (lf 639048) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177901) (lf 118759604551736) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004465157) (lf 11544059948) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 8264916051025648255006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 127552476479496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664330421) (lf 8707800042780114944038) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48929945346057) (lf 9297870661063897497616) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973658265) (lf 8264961092519480180776) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810525) (lf 114358605185036) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 8781623057767711047736) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 810731500642664472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 8265105211006091182126) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 118757322850326) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 79169669586960) (lf 96217938927759) (lf 96217938927759)) (node (lf 11068532865973856010252) (lf 95667980976156) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16174948497) (lf 1080981565829988430) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317913796782) (lf 118761215164496) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 8264952079822667284510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 8560036922513145774088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805189939383) (lf 108864805060676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119307280490633) (lf 95667175669776) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 8855401018067335692328) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 130851414065166) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 9002947964452679057476) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 8781695121958818873412) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 9297969740255699828752) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107757) (lf 9298239969427482083368) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 101164599672846) (lf 6376054815) (lf 6376054815))) (node (node (lf 92919001325703) (lf 3391829) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005338443943) (lf 98966247473176) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 138550143057966) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 108861718052886) (lf 16577798375) (lf 16577798375))) (node (node (lf 783705509597364358) (lf 1134986279256612880) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 102158438002440724053245970) (lf 16107044942) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 127557845188696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309074) (lf 1597512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 8855256897381701435422) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 108860778528776) (lf 1777753) (lf 1777753)) (node (lf 135805122822326) (lf 130855037943876) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 8560262142076933308496) (lf 4630585349)) (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 98967589650476) (lf 1564855) (lf 1564855)) (node (lf 15101321425) (lf 8560226076996030562318) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 31338833174537) (lf 7896161310237346398232) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663115) (lf 8265096207105371308084) (lf 1663115) (lf 1663115)) (node (lf 7047028777) (lf 1343524) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059469) (lf 89620667236380) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971407) (lf 963856087936253980) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400518164) (lf 138553498501216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175177937) (lf 118758262374436) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517546404981246148614) (lf 5829855753602429288464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 8855401012569777553438) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288969) (lf 8560172030501967134728) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 127557845188696) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 9076870059731589120088) (lf 7231862348606289805445)) (node (lf 1351843) (lf 7895918115857467949080) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 117659287601196) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 101165002326036) (lf 1990891) (lf 1990891))) (node (node (lf 11610988683) (lf 3482023) (lf 11610988683) (lf 11610988683)) (node (lf 101716168319113) (lf 711654507863588892) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280788394124) (lf 12214452278) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 62129722662957) (lf 1622086) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 131951865233436) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 7305586267904576503816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566549) (lf 118758396592166) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782210711) (lf 6715317483540607893520) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 9297942731852075089960) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 8560262102494514708488) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 9076680890955053170744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499013) (lf 8855211858086892765208) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200121538) (lf 963865983540854830) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443613413) (lf 8560262109091584475156) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 15772016811) (lf 6420241642551826022428) (lf 15772016811) (lf 15772016811)) (node (lf 44535523123217) (lf 1080981565829988424) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167084) (lf 114362363281476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108257235091) (lf 954862082686738484) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 783713201413275678) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 90169080578056) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 8707908129171172032550) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573028832560988180) (lf 92368640737296) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516147) (lf 1134999473396187176) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 135249326424076) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 9076897063737167347768) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8707800060372300988486) (lf 1335429)) (node (lf 1286173) (lf 79170072281104) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 783720897994670124) (lf 1548445) (lf 1548445)) (node (lf 14967038111) (lf 118756785979406) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059360903) (lf 100065759117336) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 98961281581108) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 135249997512726) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 734172511369134104) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 819740899323330588) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 9298167936022699835476) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488510992464) (lf 130857453863016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 138546787237955) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 963857187447832606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 129751499767816) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815065) (lf 118760544075846) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 9076770976141740277840) (lf 4630683653)) (node (lf 10551960982613777367054) (lf 5829873772398985314328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292319) (lf 1135001672419442732) (lf 12819292319) (lf 12819292319)) (node (lf 15101272273) (lf 8560262105793049591822) (lf 15101272273) (lf 15101272273))) (node (node (lf 15944059559947) (lf 3539297) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999397) (lf 116558433779736) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463941) (lf 8855401024664405458996) (lf 15906463941) (lf 15906463941)) (node (lf 128108541542568) (lf 127554355527716) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114358941237388) (lf 1008895937198424092) (lf 114358941237388) (lf 114358941237388)) (node (lf 1071961176664260774) (lf 7896161312436369653788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 8707493781512778776584) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 7969822192339821985828) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879251) (lf 6715299469142098378768) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 7674737322161552801800) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436585126035516) (lf 135254426697816) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 131952938975276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 7231952420594004721684) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (node (lf 828755251310133384) (lf 8855148809891132719132) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472298741900) (lf 117659958689846) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16175177963) (lf 1933420) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190509587) (lf 11274616867) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 7895963155152276619294) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 91268592222216) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329300565) (lf 7305739406784581795878) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7896026205551489900690) (lf 85771570872336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974313) (lf 7822230227550390878248) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 9003056017858387312648) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 7969930289725995352120) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113757855906) (lf 783709902878392344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 1008901980485697582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 9003083046053221351444) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 3473789) (lf 43432789794823) (lf 43432789794823)) (node (lf 24741897609229) (lf 6715398554930970476572) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 16107044936) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897071) (lf 134153572876356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321931657349) (lf 12080930868) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 8855220868584682405918) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 8560027915313891016712) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 108863999754296) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 94567664025616) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 11274928168) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 7674521152677973508110) (lf 15101304989) (lf 15101304989)) (node (lf 3522833) (lf 8707755023276515573828) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 8560262136579375169606) (lf 1597575)) (node (lf 1279072875734867980) (lf 9664266256) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 16980091061) (lf 8855220876281263800364) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 134149948997646) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 756688309476966532) (lf 3211609) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8486322024707362447522) (lf 1008889885857742872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745161) (lf 1135006070465953844) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 8560181045397803286550) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 83567716098072) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049777679) (lf 9297978754052024352796) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 138552693194836) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792527921232) (lf 6789149506826970382372) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 47830836387863) (lf 14227767331) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 954849988058923038) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 7231952413996934955016) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 134153707094086) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3506477) (lf 9076843033735778336848) (lf 11074084997)) (node (lf 122056462221454) (lf 702645109585575960) (lf 122056462221454) (lf 122056462221454)) (node (lf 12752224440) (lf 1080958476085739564) (lf 12752224440) (lf 12752224440)) (node (lf 1925349) (lf 1212436) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3342691) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940896786378440712) (lf 8855446045267516456984) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906513093) (lf 123157382692916) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 107763280150566) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 116558702215196) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 81372987424776) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 8707836070477622345764) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 7895891089861657165840) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 774711499716657192) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 9002902895471056437256) (lf 123709622493337) (lf 123709622493337)) (node (lf 16980517089) (lf 135255500439656) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 2617434119) (lf 3440955) (lf 2617434119) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 7895963151853741735960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8560117993903508357140) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537246853) (lf 3375481) (lf 10537246853) (lf 10537246853)) (node (lf 1044936279962468488) (lf 6641584557038233780252) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197523471) (lf 138550679928886) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726061) (lf 107764488110136) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 1080958476085649452) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 92369580261406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 108860778528776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706483601589) (lf 8560181054193896308774) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1253401) (lf 711647911196475408) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 98967321215016) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 9002947957855609290808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 8264925054926368129048) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 7896161322331974303790) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 107762206408726) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 774698303698001936) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068532865973856059428) (lf 7895990175650529263644) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12396644407632502259728) (lf 1135023662652096590) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507192058031) (lf 129755660517446) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 1135007169977540662) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 810734799580200990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 6789149491433807593480) (lf 122609976533143) (lf 122609976533143)) (node (lf 65427854778423) (lf 130854232637496) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 119307280507017) (lf 7895990169053459496976) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 9298113868637915480104) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 108861181181966) (lf 2072797) (lf 2072797)) (node (lf 3375385) (lf 8560226106682844512324) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 8707908146763358076998) (lf 1335443)) (node (lf 120956816359564) (lf 9664315408) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 7674737325460087685134) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 1384489) (lf 963853888912998424) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 1008905279020580916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584161893) (lf 8707836062781040951318) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080250851340) (lf 10200834072) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11142328850567594852366) (lf 1080949679992668188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762089264516544363790356) (lf 9298239994716249522262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 8781397866791225835556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47830836371463) (lf 1135039055815114819) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107859607) (lf 1134993975838097438) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 8560117987306438590472) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825528) (lf 129756331606096) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 8707908156658962727000) (lf 13221601413)) (node (lf 303139) (lf 85772107743256) (lf 303139) (lf 303139)) (node (lf 680003) (lf 116559775957036) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 118757188632596) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 3375473) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402149) (lf 138548666662936) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611397) (lf 12214403126) (lf 15906611397) (lf 15906611397)) (node (lf 1071986469458493610) (lf 127554489745446) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 1134993975838007326) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 117658213859356) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 8707529810309797806088) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 101166210285606) (lf 8389566579) (lf 8389566579))) (node (node (lf 118208171532435) (lf 6198808649475800924176) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772715033) (lf 783718698971414568) (lf 31339772715033) (lf 31339772715033)) (node (lf 123159866687640) (lf 8707800026287440527368) (lf 123159866687640) (lf 123159866687640)) (node (lf 16913400032) (lf 135255903092846) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 774702703623634968) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834057990151) (lf 8264961095818015064110) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 9002902902068126203924) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 11745468587) (lf 7895963154052764991516) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 1008922871206674504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484325) (lf 127555697705016) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 1008913530592428078) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 8855211861385427648542) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 129751499767816) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 9002947947960004640806) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759285257) (lf 86871082516496) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 8855256902879259574312) (lf 12416524441) (lf 12416524441)) (node (lf 6510321749) (lf 129751768203276) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 9002983986652628320312) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 7822230218754297856024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 8855401021365870575662) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 130851950936086) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 79170072240144) (lf 96217938911371) (lf 96217938911371)) (node (lf 95119232770189) (lf 810733699665920028) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430928) (lf 1135024762163740750) (lf 131956429430928) (lf 131956429430928)) (node (lf 131957436268718) (lf 127557308317776) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117110136348821) (lf 5235081283) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 9297969747952281223198) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 8707610875103090622472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928259798) (lf 114362363281476) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007061) (lf 810727102596153360) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 117659019165736) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 135249460641806) (lf 6510338135) (lf 6510338135)) (node (lf 3490073) (lf 9076734940747651481668) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 9076843027138708570180) (lf 1106053)) (node (lf 7969822186296669536392) (lf 98965710602256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107741) (lf 131952670539816) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 107761669537806) (lf 6375989279) (lf 6375989279))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 100616656707719) (lf 7822239225953552613400) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 7896026217641687826484) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 114359276273686) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206245908618) (lf 9663963152) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 846771849111306380) (lf 8855247889082935050268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 16912449614) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 129756868477016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 116553870327875) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 114358336749576) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 134153572876356) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 8707836094666878156880) (lf 1409392645)) (node (lf 1288081172555022350) (lf 9298239956233342550032) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564847) (lf 100067101294636) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 8707800029585975410702) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 57728185999399) (lf 8265096191712208519192) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 9298113875234985246772) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 101166076067876) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114908697059465) (lf 85766739353628) (lf 114908697059465) (lf 114908697059465)) (node (lf 131404458746023) (lf 1080949679992717340) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307530437) (lf 138554572243056) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175145169) (lf 127554355527716) (lf 16175145169) (lf 16175145169))) (node (node (lf 84023517546408279848181766) (lf 6198790635077291409424) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 9298122870339612098590) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 8707745983091911983112) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711436585663037532) (lf 129756868477016) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1105927) (lf 3522869) (lf 9076897081329353392216) (lf 1105927)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 11953868501719538221060) (lf 9298167914032467279916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925283) (lf 118757188632596) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720901) (lf 3506545) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160357) (lf 711654508266242076) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062963874826322060) (lf 116560447045686) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 68727060930605) (lf 1704016) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944596496403) (lf 1008913530189774888) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308920467) (lf 138548935098396) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 8559964864919107715080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 127554489745446) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145159) (lf 702640711539064848) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 95668786282536) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 8707836055084459556872) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 7674737348549831868472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661100425350) (lf 11677532206) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676933) (lf 8707836061681529323540) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (node (lf 15771984011) (lf 6641602571436743295004) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192783) (lf 14362001480) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 118760409858116) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 1080962874132160564) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 7822203200455068467230) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 6789140484234552836104) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041811574325428) (lf 9003056034351061729318) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84628054252196339615170568) (lf 6420241635954756255760) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516139) (lf 11274879016) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 8707836057283482812428) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 7674737355146901635140) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 8781587036667273412678) (lf 1138823)) (node (lf 1279055281468375052) (lf 954842291477479440) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 2072765) (lf 783720898397323308) (lf 2072765) (lf 2072765)) (node (lf 123160269340830) (lf 127552879132686) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 83568118792216) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 954862082686779444) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 7674674279463350894614) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 702645109250031640) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 7822239228152575868956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 134155988795496) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 17044108140563) (lf 639043) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104703966975552176150) (lf 1080950779504295966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 130851011411976) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986815033) (lf 127556637229126) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 8707908152260916215888) (lf 4630814725)) (node (lf 105014031999119) (lf 6420169582758764707864) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 11543314476) (lf 12819226783) (lf 12819226783)) (node (lf 1013431976714764496) (lf 8707836058382994440206) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 24740152582155) (lf 3162467) (lf 24740152582155) (lf 24740152582155)) (node (lf 57727112224777) (lf 8265105198911463276568) (lf 57727112224777) (lf 57727112224777)) (node (lf 13624713357) (lf 9298122882434240004148) (lf 13624713357) (lf 13624713357)) (node (lf 131957033582760) (lf 134151425392676) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 114358941237384) (lf 1080949679992627228) (lf 114358941237384) (lf 114358941237384)) (node (lf 1071952929991475342) (lf 8265096193911231774748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319253) (lf 78074452492296) (lf 134704470319253) (lf 134704470319253)) (node (lf 13651122103080490516530) (lf 8560118002699601379364) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 87421443301511) (lf 684626313029550096) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 9298239963929923944478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088509751603462204) (lf 129757942218856) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 4764803079) (lf 4764803079)) (node (lf 29140078370853) (lf 6641584554839210524696) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369674949) (lf 138550008840236) (lf 15369674949) (lf 15369674949)) (node (lf 7315726437) (lf 7305739396888977145876) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537279629) (lf 3277173) (lf 10537279629) (lf 10537279629)) (node (lf 1044936279962468516) (lf 9297870667660967264284) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806791) (lf 9298167919530025418806) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873069) (lf 1949806) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801122323) (lf 11275624488) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864357) (lf 8264898036627138740254) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 1114120) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 7674674288259443916838) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026202252887867526) (lf 6420178585559972954128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 8264952085320225423400) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 9076842994153359736840) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 8560226100085774745656) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 783709903281045528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 1080959575597367342) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 90170020102166) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3506557) (lf 43433863667727) (lf 43433863667727)) (node (lf 59926403964941) (lf 783712101901647900) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 16912449608) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856700463) (lf 114362497499206) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 12080144436) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 9297942726354516951070) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 8707601867903835865096) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 114361557975096) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 6715398548333900709904) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 7896161319033439420456) (lf 1548467) (lf 1548467)) (node (lf 1810645) (lf 1163278) (lf 1810645) (lf 1810645)) (node (lf 3277077) (lf 9002902928456405270596) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 8781623065464292442182) (lf 1204363)) (node (lf 10478164998020038557708) (lf 954842291477528592) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12684992669) (lf 95669054717996) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 135249460641806) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 756688309946753158) (lf 3359067) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486285992611741450374) (lf 1080947480969412632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135754527527676485877828) (lf 12080185396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 8560226081394077073430) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1224988445433233416) (lf 83568118751256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142112669538808283150) (lf 100066027552796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610133) (lf 8855446079352376918102) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 7969741127546529169444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 14227767363) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 963857187447881758) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 7305739390291907379208) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852466233) (lf 135253218738246) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 9003074071839315427408) (lf 13221568645)) (node (lf 122058542669974) (lf 702645109988229144) (lf 122058542669974) (lf 122058542669974)) (node (lf 565315) (lf 1135001672419491884) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 101165002326036) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888517) (lf 3195245) (lf 24740957888517) (lf 24740957888517)) (node (lf 10920940896786378424328) (lf 9298167903037351002136) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14027366541) (lf 131953475846196) (lf 14027366541) (lf 14027366541)) (node (lf 15906726091) (lf 108862791794726) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8265105201110486532124) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 7305577260705321746440) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 8707908128071660404772) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 8855121781696298680336) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813353) (lf 8264916056523206393896) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687700) (lf 9076689871766028861448) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072817) (lf 130857722298476) (lf 2072817) (lf 2072817)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 4765048839) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 8264898033328603856920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 98967723868206) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 9002839851673342902292) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988677) (lf 3408249) (lf 11610988677) (lf 11610988677)) (node (lf 1044936279962452104) (lf 756690504137375772) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100948774286038799349235726) (lf 131948912164936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177957) (lf 108863999754296) (lf 16175177957) (lf 16175177957))) (node (node (lf 29138736029701) (lf 1135001672419401772) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593337380) (lf 774706002158518302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 114358336749576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 7969930279830390702118) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13745439023113) (lf 7822131135164449013776) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622761) (lf 819747495990444072) (lf 12416622761) (lf 12416622761)) (node (lf 1728715) (lf 1146892) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 9076734934150581715000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724216359) (lf 9297942723055982067736) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 8855392014166615818286) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 108861718052886) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365063) (lf 810737552788455440) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532857727317475340) (lf 8855220867485170778140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16175079633) (lf 14227767374) (lf 16175079633) (lf 16175079633)) (node (lf 131957436268774) (lf 130855172161606) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136316053) (lf 12214255651) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 7822230222052832739358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 7674593206973476683784) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 134152767569976) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119309428007063) (lf 8264925050528321617936) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 116559507521576) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 114358739402766) (lf 1810589) (lf 1810589)) (node (lf 3408153) (lf 8707800059272789360708) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 8781695123058330501190) (lf 7158066364012550996100)) (node (lf 120958896808084) (lf 9298113855443775946768) (lf 120958896808084) (lf 120958896808084)) (node (lf 4228309039) (lf 7896017206044386557996) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 7969885230639977381902) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 31338833174565) (lf 1080947480969461784) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 1080962874132250676) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 9076770944255903072278) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225023080250851336) (lf 10939990040) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11142328850567594819598) (lf 1134992876326420508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400632852) (lf 131955757547606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194321) (lf 9002758795676143108132) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 10603839518) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 7305793433487435923464) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693418338862694456) (lf 130855843250256) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 8781695132953935151192) (lf 11074183301)) (node (lf 319523) (lf 6420178589958019465240) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8265105209906579554348) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 130851816718356) (lf 1990887) (lf 1990887))) (node (node (lf 9731940491) (lf 3408241) (lf 9731940491) (lf 9731940491)) (node (lf 101716168335497) (lf 6198817663272125448220) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832672909) (lf 954863182198456374) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 130853024677926) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 10603487262) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9298167905236374257692) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 9002677715489687502856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679253) (lf 107763280150566) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782145171) (lf 6346382602065745772560) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 7822203205952626606120) (lf 3825655849) (lf 3825655849)) (node (lf 123159866671256) (lf 8781587002582412951560) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162371) (lf 7305793459875714990136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 7822194189957278826520) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 9297978763947629002798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 8560226080294565445652) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204107) (lf 3539321) (lf 17043571204107) (lf 17043571204107)) (node (lf 11611234443) (lf 8264898035527627112476) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 1135023662652096584) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 130854232637496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840614172431630340) (lf 1135002774548742190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 9297933719155262193694) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 134149546344456) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980628) (lf 9076734924254977064998) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945329673) (lf 756683907470262288) (lf 48929945329673) (lf 48929945329673)) (node (lf 833265998702641304) (lf 100066832859176) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402717) (lf 107761535320076) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 9076770962947600744504) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869319544422404) (lf 3178833) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 7896017195049270280216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 117659421818926) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 135249997512726) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 954842291477438480) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739125925) (lf 810733700068573212) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 14362001486) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 129756331606096) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283269) (lf 116553870278723) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 98966650126366) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 9002758780282980319240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259766) (lf 118760409858116) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007049) (lf 810727102998806544) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 8855446054063609479208) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 90169483231246) (lf 6510338127) (lf 6510338127)) (node (lf 3522841) (lf 8560262135479863541828) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 7969930297422576746566) (lf 1138821)) (node (lf 972878684850667656) (lf 9297978747454954586128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548469) (lf 138549740404776) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 108861181181966) (lf 15101321431) (lf 15101321431))) (node (node (lf 92918464454789) (lf 3473749) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875314855) (lf 8264961083723387158552) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 118757322850326) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908614) (lf 10939924496) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1062952877763674276) (lf 9297969746852769595420) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309199059) (lf 9298122900026426048596) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 130856380121176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 117653516173347) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 86866653675550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 118756383326216) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913369) (lf 135253084520516) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 8781623070961850581072) (lf 2483134469)) (node (lf 1288081174635470870) (lf 131951059927056) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564831) (lf 94563235069996) (lf 1564831) (lf 1564831)) (node (lf 15101305049) (lf 8781587005880947834894) (lf 15101305049) (lf 15101305049))) (node (node (lf 909820592747806859) (lf 3490145) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 57727112241161) (lf 8855392002071987912728) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027415749) (lf 116560312827956) (lf 14027415749) (lf 14027415749)) (node (lf 131957033582820) (lf 108862657576996) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 114908697043081) (lf 85767142006812) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384938639) (lf 1134992876326469660) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 76974940848136) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587536) (lf 130852890460196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87421443301523) (lf 6420151563962208682000) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 117658348077086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 9002893888271801679880) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585663037500) (lf 130856380121176) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 9003074085033454960744) (lf 1006706695)) (node (lf 1400995) (lf 8855148807692109463576) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 123156845821996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 127553281785876) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3539313) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447385737) (lf 7822131141761518780444) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298791052) (lf 8265105215404137693238) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13429788193594314408036) (lf 1769560) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 29138736029715) (lf 1134999476013858856) (lf 29138736029715) (lf 29138736029715)) (node (lf 8929043885775664726162) (lf 6641584558137745408030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834291348) (lf 8707538817509052563464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564533) (lf 134151559610406) (lf 7852564533) (lf 7852564533))) (node (node (lf 6715326495144419672198) (lf 702640711941718032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 810740296735686696) (lf 3825541145) (lf 3825541145)) (node (lf 680011) (lf 9076770936559321677832) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 7969885253729721565240) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 6641611576436974796824) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457193447558) (lf 954858784151945262) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676901) (lf 9002983966861419020308) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 3416479) (lf 25840603750411) (lf 25840603750411)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412305) (lf 1080987063388209224) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856929871) (lf 127556503011396) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670547) (lf 1135006070465912884) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 7895990176750040891422) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 7305649318299359805448) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 9076870032243798425638) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 774698305577123856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417835) (lf 1008898681950814248) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 81373390077966) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 7969885260326791331908) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 9002947965552190685254) (lf 1204359)) (node (lf 1279072873654419468) (lf 1080943082922901520) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12685058221) (lf 7822203208151649861676) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 129751902421006) (lf 1843297) (lf 1843297))) (node (node (lf 684626317392527492) (lf 3490135) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427527) (lf 954846689523990552) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852041) (lf 963869282075738164) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 7305793441184017317910) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 711652308504789016) (lf 44531361898509) (lf 44531361898509)) (node (lf 1062952877763625100) (lf 7896026204447548293148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929188018558074372242) (lf 9298239993616737894484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 135255768875116) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 17044108140551) (lf 1080980466318344259) (lf 17044108140551) (lf 17044108140551)) (node (lf 93696104730989123407757334) (lf 1134993975838048286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 134149546344456) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 129755660517446) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 9463472261) (lf 3440941) (lf 8781695128555888640080) (lf 9463472261)) (node (lf 122606218043535) (lf 6641530511643681980440) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 963864884029276204) (lf 1564857) (lf 1564857)) (node (lf 106994141370981130044981282) (lf 9002983963562884136974) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3195235) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999369) (lf 8855401009271242670104) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463885) (lf 117659824472116) (lf 15906463885) (lf 15906463885)) (node (lf 131957033566376) (lf 1359910) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 114358941221000) (lf 1134996726765027356) (lf 114358941221000) (lf 114358941221000)) (node (lf 1071961176664260750) (lf 8855392004271011168284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 78074452492296) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 9002839860469435924516) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 684626313432203280) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 131951999451166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 8560181037701221892104) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980549869) (lf 130857453863016) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 1543626759) (lf 1543626759)) (node (lf 29140078338053) (lf 756688305114120216) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295801989) (lf 6715425586424339398702) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 7674674278363839266836) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611021453) (lf 3162487) (lf 11611021453) (lf 11611021453)) (node (lf 1044928033423917192) (lf 86871887822876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523106831) (lf 123157516910646) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484331) (lf 1998964) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944596496389) (lf 94562832375852) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325255864341) (lf 8855193846986918133790) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 101164197019656) (lf 65426915254295) (lf 65426915254295)) (node (lf 112434676543674628493180980) (lf 8560118003799113007142) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7896026205551489900678) (lf 6641539514444890226704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639145) (lf 8855247895680004816936) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 9003074032256896827400) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 8707800052675719594040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271621) (lf 3408201) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412526037914533249156) (lf 7822203197156533583896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 1135002771931119662) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 91269531746326) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81605370723237347941498886) (lf 3539325) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 783712102304301084) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843385361) (lf 963886874261880910) (lf 62127843385361) (lf 62127843385361)) (node (lf 110620845065368920025317422) (lf 118760544075846) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525703317) (lf 100060793061411) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 95668115193886) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 9002749773083725561864) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986798647) (lf 118759604551736) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507029) (lf 783705504831881232) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548459) (lf 8265096200508301541416) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 101164599672846) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 9076689904751377694788) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 9002983994349209714758) (lf 1335435)) (node (lf 103914386137229) (lf 1080943082922950672) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 810742495758942252) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 7674674275065304383502) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 756688309946753156) (lf 3391835) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8486322021408760414342) (lf 10201137176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 954862082686828596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 8707800033984021921814) (lf 1908841) (lf 1908841))) (node (node (lf 10035389073414974177288) (lf 954846689523949592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11142328850567594852390) (lf 85767142047772) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 9298167937122211463254) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 8560036937906308562980) (lf 16175194349) (lf 16175194349))) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015777091751) (lf 1008893184392675358) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 7674674271766769500168) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 118761215164496) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 9076870055333542608976) (lf 10000375941)) (node (lf 122058542669966) (lf 8264843990133075312664) (lf 122058542669966) (lf 122058542669966)) (node (lf 581699) (lf 11543363628) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 108861583835156) (lf 1876163) (lf 1876163))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832771213) (lf 138550545711156) (lf 14832771213) (lf 14832771213)) (node (lf 15906726059) (lf 114360350015526) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (node (lf 7717969971) (lf 8855401011470265925660) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206597) (lf 7674512142180183867400) (lf 134705007206597) (lf 134705007206597)) (node (lf 1108019665060905138) (lf 8781695104366632828964) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118209782161559) (lf 9297843639466133225488) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 94569274638376) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638552) (lf 7969930263337716285448) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2072801) (lf 134156257230956) (lf 2072801) (lf 2072801)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 92369177608216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 43435608825863) (lf 819750794525327406) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564517) (lf 7674737328758622568468) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119757) (lf 3424633) (lf 11611119757) (lf 11611119757)) (node (lf 1400875) (lf 756690504540028956) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 138546787237960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 114361557975096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 11543085091) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 7895981169550786134046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 118756383326216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 8560226090190170095654) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346069) (lf 8855148803294062952464) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 7896026211044618059816) (lf 12416622745) (lf 12416622745)) (node (lf 122060556353738) (lf 101164465455116) (lf 122060556353738) (lf 122060556353738)) (node (lf 3383707) (lf 8560262128882793775160) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 95667712540696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 116559910174766) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 114359276273686) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 819734300642795536) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856059404) (lf 9297942725255005323292) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15101206673) (lf 1008923970718318670) (lf 15101206673) (lf 15101206673)) (node (lf 1080995317913796782) (lf 134153707094086) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 7896017198347805163550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 7969741112153366380552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 135252279214136) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101715094446217) (lf 9297942718657935556624) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222563498) (lf 8265105207707556298792) (lf 104466222563498) (lf 104466222563498)) (node (lf 16980353181) (lf 118756785979406) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 8781587035567761784900) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 872488965) (lf 3211559) (lf 9003056051943247773766) (lf 872488965)) (node (lf 120958896808076) (lf 116557896908816) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228309023) (lf 8264952087519248678956) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 8560181040999756775438) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 22542605918217) (lf 1134990677303214104) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 12080234548) (lf 7181295691) (lf 7181295691)) (node (lf 7584161833) (lf 9076843001849941131286) (lf 7584161833) (lf 7584161833))) (node (node (lf 1225023080250834952) (lf 10201096216) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 96218744414351) (lf 10469572636) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 138552827412566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177961) (lf 101166076067876) (lf 16175177961) (lf 16175177961))) (node (node (lf 47832446984199) (lf 16912769148) (lf 47832446984199) (lf 47832446984199)) (node (lf 135802102669463) (lf 7896161313535881281566) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 7674728314962298044424) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338057388088) (lf 134154378182736) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 9003056061838852423768) (lf 13221666949)) (node (lf 352291) (lf 711652309242986520) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8855401020266358947884) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 134150351650836) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3441009) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160359) (lf 6346391615862070296604) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906414733) (lf 1008906378532208694) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930667) (lf 1507384) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161436819) (lf 10940039198) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 123155772080156) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 82472499068936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679221) (lf 108862791794726) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488007) (lf 6420169578360718196752) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 8264925063722461151272) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 9002947931467330224136) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 7674728341350577111096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 7895981166252251250712) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 8707800032884510294036) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (node (lf 15772000427) (lf 8855193845887406506012) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 14227767368) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 134152767569976) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321931657363) (lf 11677319203) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025331) (lf 94568603549726) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881991) (lf 135249057988616) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 8560262118987189125158) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092846101) (lf 7822176171160722800656) (lf 48932092846101) (lf 48932092846101)) (node (lf 516157) (lf 92364211814440) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 108861046964236) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 9003056044246666379320) (lf 3178765) (lf 3178765)))) (node (node (node (lf 84122371432583) (lf 3342675) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059377319) (lf 8264952076524132401176) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 123156980039726) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 91269531746326) (lf 6912794663) (lf 6912794663))) (node (node (lf 6420178585566483398790) (lf 1080943082922860560) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130303739125901) (lf 7822230220953321111580) (lf 130303739125901) (lf 130303739125901)) (node (lf 7718215763) (lf 1135030259721961550) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 130855843250256) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6641530511650192507012) (lf 138546787188803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 819741998432305182) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 101164197019656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928128694) (lf 127556503011396) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 828746454143238280) (lf 7822230214356251344912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107765) (lf 9298167911833444024360) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 8781388847497343172622) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 8707836088069808390212) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p33390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0413d5175884a10ca822c0110c913f8e33f845d886e11727eecfe30f261e447ee4fe39fc61e5c82251738d161bd28b8c43700aa117a466c8b7119945be19d83f69faf1e243c38fd6a2db00fc0c0516b848a1a343245169903a1f628b3c13d0aba143a8b2c2bd0d1a016c14a49ffa2ca280c3a189fea2cb1d143a48a1ca2c714948ab514991c21f6a43ed14910f9219621b845d00f6219446f87d8a2c3003c00a8100a2bf0b6c194515d8a32456e474888591b222128accf9f0f0a3e828abc43d006a11428aac7851e01454e34086a895af2b5c2728adca2a323c442747cd91ca1f348a7c8a10c2d45363b888d791d21e743e7c7cf11ad452e3b89010888f10d4223514991be21928a3cea31d920a8475751458476094a8a1c059011d45061ff87a6a27f1a04353513d848a1a343248013052d44ee1af83f6a27310d43278483088d44de16d83f6a26b0b6c05080fea26704d40c05079885641e2898c41f0322089a897c42101da08a23a8c7550ea21922896c557031322344074183830600240c44097848600cc335836b058609ba04ac097000a02523e1c7db0f83000c3e187c088d7019c23547f791b21fda235c43f0aea1a3c235512b9f463dc43c78fb2a25344a47b7878d1f5544a63cb878b1eed449e122839b057e0a5a892c04d1d86012c02291071d5d14de29a85b68a5314a429b85d6a2470d0c1fb51218bda131a88fc43f0d0a11a288ec33b0751446e01f8184a23344647e58fcd0f163f5288cd11920461e3c81951198f2e1e348154465887e119288bc5050bad445616d83049033238440c44658ace1192889c685221d438609b83f6901743844055111887e1192887c43f08cd443634586930655441e21f9106902b096c00e47d5902a18643ea88aaa1fb43f4405510b863e0fda884c6b30de9441e3498466a20b091414c51038276071a880c135038d43fe20a816ea1fb23c444f50fb82f2059c00e417382c605cc00e50f98c861d7a87bc2db065d05be2f8816ea1eb17b429f50f3887e11aa878d0e30c3143be21f869308d543b61228693053143ae282854490eb23c443a50e990c21fb645b87ec908b1f5442250e791c2217a872c693052d222e478888a90f3200445047d18fa221e2416c8e71059438e83488a0a1c323c4471488f9152223a446c7cf1119437e2fa88638816087a40dc863113a206a82bc5f30991411e20490b49127217c47088929f6f17d482b4b639082236440149e78bee279a3e9c4f50fa62d8a5d9c69f1f5d279e20c821e915b1d141ff87a88fa713d467585e909ea13dc45687b70fa63edc2038433217a41743568bb3163e087485d821f06da05ec04b84b913ce33b45f28cdf0d8a1a7c3a190469767415c58f4a5b8d3e093479249e793ce2ecc52d869f00e2362286ec6b30dc53ede3e98fb708162c7a7dbc7d3163e3edc2f484f5115a1edc82b821f097210cc1ed86ad17ca1a7c6168fad0d8a33b27dbc5e90f6e1f4c311862b163e087c25484b9192a087482b8ced185a2a5c3a286c51f4a3edc2d085d70a5a337a86dc84111b223a286cc2db0655435e34186a684bb0b6c36f825d060d435632e875f0c7a1a9a869c6310ef91abe35787910f263b62357cedb0f2a3c0a356c6ad0c621aba85bcedf1e121e5c78647d38f6e22b427b90b7192a1f4c67650d18c7a190c37a48078c6218cc37a47d387fa179485388ed0fa6201c10990d10166284a868c5e507fa429c47687d3100e084c05488e90f9e21043a28c2d081210cc1d982db060a0fdc125833306a9433e82a88eca19b02a435e90b4a18b1a243be50b7880e22b421985e90c5613d427b87b719d60f5c1ea90c51d9e42dc76490cb8d3e2f92864c6810d59431e0388d4ca18b33b439c874314262a5c5f28cdf00e2431404b8d4ca18b05f4227854691831f44460509188024242861c4090865429e1fe90a6a183102485fc3db086542f61eb905aa177034c10f50b9848e09241fb50b78cba1aba85ac2db061542ce25185d6a1630fbc19550af882e1b843d850ad8d3e1c42855c7870f0a3c0a854c0570122001c08050a78bca1d143d450a58fa21f9c08d480191ce20023f4c7d30fd1428e12c840f0609428609e8234907f239c41f509f866a0d5a84ec58909fa147284dc4030bca414a84cc4fd0aad425e1ad908ca0d741ac389509582861ce42a050938d8a0bda848c5e50d8a1eaa847c33b211b0b6c20783f6a117179410850898286078a3ebc4030d8a1c3c45d88bd0fae1f3443a88e50f5616fc82f5087882205b410e50858fae222c2ab5083843e086c2088184a1030cd41c5507f87a6081a83ec5e50f5141ee0ba8208a0f306bc11a50778cba1a9a83ac66908a141ce40b881d91be2072456c4f7115a284a5b1cceb0df6336463286fd8dda3b3237dc6fb0c761bf2456c427084a04144568b63170e03946f648ad915a31840708dec915b038c6f641079bf20416082800d020d1efe3df88ad0c5d20e64618838906b23c441a5071826a0072837c5050a8141b638787ab20d722f4834c8e711c9419e478880a902722a4409506581520c2a831c43320c30fb41d4505f8b86135a82ec3d520b7101c2195059881e0c1a82bc0d7082a087a82ac7d3100d414e059821320a3046c827c80111ce1f8a826c4e5209717f430c416f82de087230ec4a10981186e30e85bf0c35) (ReplayFast.packedGroup 6 0x2dfe0b481408ce319c45c58191197119c60ca819316fd03be33880eea46b1a0c35552338816087289cc4270461236621582308fc31a0c8ec47c591b23c7a338c7e10f8900a601486712272439c22f52318bda48be29f922d8baa130a904c5d30c5947362fa821aa37f14ec83a51b980ba444288fc05d223d44fe25180a6a177174c2614a918b1e169c54850b79fc621a643491a2a1271cdc32450538f721ab27ebc7190d5923c605c801c91cf201c89f48dfa1a24882410c681221109e6077882104f1236679282a51e21232e34682949193183c2dd48c38fda000a377c6b10ddd22ce20090529163100c84946af8d5e42da454c1fb2399229e21e91be913b01548dc489b80aa482244cc7851fad216e2fa90ba84af08ec12b425584760952222c4350889112e21a844a84fb08f413e4277847a09da22fc43708bd09e611e82788c9f121c327484d90b62132404c85b10111ff642d87fc8fd7216c3f5487b9152229a42cc8a910f51fee45487fa8f9721643e547c9913a1f22439c8c310e520a646188288fcf230c3f3487191b221c2420c8d91081225e473889690ab239c42a47c791ce1f1a42bc8f110ad211e47888468f7b237c3de472d91961cb244bc8c90e5918be459862e912b22c431745c99132172243fc89b0b91215e44a85c890ab225c2e4450390fe140a1f4c85707d1214e42983e890a321541f447c790a20fa2001c7c700051f163e280028f7b1ef400147c98f92000a3e5c7cb000515fe3d786630afd48ae32186e2a4531a2c23151b18b5a46c28e9c1fd2365468e02a91d286f710fc1bd4299848a0a628b3c2432345094e3298252888311048b34fe380aa3f8a897c605225d430e21290c288cb019c23242e7848e0b9a14ac24505290a4e122829284e3090c138426f848609ba135c24304d509b6121826c85230914148434784920d1a287c4410a1d09a61218268a0fb101483e512780ca449a876c06921d942be2f990aea42b0fd41f983a8916f14142bb430f834e0072184c30907de0c3a339c053047a485445b86728c9f00ac327522782fe005406c516580ba423e345910e875f10fc2b283ae864b10a48474297857a016c12291650d1a0c841928296904f216441352258946131a14bc29724470e441fb52218d121dea90fc03508d1487604680070205420e2fa9082a35b1a3c8d651bd9142220e47388828c9f10d432791bca1df01a487748e58272175a29cc53911c9486e11e831304f1112621a844884f708f413d5219a20e0eb290bc06321e5485609981d7034522e60fb88b8a3db15c48f645278a4e175a909c06322b148462f6854091c31a14233c43f00ba119a45ac8e11169483e0fc88b98062024a377c6ef104e216445c51d78cbe14cc8eb484f91e2213c1f4520d8d0a073a905c6830d5618d43be434f869e145c0ae520986fe474a903c1f9240b00c404752038e5e1df2872c24521c9151e0f580928a87150c2e68546a403102418251ff8e32454a228c43d08a147f62f8821aa3f71a0c35451f987ea0ca28fbc3ef065147d631a877aa3e7108c1d383ed08650d9e34382c123cd0d761b3835d07ed45de11e9176a3e304cc0d151cb87260fda8dcc437070a46e48e98869a39621a28f7c4bd095a175a8f6c56b0bad22be47088af0c5d47ae1228296919f237c46751e98d0a479e32f86aaa3cb08f402591778cfa45da8ebc43d23ad478e32d86a6a3c31a1c35351df8e321bea8eec8011019452617183f690bf452442f4217842e061a8edc23d0cfa0e1413d51d98e5e1dea8ebc03f08a1475638c86a6a3a708f433f827aa24f1a1c89351d1887a197c228467b886e19ec2a5845ea39f001400986690a621142873d0e710cd473629a836d0309472e44e8824a393174c26051c78c861bfa2aec5630aba175a2bfc6e30c861d722bec57d0ba215fa8e2c03f03fd441e0349106a38716bc8e0c5050af546fe39786690c9146f62898448a37719a42989156a0eb10f483a51b98cf6154422f47dd913a1f72234c1f300b2024a1d7c68f00ba11a21d6c3ad07e20eba468c65d0d55208641087e191a21f828dbc009000a071a8dac005039119ce339805304f5118e21f8462916f208c3f8c8b70fe146ce164809486f7018c233437786f60fb41bb51b18bce181c31650e580d243928d7c1b10c1615ea8d6c56508c5073e32f86a68397073c00781caa35746ac8d68eab05523b6a8d6c2ad055e3a928d5cd591a9e0aac6a451a9848600e41344765826a05fa3b0c7650c6a1d82841c0150182420a8d3c8eb1063230c41851a585b20c6a8d1c66d04e1239629585d68faf13a43eb4837863623944738836a343026c06c519f8e5e1d7a8cec72f0cd21d7a8cdc609046d46661cc839507ed0a66215842d0531465e21483a6a05304d40e44fcda05240c481187951f99094e11d802705de094a814d19720521e4c7e551978f2e1e447e951958e5e43128c9c135030946460bd8374a31f026c0814783813603fa3bfc77f0c7a1e0a8c6cf9b1f3a1c0c7cc518b8dc21eea8a8c3e922a2238a850d0a10bad46060b39180a31309143488298a30f109487b518587e60c1a425c8d91095460e3b88a8aa30317c410e46f7884a1bda8bfc6090c5945f62838736a2b3026c080512ba2b23e62894d129225545ee12382dd003921960268864a2f341741ed817ea2ef)) (q (ReplayFast.packedGroup 6 0x217c22250f9a1f21b8a432c67710c94fbe0848128a7db16bc87953eb8e2e1a2488453e9807a061a359c6b322d54f9e1318304a7cb196c39086a6a7c70b24356471b8d021c6a9dbc5ff276d47c602481d523e14f860c98224a7bf09fc1e982d28dab1b2c36a8648a7bb177c97453db93ce00dc9cf41c18376070400e53d98afa160428285bca7af01c408f53d58856182c0e18234a7a718f43188762a7a3177c9da53cf885606bc11853cd8c1606c411953cb8c1606c411a53c9885606fc11853c78bbe4ed443c8616a78b139c2fe93c38bbe4ed443c8618a783038c2738229277f43f430d53bd8c36046c455c7eb11554eee03a811e8cd319a48df84512773034c11053b784520be687e861685eb0be41f082f4a76b10040598212a76713ec2624aad9fe636e42399008919f168c2c98aac90bb11b42428d94850b0a141d6477590ba233c3ba53b1810204b29d7c4fd0b1614729cfc5f7273d3cd613f82ca9e3335b479a82a71e31436e86d8358a75b022c09753a38bee4e8a198c3d3050a0b2a196c33107e60cb29bbc41126ed4eae13f83aca75309fc90a832aa74f198413853a58bd6421a9d1c16d273d4e8606689e6a73f106410e53698e8a100c36287a711d223ac420883126d14e76066821a8247048c197539b8c0e16c43164cdd8e8a1d2466e483d908e20f29ccc42506554e5e3488292a72b177445653938e9a0d5a9c8c50d02814e3e21290be94171394505538d806202429c5c69f17c54e260308290a70f0b64076831aa70b1d0c27e934da69a23a29c1c4e5162d4e0634f87a0a6ff4d3c3d0537d90820d529bdc3fb049a0f0c1ac53798806100458e537782da0862982c14326094dd621290bca6e70a0414583dca6e3235c83e481390260c6a417c3fb066a0ed41268353105e0be29b7c66704d5204e409883aa6db09d418a536ba1b60d529b4c24d05e60f9c1aa536784fe0caa9b2c5db0b36184a9b1c26b26c319ac33387b0a6bf033486f535d8b3614729adc2d905ed4d661268354a6af10640b7482f908220ba9aac3e306a94d4e0a1851aa6a313f42c48556a69f211446e534d910a14729a5c28b232d1b3636b86cd0c914d26042812e85ff108c17f534791de4b8a9a2c3cf08654d0e309887b11b54d0627b85e90c594cfe06380bb00394cf612c82caa6770cec1ba53398ba6131a99bc66508a14cd64228888a6670a141d35331866a4c6e3a6931aa59717843ce92cb0f514cbe2ea84c6a65b033c097532b866a4c6e1ff931aa653212c40752b9882a4ae2993c50902814c9614f8f44a6470a2c07b8328a643202444452b98bd64ae298fc305263b199c137531b86ae210447487a8a6331a7c389531787b6020c1035315a0d61e92989c4050bca1af43d5531184b24c34987c7af060d4c3612c8372a61714142bc53098196279a983c8ad15f54c1639c8374871309d41c4530380fe0422980d209098d4bfe0ba8374a5fb1d0c3a28c8ca5f7015c08452f991da21ec30952c985864b2297bc6d925eb033c18552f38bc222b2978c60920f14b4e21692d2a5df163c30d52ed8d1e118a975c0a90d7a0c2a974c151042115660ca8558a5cf41a44565185a30a10ca972c5e10e861ea2971c74320f94b860bd821ca5bf221428c52dd884a0cba96dc5eb24654b662e8853ca5af0cd442752d582b60852969c0f923354b4607c832ea59f1a1c14952cd8f364b2e3e788e8a59300cc04952c7811604a2962c20725871a3c23352c18cd609aa95fc8e9257b1f3c3d052bb87fe22b40a888ed20aa084295cc0cb043d4ade40087f4a56b33ac3518c04a0b7108c1e4905a8a6b14d43b052b3807a09a2958c27f06514abe1e786aca55b1f4426a52ab8cc209aa954c5eb10c54a9e2f5821ea54b019c88852a38fce2042950c1eb2051268e4d789a701da268a838c03304d9220602f90708a43215c44085208a5f0184297529f8c1608d294ec52f064e070c084529b863620e4428529980c6423a10bc037042e061c85c88f0a52f102c2195295807209b2943c66d250d1c6e38d81cea50700f494152938c1608da948c2bb04dd4a3e3988346842f00dc10b528d807a19ac1b7826e8ae715cc879528b884642f2944c6430c661d8a943c04108a1157e2af855b0bad4a1617d83f6a37f00fc8df5283858a1984940c36904dd49f61a6927ca4ff019c889527d8cae095293dc659088d49e625086baa4ef0cec1d552758d0a0dea92dc29b0d591f7e032925a8f7b1a4c14a40b78f7a1f7c05b527383e6450a938c02b06960952937c05306fe09ea936c66b04dd49ae2e5857aa4d318c48875267881e42d2932c17520dd498e0d58140a4c301640f88092a4bf174431651d58d02475292ec659228a206c224525b8d0e19848f5829504de0c9413652598cda09ba92bc409086649561f9830aa4a719b4136525180b207c4046524f806609a2926c81904a9492e02e8090a49300d4048524782da10442fa821c899721241c544c5898a173c26546b78db21c9a297c3270d1a4412293c52f0a4d0bfe1e88432813b0bfc35b809c90ab185c42a88a0a48b1c1c793524386760dc2920c691052948fe17186488d731ae404ec09d05cd48f62d3858f155d48ee340865b0e2a1aa243ec5f5246513ce7f1887d09e548e61f7821e87270e4c0e652378bce14fa4d9c5a70b1e26ca65cc5e90981) (ReplayFast.packedGroup 6 0x103c085808d28ae0024182948f839a182ca47422f92b6542c1ea83c9128a103c131836907ee45ec11781410ba208d2117c95b081e542c08583d507ae098c046918f07ee0bec117945d0f761c74a48ceaf1bda0c4c766518f977e431c539422f845e042c4ad840f2921256ea8583c9081e0f5c08583f5067a0d6c182895b12e3463c118495b821607343059492928b256c4b8945f1289515e017808ca72f202c3d24e1584e60a4c9cb829127121a1c0328e0d17b252e46f4949907063852706d4571c19543e3ae83729c1b34bca4c82af1c1954361fa8304aa17103c2195509805e023a9f2c68327c9541e348806105295416202908b268f20249a3550380ae024400380feaa03015c8c754ff8d3a1c42827c50f0bad3a869fe904f022935266a482a905463a826a4cd4b053a3522a7ed4fd054a0a8c6ac54fd9d760abc6a547039e0a3c1c3818f02a9f71bb468054f98f261c4290ec23100ae4872975c40525d5231e01783048fd7047438887eb118d53de146832aa9eb109c21954f380b64902a78c32f06521a34a39c05b23d550aea1586f10de651caa77c2912712019411854ed884a4172999c1bf2665145628a87a8a9d71af438954e9a36e4942a15c6d72855539e2a285430a0a16ea84cc58b213153960c8838aa9c7062c11a54e180e616a40f454df8b523b1aa1ac5f1286950fe2f8943ea9bb001414854db89c60472a6cc1911ce151c6845907d028651c2a6bc3f506f1535637d8ecca9a7096418454d1879a5012a67c259299b1b6418454cb89d2511c07190a4a9931a743d054c78166375212fc25f06ed531635e87af05e6092c1b954c38d3e3b22967d2cf1d915306274811aa97f4b3c7b854118db25042a5ec6d9060d52ee13a82b2a9732efc0708b4ca96f07d411a54b58b9a175426454b384960ddaa3ac24928e952c63d590cf27f94ce62e59338a5d741a4400840f0bca4c149fe87ab07ea4baa843c5d9210d0b7e16f83f6861f06b418754af80ae0242a56c0d7043152ae0a1806d03fd42968528810a953069c99354a78412080c02c8090a94b1a8c15a54a3884208a2a50c33d2119527e2f28405292e0842a4ec583040d51ee07e947aa5971d0c2d092caa93705dc9dc54999c064e2479d543d81c21084a1e5497a19e41f2a4ac8311009524e11b809b28a552461fb948f846e0284a29548d82ca05dc00e548b8e721e728c8c411232152260e08234a90f128ca295485832a078aa41c0a927f952061fa83ef247d51fe274811ca8fb0fd41f78372a8f703ec00e547982c20072850c23521420732a3bc37306ea00f41365475867a0072a39c40f211a42e419f8648902744bc2108812a8e31ce41bc546f82ca0072a36c32b28c20cba2acc7710ab151ae25084a305cd51a677d8ea905423ada91fd0b9247e0fdaa33ccbf01c62e02a32c0392341518e65f80e518b5518603091eaa8bf09d4757545d9baa3b140878deca8b7044c6ea5093867e0fda132c24306d6099484947818c6a18c43c0430d861a0de2a21c40f288551666f69457a8ae31ac0718b68a8af03840728b96a8ab0b740815453846a08dc02f8102a8a300540e6544f8bea087c25c8ec4a89b3534757944b80b60a4284bc2db081e425c182544981420b9aa23c0e30c0a08a2a22c2630611510e183944186b60fdaa1fc17b044150962f89424a87b180c114543b882a035c185529188224a42a1cc19d0c06089aa1bc5d5098150d6207817b01ae0882a19c5e5276950c684885e5219e4ed2a17c2610c910c361fa830ca85b104410e542b881e09949e0c2db060d4d7637886f30c9109e60288278a53b17f49e050838bb64d723efc06525390aee15d87de805311dc0144299800e420a034c0690531503e32f91d4919f16a4467433181060cc29d8c0f727614f8630193e0a6d30f0c9b452e987fa4ba2986c40f26194976016925c872704ec1c94a918b462a42281c43b0a054ff6202940ea5c301749fe527b805a49ea2b9c68b0ae54a8602c92a0a52317c497051ad8cc24a427eec43f23593f6e213919a86c73f743c2878d0f163f6a0b7c40b02dd0c0e3338302826f0d8c09b52538082494a8b3c04122cd50a621393caa84f177c1fe85a70c2e21e49ee5425843a087c04d90faa60b10142f2880120d20844982907ca84717840a984050421508620981750eb20dd28cbc27f232d507e26084c50baa02a42a28143041919a62fa8668a83b178c9da40cb81964ddaa0dc2830de64362a0cc5fb0bbe185a896d12d044d505e11492a30239230e04c8025118550563018193044d4ac621492b0a82706bc21583a6a8230964183540f8bca084a947c03f0a724cda25dc5f5043d0c0e01c830304e10e3e25584bb0bad0e361c783e307190a6634990f30c160a6411a4137826e4a3a224c02d0cb21122a06c059026a07ac0e6540b9a5e38341538e00a81337f4700829f1a5d33862d485a70b2e33828a2c05f021141161ed82ca888f1964016844690cb004c8224447888e206c8a244cd899a2192a03c71f0afd49c632c9270a1e343c43d55405836e080a8f3c68323cd500e0178092a80341cc8a253ff80720c1a9fec12727f700bc0484279862619e42688278a7f316c423153f7800a04229fac06102114fce2f284050f551ef603487bca7e317943d546f981ee1be2461c8c302b9217e34386a8888b))) (q (q (ReplayFast.packedGroup 6 0x355a549ca930b52168466d4a93954a167c54948dd8d3e23749724a87aa2e0f541eb84070026042c62394e9150e3534588914d00ae519c6f64b11950e35340858b1117b2531aa74c3d707aa2eac6008ab7021606440388e7129d23532a8cd1b72285545e1789515880e45d246ec5a10e864afa426c84d11b9544e145934b00be0cb2a88c4030d8a22c48d387a6a8d70dc4a35826caa170a0c196550781c613a485294eeaa0b18ec37154fd837e06e400e54f5a9b2019419454ef883e511aa6cc32f0652251634691ea85e30bc41e48944a22f17b488b544d800a040a4a2c2f107ae0f544a2806d289a431e6678c0104ea31fa4a2cc01218e2512a2bc00728a52f66a2b802f001a0362543ca8700e22f62a4dc5f50822526aa6bc801276952e628294b3897e1512a4cc50d0bad51de13983a6a8df203ca2cc7f703c50a6694884110bea491c42d829928de50b2178d45905e21044a7a5295a8d64a541b8545982160414a2c546b86e219ac1ba533388564cca409c2d9102550be0bd919106ee0cfca17542b86e6199ca3b510588064b926bcc2cd05aa016c8824d73a8d60fda402c07118010bde951811485e32cfc402841305ee31fca2a840101660b641788d792855097e0b8825e900b201459f4ccd80be071a402cc7f080e0bdc0098805188a35cc20082d928560ccc1788ccd188a0b6420e884e85e310043ff882b041a5264178542b88020dcc1ba824b028650aa402cc7f080e0bdc202945501660b64a1987ff100a20c4178824b06e635e6199833b1af2213aa58c3c700e207a2a15d42b041952660a194b28f071e0c00291a0a92f178c0a985a10a4552562138236999b0cec666548f82a65412a38c3c703cd070e30581c304710bde20394f505ed35e620e8cce85ef0bdca3848138dda204a17bd45518fe1d646bc87b517562cfc07082d9080202cc6908d0d0bc6507445987ff100a20d4418831b0e0a0bdaa3fc77109fa16240ce85568f871f0c03e54718e72515459f8d2328c7525ca1954558026311aa15d49505e1502621390bca64b0aac7a24ea181663a8295bd507075535e62108baa9ae731140598b3c9ac335cc6b082ab1af14a162e5853ea4a353f46a78eb1054e3b6a90ec18b03c5454e441851ca27b039408d512d8c0644b284bd2b703d129ce2f18a72a11b16f47634e159c2a3c949928d889cfb036c08d4e15a8560a9c1568f1094e7054c108436180ae016c194435b83664d2a149c3f506c20c1a009c40f00260a4c1ea843307aa103c1f883f326210a4e600801305260d6c21282db28861b4436e87b507924234132833f14e6454c89e914694e70a4c1ad842505b6425c1eb810b0656461c030945728110d6e600829307920f5c86382931cfa0f241eb8013081e2514539835b0f5e099401894d71c29431e1399285289929ce1498e7d07920f5c4a2835b04c600bc18449459a9a431c0388a7286b70a4c1e483d702164944046921d12890996207835b04c950ae6b182a11ae150460a993ae9cfb10bc149d0c3052538562078263118d0a4e20794f505253836006829085270a4c82d8cce852730041be8e7d04e60a4c9c4944b0d0e3832009c013084a385289ac5d3017e029a63ccc79101d422e202908a9c2b385421780129c2b1eec00983f3081e50440098423226a109ca258e14a26b004c1f9840f0f7644d412c83070e3e0b3289ac0130846333c73ecc0128be31fa6fdc8110fce08be071947e802737ec1ea83d71cfa08bc16d810b00260a3c89a94091801004e1178dfb07920f5473e82db23d651b4009942b0f7550266a6928580e22ada89ac40f28ae44d28c7c4711b5544d69f3808c9cfb37ec11790d90f760b6c38b94429bf7430c1174a4586760e9a117d50b045e09cc1eb83d50792512c148938900ca53bc6fd944d1bda52e407080711489357e03985a903cd31e63fb81e697031014a38495b880a1794a58426585fa0fda117d50b07920f541eb822f04ca25164a2918f18f2015c6f694b901c2517c5c0494580b2017c4a24265881e0f241ea83d70216256c6af8265060a0c2489a8e7d231f316c53994d916d139f6a488ded2476451ca5c426582161e0ca2b82651bf72efc62d8a7316d201c40c88d3e9abf0f5c1ea83c912b6042c131808d231e31e68638a5517b253645a6495b821646dc0e3808d002a03fc4a2d18f04cb431ca5c8dec845f542c1e483d507ae08bc1b4860b0f761dfc4ad894506b609924adc10b1cf9251602c805f128a2efc62d8a7318f201c43b88d5e928b2514a2f9463281125165ec8bf717ce1dc40728dfa84cb0da420783f705be0f24305877f0ba20f544a283d70216099417d895b1cfb48748c78e7d218f517c8638a869cfb29545ec8bf70ee2065473e495b80be019ca2e87250e3a1a521b4c23500be08da117d50b07aa0f244a2840f07ae042c4ad822f06d205dc85c83f722f6059410c897102ee25149424177881e05dc0688218a50b0b74085840f229a4a448bd81c102ca16dc7578d4d1d4638cc763829f03ba29528a6c08d28ae00c410c4369881e542c1b49285043108be207810b045e4534118897128aa0c128a6c22f12b6542c1ea83c9128a103c1eb83b31a46042ca4c90b907ee4534004948ea29b0b74207917b038204d41bc87391d5e35347198ea3053e29545ec8add17ee07748a6907ca933) (ReplayFast.packedGroup 6 0x1502af2c4010421578e3c48f9eabc30fc41f58372abbf05b41045479848651e2aeec5f70f61576e05083f6abb317742ef8b1ca87f1044a1f49ad8b4626b25bfc50916fd26b62d389acabaf353476482a71d5d1d4e19f87529fe3122c7f855c1ab8226b2a46d48d0439545e01d84509fcf3f9c7fe8473202551e61238306a88311c46d64fe788fe122c7f35263a50e13124d8c5a50b3226c2789c50d1e252bb62d18aeca2fb19743308372a09f2ccc2ce8a3a9d3b1dc474e5007884610948764f5f8b1e166c5cf4f4f8f9e1e7a149c40f05253cc62c7859b1a113cb67918f43053e361a4efc33d1e5926964dd89e1134a523c4ef4f2d867e413a6cdc2431b353c5e2ff87d504493c56064801c96ff0cf45bf4f13867a498a17cc5ff05f208924f9c9ed287227ca6f7c75b06e51d4e3a9917c9bb317742ef85db1661374601b94789b3709141654d27a00e408c23f8db6822700c4a3c8092821f37bc76b810f1bad044608981111a4e37621b2c5a706c9349e0868d548223043c0888d269ad7017401980909a5b43f411341139bea37440898d2c9acb37b4a8b8ec49ac317fc17c822686cb163c2cd8aa2855f0d94a2042a985520abc6b282a1055a3582157c2a9055e0a946b04d659aca0a9c78942a99ad6366c14e82a91ac1366e7a7829f1b3535ae7968f17054635aa6bbcf311e2a0a841568d769e2b35a41538f149e633cc46e1829f1ebd293e2d385a3149d57561fa83ef06f1516e762945b1a99143e31e850eaba7017c0308a44aba30a7475155cf80ba04b2506c59b0b462832ae6c3131f4d1d7631e86310eb9543e12182492a1d29062d3859b148112ee06684baaa1f191c31c950eab97186487e8228ab9310849db4389883a0e22ae3ce431b0e076c72255c59d0e361c0ea8e44ab87169c3cf4e439ede35fc0ee8e42ab83167450655bf8b4a01cc27684968aa717ec2a95451801a5142adec00f000a061aaddc603033a08aaadcc08b025920f641e8356a82b064c2cb8421282956de41682f2862f0b6418b5569a4a64dbc8d484c4a8ef08ac0c59476a7e31014400906927fa4fc4054956896c71d245b155b58b2e064ca0ad46f282908668d492b30431565e1fb8391065131e69f08597032631e2425c41f1095437632d90dc8cd719ac3af556bab2e55ac65855978e8a565aad9c5f1043d55e61e783d5068d0066abc80190c91569e02f81c8ab47459c138866709813336ad38ccc82d703440b5821887470e8cad155b19baa35340868deca89b001ca2655af83e208d2ad6c007000a0402ad5c26f001e18d41a355a980660232ad3c015001e03fa00cc865003203faad2c34707ed568e09d8733068d4ca620f9328a5ab0ff42f192d4ab430a44a25806503fd086e2fa816b0435567e41688b0a913182ca4454ad882a52b2acec2a11b71566e0709416965b05445965599a5824dbc8d491672566519aacbc743194556561268ea28f4f1b143d3421b81a6086a901d2030e5e54b2ac9c50521e9521e2e99486a9cb055c9d7484b901e212ca725591883e333aac7c2d907f61f1a3d3c7450f4d563636c943aa9cb0cd41db94e4ab1701b40f347ad87fe1eb28e3c63d238d1fee3fd8356ab1318342eb5587a73e4f6c0c255618a0a5582ac2c2b70609560e27d8ec4aacf096cab35581882e0fdaabfc0a32af555f60ad8e3eaaf717b427d84c696c70ff45b19532a87b4774a1e5579802e004407f46eb8dd61a6438855778ee216243ce5575aa860fdaa3bc3e7066651dc18a5573802a003c0815571889e010a1c5c3b7071555be87a919d0a8155b62f685d7095a1512ab5c7491a1555a635e8308a5af107496b54858b2e5212398c7310ebd559e06a8304aacb105c3709521215d558e0a18352a68b0d0c1d44345866a0d520d2c34507ed068621193448003069400081a0aac316bc2a04b2d82ae2cb2aafd533219e4bcaaaec243048a0b32aa5d54b18fd2d8e0ad8b62aab7096c06a8308a17f109c85f555986820eaa95dc5e52575555e0c981e2aaab038c9f05553884a4d12aa8c73f0e8e18baaa7c15b2a9b1d241ab554ba9f63482aa4c6ed09ad551e1f683aa838710ac0e1554586560f4c1fa9196a8b351644015227806e489aaa1c5090a0e0d1aaa0c32b2a7f0fbc219506384fe109c831553d835e47ca3fdc7fb108554ee0a481590f9554e67658ecf21f3198c87c52b7a79e06bc95b941287430e84194553785b642d41838039063b19841374319863a0f9418c55358cba1aa431e875e9017202c456466f889a19ba9c9c15b272554ce1fe85e302b6084298dc5e502b64c6a866c4050bca200483490ccaa6300c40bf5439883e50e2a97c74528c554b6318875ea19b4ff486687aaaa572004108552980824962994c19d0c060e2c9948226aa4f19743af552585ae213a5b1cb6306ad548e004800f0119548618583072a3f00e4936551d999e546e3b88d18aa2f04446a654e98d3e3beaa63c005030151ae209942b0f6151561ba803d06e52a1e197832b00c24562402c4130eb217bc3d842f1889e05f487a4013aa2e0bc4543810b080e0f5c1ea8013156e45344028d4ca29b10b48a64013a8aa545c1ea83d70026042c6008ab700e235345ec8dd501662cfaa33c5ed099217542a2514da29a03f402c8230a52b51ac019837099b705b494a9376950f416c5434b1180e6)) (q (ReplayFast.packedGroup 6 0x44aa7ec43d29f90c3e21e830e853310f414c542f887a50baa3dc43d28f548fe21e923ea90310f4a405425887a5092366c43d0d994d7621e935c838310f40e04173887a05ca36ac43d0da943ee21e90fa842f10f410b533f887a4cfa8bdc43d22f545ae21e916a8ea310f43a84649887a192200ec43d003919de21b8676ad8b5b146a9846f1aa15b16244847d1dc15b0e99b84c6a23714cc88d56c180b607cc04596bcad7f13f49a6c5e126995af692083ab05215aee9618578ad731d848ce853ead6f00c402c8135039a46c40c256b18cb65ac2b5ad48f19bd5ace34382c128e55ac638f86e28443023c0188220ac830af4b2056af99fa31f43768d1ca5fb58fc6325259806201640f5808ea097337497e8c929e2b139c8254bef8a0a16b429e4bed82a6083a40ac43d06160c1c04d881495b30fd41f7837094a30104929926724b1293612682f491e310f405e8f148d6710f406288f08ccf2b64526458b8cce162c5f7859117d9162e2ce858b17ed199e5288a550b0a294a222c43d0cce1aca011c023088a01ea8dac00923695ab63c49034ad5703e49e756a98dc2201287bc0f9085a43da968c42d25a15a9e3058636ad4b101410a56a381b65242b50c07102395a2e211968aad3f0f2488e569d8b4e5a0ab4dc42521b15a6640088a12c2d5a5e1e287a0ad2b1004539568b879249daa6bc425252d4c96a6b88a08f8b1f14b45829d26495a4e2c793c6ad2322b42c792f8ad0b07f40f8857c86e7101cb428372aa8f108caa382fead1f102c17f568d88ee12446ce55f7abee3aa2b45cf3b05423dc214bc409052d5a2607c81c2ad0f0f44861568587e242f2b41d65d27b95a0620490be8c6f03e431b560bac16186a13ec27d10d559fe0a180a9041d0a5e8af8297218559f68528228acf7064c73b567988fe367a84bca7302a6425ab3bc6132ceb4b9c45048b38bbe22cab39d0fd0c2959c62f68544acdf05440f1566da1fa585aacdc4212b3559ae2f1909d8e924272b34d53326421472b33c7451d9d5996066943eacc710641105661880e59829cec5f527394ca619a83b90ee24ca2b30c33b07920dd2b2fc33b0792108c1d3565d90f2186a6a7c0db04490dce1bc81fb06e535266a48d4eacb7228483492f2acb3228430956578c0e15da98dc33526353a1e7438f8aacab181c2bc5293884e4a4a790cf8f1e420bbc6ef5185881246128afc42522bd594e21693caaca3172c10e526f8cf249ba7f3cfe708fa124c2448fe8abd711bc23d8da29a5b121c6d749839dca3bbc2398d568c7f17fc20f8d2c8c6f10b411b443f8c4618a42eb443d887a260caf58637087e11c4764443f887e3b0a31bc63f0c6e1a9c3928ec4abd7260c21f843d08da3b0a21ec43d1d81463e245918e848357ac845423f847e09043e35631884258c2b27c8c10e154dc61e29370ac9b1bb4856564b8286422aaf5d0cf27e5488e39c8143293d3eae054895a8897145c2254e879f5615447434397872e488a56cc15702a22b62526cbcb15a6054c526410d80b622e203cc10d00f14a162829285261557a6af595e8ac93100c36285dd0f55590eb218f031df211dc77756479f921e3c8105645819e494ab21d6431df611ec7765643891a11d47784ce78bce18b25fec433081a1eea155cec905563afa5f0cce717fa1a745f04ce78d3e1a8c673564183fa024a940c03d2501479615191e4ac7f33643768cea847b08f439583850c5e09f6413827cac7b1e147875171a926516a434c86922e158ee34282d2ac731a3c1bd56378e721af43d256358c621dea916c5ed245a15121d0c3f5074158ce0a9945914e558c627880e12c59204e0768812ac5f100c36290f0ac5b17fc2ee95caac43054c84588792c4158ae3048427046958a60c89131076e51baa8fc36b2a3d151e02c80310a8d15c62b892ecac4f03342624257804e0d3412b562580ae023a8b8c67f22e1206e016881a8cef19dc3df5623869a3fe26a7cea51d620a7c6a756218b0a5062b0fc05b074d56ce20595b2ab8317542e7853ca7f7181c985538dab7a4e32559d5c127f52a565538ab30b322a52b0ec5ed0a79531e00794c6ac37033c184481b9036112ab0cc8790c29585e2d3861aa75f176c2fd93af2c2b46f430a5489884e5222b09c191083e3582837c5e70b5a41ba186c40f04b20c32b08c5e50c26438c83e560f8d3e0ef43d052ff86760f3497f560d88120bfab05c70f2c13230445248db8bbe272a447c88f11b51d5634284628d9f1b3c93c46db8db61d543d856078bf6163c30b534da5e61d349a6560587fa0842af5d5eb091611fc7bc553d87a254f2831c3cf20c551fe301947eab77107cadd425f87b2097aa54c16329514f761fe93dc8ae7019c2b9560380423aa2988c40f262143c62ee90f09b4336842418dc2ac030dcc8df8370ab9b382cae68f42abff100c3d455fd8802084aafdc5ff16a557e61f583aa9e27058478955f79b0a0a7c7a055178cbe545aafacd811e7a0a8c7b455f38bfe17ec5d355f181c25722af7c5ff13b557b60329028a0cb20049fe80a9081e0c2c1fa930493e74c149fe83f520c927364f989cca9470384a5155c1801a001406c4d2d9a5a18627abc5a70b462a5a4d8c9b12b811aee156829f1ead0b9617286baabd73dfc2398f8ca8833f9c6d094411b8557a66c48d8108e2360aaf3c5d50b9e) (q (ReplayFast.packedGroup 6 0x2052359c00b0d6523c600588f09bd3002ca444ddb80164b626e8c00b1ba1044e00581129a83002ca7e430f80160c3a14cc00b05312576005942e929b002ca3d493580165092366c00b0d99229e005935c8383002c0e04173801605ca36ac00b0da91d4600590fa8def002c99f46498016229a323c00b0ea119160058648803b002c00e464180a6476a31cc0412b2d09167948f4705423ec2121c5cb0469002e005829b0c8218e412282430d56451a0eec1d703ba3502266c5dd0b4617f426f9676848f11e401084cc8017376c00540198bd64e6a005c94d0c8a190431c82450c8e090c005824708125bfc05494790d7a37f46f48427085e0b3438f8e030dee006449a949112b625727b1c5050b5e4842123c247048648040054f199e325c247b1829f1b915c2615682a11af55c1e13a8f668977104425d57058d8a13942ee906cae070bbc75457018bba3c52b68c4f12c5d4be62ee92f925e55b2619a87c6ad8b419c48556b18882175ab4fc3c31e5d15ee28285ad0af55a5e929803d0a85126e3508075093559ae1698033059903be027809901dd5946b288234999b0d049c8422d80be08b466655db8cda4a02116c103045a576ab33c5dd0e8a235c4565663878a1d1495f87a6abbb1064aee55eb87a21dfa258c4b1094e574629285d6ab2f0dac936555d801200140e6550f91425b52a60cbd315c230045fd8a5729734f7443c96d4a91b54a426248b389ce22ca932c5af24c952162f794b897db178c5f6518f82b659aa225c02b0895437623e95ea8caf120c8c743a187e20e8212bc65704ad1c5638a90dca90316b4b64541f88465a7a5f7c5e717dd043615e810c8db717cc36d540187e65202850c36921414e4e2f6941ea5eb10a4acb52d9882252323d3c3fb0f4d45461df9484a27b10149c94ad795ae2b7a39bc3430e6d42e634e8c04a14b4a3418450458bba301a7bbc5a725393cee284853e9e230b6cac64e8ba802227a740c4170dc24bd273fc0cf2999380e1238243019e0c12700c121060937f6b80800a9bd31094b804de789ce44f2459c0e5116537863a48ece9bb73edc0054dd3921603848524d9b83e207f42bd4ce78b1a5062483c739120d20de16c86ed106e424254ec4fd0601267e1e58a9c92ef13dc980496ba1c6581a4b0c58f1ac125663b88ed09287339c2f392d8927f5be46ed96f71ba924be2ff91309257165c3b8879c9247166cb654921a0d24e5248ec5ff0b4e177430b4907828641ba1c0c5a12c6509261898f40803702cc10640178b3a5b2a008c5f72cc5002e483801700161094211842707d6190431c82450022006c323824904861df449f89610702071c1eb837103de24840ba91290596543c3da86a8870309141c083d507ae253448e8275032239fa1c0c92312560e04740492b870a5b4479d49239eee5b4474549218022006c0f581c6920f002c211897681ff1b1498a40178016109c49f800b084a108c21382450022090c00b896b12b225dc4b089231256253482283db124203fc48380e11bfa3804701837f1bd20d2c0f58de6925709141218275049a3c42491c00b084625dc48e81910036004421381c71ce124860459044921717fca5148f585b2454206cc52523dd002eb62800b048e092421883f68017256421995d11b36250c203840b133e2534aae800b0c8218e4353400b8c8e5574a9386970016090c00b87b911ea24844958923125e168c2ee8de12bfe0364474808b0f9e5a5c48548f592d6002c12180172172530406c8de111ea02cc6e950b98016006c0bf9703123937866f082ef1e51366e123824907ee10c485c8243048a1f146cd86410c721aaa85cc4311b3625324a3cf291e8e0a7c6c74943a172250c1218245228e1914b584943880e18e432397051286251c3af9666ae0b10c4322955d2d635ac4765570382a238ca822c24504864112497c745125d5c061238249120310241fb48f592021d1447a56ff8dc2105ca3c56c5881a42e24c1d6c513054c062f49300a983022c6cd4dd781c653026e9cdd3069a375ab7ec5dd2c0d5746ae88ebe9d5b1d1475656fb8bfe181468056f99d965bde1778ea2adeb0fac1d355d1848a090cae88eae87170cd41c552658eb24992507c685242d282e50b8a0b141d285e27684eb09be285a54ec27f223926d64da84f109ca26ba4dac9b509ce2a72b79c4f109ce2e626ced5eb1b395bc6a2c908aa10306741dc8771083e4202a39c2b928e55b8e00680052dc55bbe370943aaddb115426c46cf85c61b3ab75c58d2dd313b430d56e7832616446b056e5885a03e411856e38c120c3c07a8232adc322ac08e56df8b22185a953c40b0bd64a9c9dc821cadbb08dc1b49424adb717ecb6556d98e921472b6bc0a9022d5b562c89418a77358acb678fda82f310642fb81792771111616d8329216a111418256d38aa21262b34c6bd100910f6304919b087a08d2a37d46f044d42564009069211642543d45401a0ce44ba180c5e302b659a2025c021053e012ca00827a85fb0bf418083f6ada30e0c1bf8f4887033a2c1c08e7ead9f026c01b843cad9b08dc1f5821ea9731d64a5c880480f3018c888401f808e007c03c56cb8bb6185a461d08b11864ff2b64c607116d5b1e0d481b311e1220639286ac887b10f44405489887a5222a46c43d291951d621e94749ba310f46e84113887a) (ReplayFast.packedGroup 6 0x8d226ac21d132d10de21b87d1114a186a21cc9970a4210e44a0860b0bba161c213899506d221c414c896c887717f44c644398bfe10ea21bc437087217f426a48d989ca184a10ec21d126d2246a548887061e08c2300c21f07d6221c11896cd035a1804187488781ea221a447d3cf086a221e078801c843b08744d085210bf610ea3fec42d129a08c210ec497133208743fe8994843b4d5c10e47fd8bf6176c436421d843a247a33dc435085617c411882370372174c359867b0c0510d607a93c8843b24dc3fe81930a4217ec10e843b132a25040ca818b134225e421a88d8887710ec21c85dd10a910d620c939f126a018c21a487f8bba25ac45648778e7242ba436c43b0872215221ac435086e3b842998eee8ffb08742908937086e10ec2fd8555111a228c30b861b0bba1ff49af886c8ffb10dc21d85fb0aaa2234451861b0ffa4d7c3da886f11f91ff62fd84370876155444688a30c3622443fe9291273e050c0f187b510de21dc272935f11f521de1e2896490df13c4273898890db240c273898a8fcb13c4b0b46038ea247f2300c5d30cf5161e20584271c0514666a0940c8487109c1219232843b24dc10e89a1092e26642fd96cb1142220c28c438d84ea0e3210ec435087617dc20c85210bf6176c10e8883229d148624b89988a3f055cb2e449790de14843db8601092e265c4c089a1126e26742c392e310da147a290c601041617ac919814310ee1f94a1786030a4121be30084970f6e265c4c0899d1342161c27785190e862424442935f11d241f449b486da0d221ba300c86d126e180443bc7b71341180624b89971302164c2f2899d0c022632436c7e5132a082c0b792910f6e26744d0942f123e26044b68593078a1a743a28603284a223c3d047e5892e265a2e4c4f722fd146e0a19660892f21dc2d68995092e21dc3db858328f2268224bc51b092e24943dc892d09c2249a24bd35f092e242228fc435086e4d4a28dc51b110e21cc28f849710ee160c21a843726be23e424a869d0f7223fa28fc51b110e21cc43b8583086a10dc49284950d3a1ee4496451b90ee16b42c1851b10da24a228dc49710ee16b428d935f11f9146e2f592330286125c43b8583086a10ec28d85e10f6e4d7c481449790ee16b428f897d092e138c4c2449790ee16b428f84970f6e264224bc8770b5a147c4be87b90b0616c448b849710de41a440080730b9224a495480a90fc917264c787a312fa1a7448b8073021651ec974908b27fa4ed483e93f312c6050c05489510e721af418680950d5a356228fc8770b06147ca3c851f0b92222440487fd110e21cc43b85b10b061edc4bf8919092e054c27795332d2a2fb4a58899b12ce255405494cf129117262f188770b62160c21a843b0a36054c3db89188a3f147c43b85b10b06243449285c9092e21bc441886d8a321edc4984519886a10ec28c45c98a3e249427189268a3f172428f87b70f7225fc277899a8a3f17242f49233028637f443b85b10b0610d421d887f0a36147c2df87b7127625fc48c8749092e259c436906720b644c44b9487f90ee16c42c1888710e61edc4bf8497123117262f4923302863edc6fe88770b62160c21a843b0bc2146c443888510e623a448a887f120e125c2e4487f8bc224e443f897a922b1ee4882895309de253a43fc43b086e10e4071860510fd243e2f484f50c59241e48785a9092d19ce1c2867290ef26744c0869d0bd226043db89a10f72181c31694fd131a137427b859f0b52265448f91c302de250449b8915255a241c43b56c78ece15eaa7ec435086e53f24cec7b9133959763a4851e90af13dc8d84601887610e4b2e860110ae21b2b3bc5e90fa618b2483d0691002422c483907cacbb10d421b869d09c212522bdc6070af5593e0b9801d089e14fab1cc03b20e9470e9e681b123861414934d6390af14576002926890e310d421d92f30e9a457224bc435086e01cc24b47e5886a10dc08f849710e21f92a7ecee51e06483477754eb8d7a1ce4aee53538d3a125210ed35304390c063a48300a9131dfc4ac547b8bca178c4c854798bca10d421d92e30e864572a17c9411bfa24da96fc6bd208d148621a843b087217843a18520a55b10dc21c84d501c6242248ac605131921fe956887e8b93172430289148b9317842e445198e86178428c45c9886a10ec21c874325be1722a12c43b086e064c2aa53d780e20f040f44c6d880e45ba28fc51f0b82148a5b5cb6b01ca03845cc4b6b98da038c5b553b98e7257fa9d4c7390f414db630d88ab27ad4d7616d83ed06820c1c85a8039003943f6071822521fa4bba99fc41d26d948e620290f0a1cf1674979934d11da171443d80168cf71acc91c80a688930154237867b21ce112296cc6091a8208d2953c7a306921d143b08edea40310a41e793a8856b230441487e70d3e01c49eb83c726320bbc15a4fe38c3618642ff859b17413cae0d793cf03fe03c407a81729b33508c2ce965c9ad31b648234c8daaba4982151c2a31b320a7c79542a3853a0a8c6b44b19876a4cc2547c0f9065929e6b2788ea946753acaee427d80aa09f47f146b58d6a29e4519815b151d29e60a8815716311ad657d8a7902a63232331c6630d6a1912005c00b2d9d476e00596e2a1f7002cb63443d801610f2794c00b2771380e00596dc9bfb002c95348158016))))) (q (q (q (ReplayFast.packedGroup 6 0x41437d8b952d5e38424b3c7eb1442259c6478d1c92cf470c00092f11fb6109c3f5840912ce25fc6578ccb15b64c6c684497fa5e218242f4945301460284aba85d692cf5a0430485e91fb6109c1eb89670b6641eca2b94ae92cf10242139453014602844ef83f68fd72cec00091c3274a05bc3f545438b66113c2a1416b882a05aa458d091234e22c24b1c69f2629227606990de8003470c5108001113a004c6548963187a259ca978b3492cf5a3c54d4963913a470c20492ac913b470c4b1889d1442177421290bd198e2284400906912ce50cc4c0489d884a05bc85e87eb8fd622724b1c5dd0f76470c51093751e22258c2738d6901522c8c9fe880911de25fa4b1d37505b61024212938f05fe3b14391896327fe411a4b1c2db0e3a1c8ca3683070c6209ba44ec16f25cd1fbe3e488948e5f17d486f821b246603040af830f0ff90a1eb3a8f148003470c3dd80011a32470c14383d714421cbc63e4287a386288414387ef16ce30442ff8403123231cc0b78af3278e202e2d18c628fdf17743f7820b26fe258c9ab47ef9676491c397428798fa1024af98fb714422cec143872f8bba2e9c657880b12150a1e36c85dd04ae2034450890b0c3213b45c54257900227ca000cd191442477444e800107ae310ca978cae800322748ee84270446074c51090bd08663afc1f68adb06fa06bc95b93cf28260eac7389333050e000408189710ef61fbc0038dd50c6a1cbc40c80b304e23b3c12b8ea295b7332c1dc8cae913b47742ee940d07a20f5c1ed83b3113a2b9c56d8b0112ce2c3c201824d0e8a23a419a937c913b0f5c1ed840b0bea437caf592331da2057c0f681fb03ee034c89c806100c614847388ec71a9a3abc761829f08fa2272a06cb3b270f109c94b51dd8bba109c20486d91f6e0bfc85e90bf18fa2cec2028ccb195e107419a8745115a3b3c47195252a41258e273820b12c630bc8ee890aa6ff17fc4b153578c324f0c44f96c516ad3ac634f83c30f4131a6a5f8eb0972b31a45b380e5172947768ee93d0a5cf1d8476752c188062462956c2ff153548be3b087eb1d9d1f562ff87d51215470e1928d1ea13f050400e421d80e6536a077c21d01dd230e10e88c2847b087411e47c3843a1f0a64cc21d2aa1262e10e953a8007087400147cb843a1f2a44ac21d112922be10e88ae8c5f087431747bf843a1efa3e4c21d0f911f0610e87c08fd71d0c68443259562427c4bc87b912f22cec19287ea92a31a743cf43259a3a0c945108c8f081243344068ba7245e4aec4a843259fb6036c07e962b084a288464c8ce3131601cc1928ea1187d3266b1592a51fb603f42128a21286232648cd8c4299332884672955d011e18242f4807309de35543158c98a337109420482db2396430a64cd55d2142023c2538982991f50c462147eb94422cec4bc87eb020a5abc37d919b16ce2e8c5c58b9501ca470a3f5ca210c12109c7ed962b01b6514c00380a128a21becb578c6d13161d9471e8151193213a43f58c8ea45f332ca778cfca3fb17843a687aca38713bc3f5c0730d3a1faa828d05127f9427e4bc909f0f7225e45108ba71a3a4aa47db80a9188633f4a658dd707ca567c3f1519b9bf231a607080e318d1438e3158ee4a13f37f44bc47d78dda03943eb4e038bca4ba21c5c41d0715358e06b94cc99f302a4a1f4325a9420c940e64cc79e2a33f24c8c991167525e64bc8d189537331c4d0c77f133b546c768499b8bfa2a6a4ccc4032e09265e07e8934932b437c42d9181018235043fe499199fa4f14621498f8ec23ea24c6c49d015255ea4c5d2bb1955262624e84d6930b02a40a187390d7a55ec4bec5bb2bcd25e668f8a2112f22ac24a4c4e7129125e64bc85a712fa139c67e497d8bba186c4be88a125ce32ba4c0c8ad183925fe4568c9892fb4a444b549798bba2cec4bc92bb195e101445088a5100241a4414943327fa1eac62180a90d7a534c1848bfb0496339403883c7294925ee2fe8cfc92f35c0467e49738bbe2ce24b6c6c52a7125ae1b285b71d8d259e4568b0092cb4334450496395922d9c5ab88b3172925562d3961292a701c41268d6292a3240c657494f8b4e4eda4a4c4f119f125062ee9675123924ee2d385dd10dd24e62d08743257e4b8a49bc3ed256d0a469c4829100ca44e2498c69f26f60f0c9bf492d88564b6404d919a92531b349ae492788460f3c94b484b909644c2492c4eb29fd247e83487a692334b948718922922f1394b1740259002009248ac42109ca03b4b1640b78e724842012c21d080a179484582130266009405b491384d24b04b4b486d85b65bba290c2191d4510ee2f688f1089e48ba10ec5211226148421d821d0a42177c43649138b462602486c40d05fd24261b59058920f13e499649038792545247fc6ed08424e1a24bc151078a427a10ec497043a2662438c4270c1621c494946698c16070411c421d843a24da26ac68311f61aa221bc41909aa19a421b801091fb06d44f380d38182034c00e48fb8cba196caee421d843a23ec2d385a3122523ee10e816f0b362652300d39d019a17d410d815f0c0121beb3a861689ab00fc8df93372bb910e628285f10eb220140bd94b3287d10de25f95dc843b125c4cc8937043a10e426a89a111f225049af87b5121221bc4c680e3086d23e63059293084e279c9cf88718016) (ReplayFast.packedGroup 6 0x16402e84b522f24a1209bc5052b6212d4b0e90f5026e1d940bf83f7001e0bec62782cea6d74c7c54a8fb7085e0f6c95685050f6a10bc1ea83db1aca1b642f6955b011e003c02c805d22f255bc2be41d7a526075a98fc3db17163b1a54ac60f09f610bc1ed8a95255b5134082860b06d2524c047945a952b2a542828fb7085e0f3c1ed945d1aca0354164808f001e016402e91790afa590c9088a17232a4bf477f513583ae439e2ef8a678bb62cca0ebcec72b62290405485ff0faa186444f88a120ce20049568213041e0f7c1fe822703ae299a54aca951e87183c27d4a959f6e0f541ed860f21ce169c54a84f11d8928f651e87d5226928f651e8a769e473c8c7a182a11f452d8698f80e116c14c7e5ce80e516dd462600a80092ae619a2152cf6f1f460a947a14e4380c2015c1694c5d884e182c11a8de9014615720f0c2db08124c7c82341dfab8e390c0f081df1a65316612c947d2145313e87691890af92d9653b80e101ca28fa51ec61b113e419c51e85ff2262313c62c8c3d18b928f651e8b64a29317fcb39890a96db29bc2cc8a6a93031094204918722be26048688807229245aa4c0c42505b653648c3800f13011b4e89186d296c3038c6384a3d96da2d8461e8a3ca6af0b7c32247ada6d61eb29a5c493090e367a999c5df14e61674b0c531b802e21e4a1143838f320e0c3d04e8b9d164132932c5ef24c94c562e69436a61f168c5094bf78eb62fda973c5050aee019c8e052cf8b8a248a95ec6850af94ab62cd8ac712162bc2950cacf12162be2947c5a316394a362738c9ea4f73edc594526b9436137c50949c7938a137c4e352698a624eca917c5a3172148ae2d18b86a3bb177c5a251c38e8a329a8d7ccb71a2654cc5a251a78362182c93491aea34b19843534a1789ce285c2788cd49d5f3abc50f513597422df45d88c3d1495439e0c18e3b1df213b435a4fe582e61502757c9cb140a557c5144e11992a2c7c0ad8cde97af2f5c061801c9bb717fcae54d15838a06f400e4cf78bfa286a663c5cd24d51b7e4dc8a1f140a055c4dc8a29143e439c50246d38dbe1b4c3224bd797ae007250ec5dd0bb62872655cf11020921963bc877710c932a627d84c3251e131a647d6e10c3531ce3a1851c955b2ab432b96791fc9318e27684e719b130f60ab90e6987313c42738d02823f186c455811e97ef1134b0e4bd7a2f644fa5d1d1072532436252fc1b514bd034605f80d0972b169c5504b8b8b36169c5554a998b4e166c54c4b4b87e60da48bd4b0f8c1610b411b8235037625321c4c3bd07110e1e13a838695e717742fe8a9b8dda184cb0490ac94bf06ac00e4a5391460f0c34f92bc929317149a648978dda2a820bbc60b084e08d40dd836902ee45eca49835d23991fae96191c08fcb00043db8d190fca0a8c44b47e580021edc68c87eb00021f949ba82db081a4e3cab247e58fd60b6c861842500021ed43db82a314421f9437094428fd700043db82a3144234643da840d0fd60bfc3bf8b3b0bbe3b4468e8c7d199625241ed8bfb04ea1a7c9678eae929313c466589492d023afc5d383830c7d25265fd83bd04ea1a7c63447eb8f6a10343f5905b12922cea3f5cb3b0bbe347463e84f119962ac42d396132c2e2e9c4528427105210cc3f5894907aa2fea3f5c3bf00e21faa3f2caf30fca2cea4a4cd1d09e21f96657969d156114b656c930f06ed0ad612c90a306121ebca3e42a385465a3c00082a3161e28843da816f0bee218c05487b7056a4e7c54d94d703f63cc476342b597163462151c0010f6a3edc000840d14421edc29682a317ee30f40098b5719510a8e5108949161e000451085f710c602a43db852d1f6e1f9415a840d01820a8c5a58a7d14a6297c5abc24d0a412d2e0548b4b17f50a8e9cf85f71bb64a4419d83c9051616dc59a946b26963ae494692a105462fea3f2ca9b2be62e9c68e84f116ae1f9455842b581520ad468c84f117462abc63d8bf900e20bda296c0010f6e4e7c2fb8863161e10345108927153634742788ec512d612a4a2795dd0a5a56225c5cba718fa34742788dd2856b0ad468c4b67801e00140c242f79216038417b4b57913e229483387e7023e2ac4898807117ad0ad60548bfb01ae0ad46e98a711697169c9b642b594862e8c5ab8b4b2c2e0ad44524b3586ca3462587cb0f0f6a0002587ca211bfa2bcc5878ec495e725245798d14961f37f427d4b018b3e1d243d0489793222882128c59b18710346068801c849f093c12887ee8f8744943e1473d82961f2c317873d09fe1dac44b4af389d233da3bac77524f52b6e3a48157210527ce37691a493bf01c41e081e68dbb0d443d046d18dba1b443224981a1a20d1a4bfc33507722d8a0b5c42d05b610540b589670ffa25341879135046d259e0d3815f2ca11fae34f94ba85fb0ff410940019a3e00043dc8967084a1fac8e18a2105fa42f46478cab0e8a518c61f49438c6a48aa2a1c03504110bf64bf8967084a00048e1840905b64dd49c782fd01aa48bc2d98a8721a2201c3af826f060e12e425f894285fb1024861938f084a4dd416d9047060a1b7c17e931d25021cc42a1922e92ff00043dc8d1d238600043f589672c564a944bf8c8f144125fe304962b1fb603ec187842508120b6c861968101aa52dcad786ad060a59dc02095e892cf00043dc89671442)) (q (ReplayFast.packedGroup 6 0x20c2c389b913b628a44d2c941140921964dc89db0dbf584c504458781062d440bb87b50c16161c357c9b91452281495d89ca8cd31a142bb41c3a712070a0bbc17716a2020ca1487b52bde28745068bc2845b19a44fc417781062d443da86df02ee416c11641c588120cec63682df22f607144329276845b28745dc89da82ef1b7c5f18b510f6a020c204860b084e4a4c9ea823506d210cc9c48177134a1abc38f822d28851abe35795d697c72d443da84090dbe0f5412c905d20b60fccaf083070eba1c7c6bc46df81062d443da86de97bf0d8c81f4bd781b6062c78b4bc38c2e27e444f90670cd3286c89789da84af4c4c12b41c3838638343344bb9941226e44d8961296a3020c3078a0b2b052bde3bb9344918f2814a9989ca81a3506c16d82b7050244549e080d1034a1b323dec5ed089a14fa17bc7770ef20bda1a1d31f0af9035e8bd83048107035c16d84250f7a50a40418d69150e1ef406b80831ad2035420482db0db20c1c05487b50c1e0d0c7db937528521094193871d0e3245848ac836100c61a3413795290c6a1d8c1e89251208a57ec4638619155a22848aa8be28ec70b6cad2468d87b60b4a041c60f01ae1ef41a1942901065a6c0309159059f24a482340838c1e035c3de834326ea50a416d83270f7624a4ab2904707b6456404182ce8687109416d8409230e457c3b18d690db21c7406183070d1a0a2e145834307ed1a3634694731ac9097616d825d05022bdc4534763a30e457c346937505b610243dd8807125243448579565208e0c1c3b192b12ace0f6c14080c328e616bc0b98a5f04092bde0d28bd68f7b035c21282db0812183c4949047060e2bdc86193d520b60f3c54395652a521eec38e82a50f792bde06b860f1252411c06a82db08120c1c21290c3161e2d4415787b515ee139c5dc4af795ee2e725a8c929208e0b6c2128a8701aa102418387bb100e510c13782b722be45845a895808723457c1c8890097770a349b54bb9a186109420483dd17720adcb4d871d1d892ee616d911527821c5c5434b51884a0b6c20483dd068e4344b4d8a872b092bde5508d051986169c51ec5dd2c25240621282db120124a636c918a8f7b430c16d84092332466c97a839727b24a64b4d434386860a3449446b7855e0c12357d5a9228d0bde1ca9356854b172c8e441d787ea05048bd41378dc2429485740d78812183c06b81052ae651343058427026e13ec36c949316960c2a09bc0d7020a109c305813703ae45c20e3c42728524f541ee843281af04dc204860f01ae01b404a9429038e137427d86d91f6e1ed439286b705fe512c17b91470d5e495c05482a50b06047a152c2a5234a3b1a357c03307ae5a1413784b78c6a434a17bc4090d5e0f5c51e42a5854a31945b785a318e21a8c0718e2a854b1f5491782a4838f04dc06b8095285201b4a2e80a91d8a139c2768b8705ee318206bc1370c1e4a4c6b295b109ba13ec25480d7096e12d436c87b50e4a1c740e395d70f7a57a4aec8c650faa3b346f68ec309a62e1a0e3cd6509ba4a4c20490450d5e28f45e281c707ae1f548ca95e90abe3b1a51ed0452bf61abc5e286190faa22845a88257157919a60e194dd0cd1231e27384ed17bd1ade9708d6b06111abeafd90450c32228483486af272a2f0c3ea8b508d5f2ee43ea8b4685731d144a341d7aa0650a404a41c797761f545a44137881204dc219842707e64dfc0e382590db241620e3c1c7026e102421983f107e6109c211937f0f6a075c03688c718c63b1439187250e3a50ec1858307018612d405482b90d5e003c041805d02fe28f42c1937d0d6e5a8c2ee85df15ed28f69428dd9171628f2357c105011e2f5c9c881f902e61d8435741d7838e04dc204843307e6109c211937f0f6a04146b295b109ba1c8c39280a9096a50ec16980d5200e57a4aec86b70b06313c98b81d7001e05fcac941c7826e102421983f107e6109c9bf8105038e096482c83710e4649646b241c7826e102421983f3084e108c08281c7118e0164a8c81ab17ad071e09b840908660fcc213842326fe04146b295b109ba1c8c39284b5096e50ec16980d5018612a40328a5f0aba071c88091350a1a14fa9bfc1050c1e13ec50b8b611be9231e12d88c6a6fb186c4558116a6d71de41d6531f8a161df2983c25915b2428a956c50525424a3c04752a1806a00c429f528f80b2017498551a58bba177c94751958b4e292a39bc50b0e6d1ade30d889f1142419c40086b6a2f309642965155a0d220049fe9306999b441c96183ac952b5aec6634815837a333239bc7770e6d158616991a505950b3e16982cb0cc2475209bc3d5085e04dc2c18815152a1ed42b084dd0e461c941678fb70bda04148aa806d05860c24054811ea2ab160c26e861b1142200444f90672b6202a425484b50abe57a4aec86b7a5424ff410983fd196d158654a8137102a10bc1ed92ad1aca474c35b85cb0ba6158476886d9098246ec63191551df51adea2e8d65005e0f6c047800f00ba49cc8e98505085e0f3c2c08fb70d6e45e48ca956c952b183c27d8a171d89205609b83db05f7183c2de42cf8812182c9498369046a06eca26917b102904de2178fb7152a4c7c9b587230e4a0f3c1ed8409026e04143058369046a06ec40a822d87ea08b209bc40907aa0f3c1ed955b026e0b0c0478309001e) (q (ReplayFast.packedGroup 6 0x4d7c59f8401070234343ac88050d7a268428296fb1a0233a489884e10b522044a3788c102864c642a08545180212ac25983d50aba3a32269c4cf156e333c659935f167e0544b7d9131109658a4406878709a5133e26794cd156e0f2419d840d166a34343ac880526ba5984a2a865502d22f8c170801d27d6544a59ac5f308460f2494b8b3f06765a542d087ff1006419c44587cf166a3004a3583c723312cd6b7d833b0caa465c3b3818b2132089468c80db2315133e59a94cd167e2adc659840d1a02133c68c8b571a1a1b6c5b183cf180209acaca4b6388462ff25abd6fb078a0544b4a874916c61ffc40183e320ce2104114937b01b630041e7918a966b10344938cb316ae3002386c5971669134e41f8496899f18141e2815107f6064c2cb95b50cf6078c1f185c10fe61fd43fc90671116200441f88c127c2155c2aa820d06a60d5c26784d305de1e1438654dd849a2d32a3fd47f16f1536e8b3936f09914cd627096ec933b463c99a932092a3164c4a8473d8efe26746674337866e1cf2a6bc4c5098e113ca67c4a30039533663f88131a01316e62d8813197d51fe629881319354d8634e84e10e2547e68fc83b084bb10642fb936104b90626a3f81892b75469e8d393cca97f050c39c85ef2ac13cae04583d31e5552ee05d86f714be01fc1034f27849a3c9aa15c7af285552ce37b8128a6430ff4aa752d5a5aa4c848c754af80fe0072a54c5b5040552960b0817100391b9e37486e7193122de2d788b6a91713f42c48300a8fb28ac0ce8a30a8f70ffc2028a2e98e713f4639535987864d62183c60b060d29a65368a6929de269a911c6071561428e2f38540a12b101484a4ad984b2428c62c922315b151e6ad69624a8af515c2315473882250b40b286b3043d45e615a967f22f151c6a4482a29e133b448558f090f163c32811c4170f622014a904ff39fe6408c2448db8a8bb443c1bd95cea8af01e4a2b5459912e29da6ced4411fce3672a2bc68b220e0cb214bc297230d1a661ff96c888bf1a6434e845ea5d304cc461467b8cf64ba23a8c75125d142162e09084a8a34c742e09612a1fb1dc4b3347ef89ce43f222cc45908b61fba9aec5ef0eb251aa98ec41f0ee244b249ac2e100391d460a883c528b119ee0a89458870f0b6419a83fb049a0e1cadb88488c0710d433d80f1126a180c3a883ed018a1acc6a093269c830f0472040bf8856105416d80be948b17ecb6f43cb879629121c5c1950ee20e2a891c07128e10e1e20e8386856f0adc98e4b81a0d220045c0485585c245ba36bc49d10a91b361fa83ef06e909be3e7948a817f02fc89186d70d9a229ca7b40bf85b610ac20a90b5017e09bc1fb832901fa4d72a1dc76707410eee0c981e6870f0eec1c353458ee22f7297ac19526894b6621192f517f929360ca87710aad0f9e2c8955685e70fec1e0824d149a0bcc05483e725b150de1e4833b28d542268449232a85f522458a54258766562aa0dd4891985504e82d8c9ea81b52245c2492b8e7224aa9ffc0f929ea5b929ecd3db23264e7a9e0c77117094ece0ca819317094ebe1f8930492f717ec4bd53a988425b9a9c0c3c904ad4dfe0388c8ea6d721e4826535789e24f0a9a2c0710776079a490c92111414c96992861aa63f09341795313877e0fec19a81572a994b8630787baa34b1bcca85518b84fe4ac419682e3231648526a7c8a30f9e229446093190d3e0f1c35e91a4874309fc9d583a90316353c1d0516f885245ba147c28f06594b66ab18010a39303cc07b801ca34b4ea4aee51998e724e028c5c7790de9462620595b323021aca8bdd05b161126663768998a2e34afc4565155883a20da18bc41d04ea0c5a89ac5a30c25253e43c894ea1a70efcb1950a58bfa30da822c191077e51ba30ac5fd0c29401e13a8b829e2f08648a34a5d8b4e166c52e4e438b4a31920e3c25b038d3836b098cd284933e741248e0894d7169c2d18a6a9af305a40be801c9ad72ca48978ace991b2ae42ce8d1098db0f14b374c618b3a33d2627d613198521965b08864893707c4646434f89de126a11ec02b069d014e029823c942f285c505449787fa125a48bc5852db523f62fe89168a3f168428f43258f460c920d5c1ab11f909f633f827c97c7108c6364bc388564b625dcc05b2c81267e04187e48cab10a44cf444b8caa112a35bd0c305b6109420486b696a307acb5b4a1d83fa5b0211ec67d047928362c893ae92570efc495466783a6199a4a7c5df0c2921ae076894e8ec71f2c43546af8bfa2e722c3c0ed154112962ff966d22610c1e0e0823485cb1294172428ba01a40bc2388ff684bb09c401e8039002105de16682d30066023a041c177084a0b6c041840916a21abca148d6901862a1c38c825d07a209bc8af915906c2390c92889e284df0b6c145425da85235a416d8425150e1c6406a84090db20c1c9ba825d22c2456419383610d1a09bc31a876284bb35a406a840905b61b641839375084a457c12e858707ed1abe0bb8b510db2109416d86af28865452357c08302ee2d4478887b50d5d161ead594d882ef020c2c3942902ee05bc46d89f913b6219498795c890cb27e44ed80ed1435161e5a887b50106161c506905b135a28a42ee8864941b28342c34257a0d2095a506c4272312182c204929306d210cca49944d22f61ada2c3cb510f6a) (ReplayFast.packedGroup 6 0x4174970905b052213e4213905d14ae416c54582751e82137c54b41e7884e101c2fe85df0c1e1eec27c843307661b5c5c5861711461fdc4ab860b046a0da40c581bb03ce23c459a49578c1e25aa36bc407084e10cc82d84f920ba17b436b860b060e4a4c11a836901e206ec0e08a8f089e05f436590eb289244ea36bc5df0efe3b444ab8d1f15221b5c8a749578bbe5b5445086d711671dc466946d7a0d2200427c840527fa1eac05486bd098a4ce4097844f06d2024a2acc4012d2a58cc400818b114208d42fc801688af182c988929302fa05a444343e1884e416c82e8cc30522517c5f5431b941a115c18d85df13721ed451386ed09ca413445088a5100223043da8a270826177c2d390ad13c60f541f0917913d50f86b4a960b2cd2287a18dc4570c1e22cc18d8a650106267c85787b50b1e1d6437d8ab90b6e225c7d3431b88ae1ed42d386fb0bbe3c544508883113e20d4459860f0ab20c6c041899f215e16dc39c8f070dda5044688431b81ca139c45985fd189630ec376933307c20f7c18d455989ce1d6440290af0d7a312c281c6ed2c15115e22b89b9145217f498d8a1f080a177c2d38617113e2284445880120d24ff484587ab0f5202a40a186bd0e72519cb308a1314121074281899f08aa1562281c407080a27ac16c87c706664c145c083d524a5115e2ef88b301ca3c5444f88a1106a4b8422b8a6515761b64213906507920f54a218a8b14ae0b5c99f4457a5c2177c78a88a50fce228445984570a0633b4072821c8a07109c4cf85910db2020c2ef860f233241942f694430b760b7484a85d128a5115e2ef8f15114a21cc4509069100217f43078c4d12ae101498d93fd21161eac3d485a7187602a405880ab0286051435e87390e76519c61684432b7e115422b89790f96182c88b85030dad28365068a1b15421ed468292f50b2243c297acaa11436267c61b93d1100222848938cd8a1e3101c2fd96d5278e22844518c370fee095c1e483d519864bd45f54a0d9436340c55084f121e234145068c3727a220044508b950c3528364cf90af0e721d6467a8153141943c650d84f1080a50c46cc8c3719ea267c2fd85912daa43c4b0888a1114a1af439c880110e64ff484580a90286519c186844317d60d3c66c5199a8322284400820b284651ac8cc83d525d551ae20285df2832228483487a90e722004845814311461fdcb108a1f17ea598497a8cc4a8ab16442c68a96a88b13b49e1543389f2033c9d690daa7ef169430b5263819e1b649318e7ea7d71dfc7688c5f0ee231f29e6c5a70b1e29c2988c5f326214d76043812e9657163c2cd8b2aa697310c3b88c24a67b17f459453118eb22014282838f21d5266e2fd899aa61b34143768d2483af033c20786d903ad3dc616e913e860f103c36c92f7056a0fcc16e8306836313e4adc41719ee205c47b881b1010a080264ec4e719392c9627884e716494b662738b28a52b168c2cd8cdea34f00bc8d04cf189ce33c2593cc3527a22c9a8cccc3b28662cca8c5cb452e022ca28b6cb45189a4f44514461589ce1852893c5a52dd1436e27c80cf0db2523473f47658eca00dc0188128a1930d541ab824b02860b5410486970b061e8284fc4f90259048e212938f2b724b1c1f7871d0245132e19a841d2b1e132a7b2d081109a55da79cc5ed2c9d3c7687d816311e138c62d794049b7313e4ab44db7810a07dc84f4daba352536a6bed2f30e9a056c86d4d6f8352556214fc29f1ade3ce41538f1c8da3368436842a1801200140e8429f853e0a841568d7c853f3d9414f8dca9b4336849a58ff29b431204246848f1b4534ce6dc8d2708f636aa368cda11b6d14b66e2903b054e3d8220bcb5929ba2de21c0c00727ed0cfe1c086e1082e033c85a87b52a96535219ece8107e6105c21941dd826a45b20ecd5c503ba38c40ec8d32856b031ca224259ad7a0e9a0c0d309082e09641ea82b50a5a031c144833d03010a261ea931107e641720c0c181100a1d6415a930d0dee0cfc04086d105124cf2863d55d0ec91c360e9870ca15708540a194a886db081c1b6820083af0c24185826307e60b7418782350462174407a94a503ad42661b58bfca10b18c4403946ca04717bc811507fa69e2c027b8d3cd1e26221a7a4c1ff1e3f022c94a4ebd882653121c0c7b50701316e2d78505234d21261f696f482c70d040b1932687131f1c424838897c316d41cf4b63a93223c25abc2751e91134e27c84d2927f13148b3893e966b01b40974a8f91e2535a269c42b086a08c4269812a8a8b05440f185450cf50e061c08d2093431ab452d485fa352493c09444cf8d3e0f0c267484ba192449c547465587920cec8be86a910be1a0ca0f439f811641fa1c0cc47073e0e04213905d0caa1cf4b5381c30df61a048638ebc8d0353ec63f4655a0b60e7e1c0839f2852103417f873c873f17cc1c0840d0caa45d4b5380f92dca1cf496c81bf03720e7c0d0839b05c623c47689363151e1bd449f86810f5e16ec5f090ab1e19195637d8c7f0dfa34022a2d0850fe5134e0dc88f08703311c5d584d307024dd4a6644d397560e04269840d271e32cc600869f2b2a4aac76444d3881a134c2f993631966565460044d389a60e041ed947f18b60ee475f44d3921a0e02267cf7125563c7a1c0cc471756134c2679591156e333c0c883bf0be6)))) (q (q (ReplayFast.packedGroup 6 0x4fac2db833b07921954a1587028673169c20084270c164f5411a818b18be434c63b42998362315408981b114ee0ce49e682991f6e27e49e6849f133e183c1af96a90f751b2619d83c9260a320a1afc8a11106101c57c85df06be0cec1e4930518ee320c43b941086bf227c44585fb18ee266c62f429993f20ce414c835f093d193619d83c91d79127e30d84f115ea5b5463d435f9142200457c93d118290ce64fc8083067232045c08c148673101c10f8af8860f4f14633411383620ce462a8a770f6a320c82d93eb09f212ec82d842720ba0a4420384330c1e182c9498307046a0da407881bb038223c40978113006600d453584c50d961c7c17383f706be48b42de8f2315a2523c5de4339836231543da8c8314ee177430787b5067225e414c8a451142127c36c8af920ca0f249f5449f8b2217ec1f0caf913f24f1c60a429985320f849f54339880e087c0418af913f230549e28c7083db269c5168a59278a29b20f3c63d2a5906c60d886fb03ce327c37e8cb4836307b419c81e7286607b43da83392852109c0f3860f26be308c65b8b09080217740d8849f07a2146649b82fe893f32bc3bf8c890ee214620d8d35f16121ed465b84f9084e06c49d690bf01e203241f68891093e4d1c653451999122f4c1488b56893f13e4a14842707b606c49d680f101520324448830f21550ce60f6842703ce0ce4204843308bf13e486d8e7f05864cb219cc1ed0f6a079c307833908be2c2465785fb150632dcb6a931b09f222842638ca688bf07b421381e70c164f54949823506d213e407881bb038223c40978087289600d41ee84c50e3e117c5e94339a6be07b203ec5df0bf613c430c88a511821bac2c787e7113e21d443d80e50dda379c30a90ad0e221c3c26b9335015602c4892807d0f8619342e3849f0fb622d445786c90e761da419c872c868f1dfc1a341ed83da020c43381e7084e10243f2843305fe57ac1a3ced10ee232220f6c1ed03ce281210dc735068d07b60f388672852086c0f687e5161220ec28c41ed90ce50a430782a30f764e7c4f3858f2852109c5fe95eb03da07ec4b8913900c63a1a10dc7b5043514662fd85188437079c9468867285200042fd821b03ce2c2428cd3c31845086e43394290816109c4b381e70bea086c86f92330182034c28c830f22720184946840b270e0f6c10c8bd31c2a1c94afb4869960e2b94b688b0490cf079c4348a051f6e267c2fd80830c1e323c65a8a831612169c27896170bbe227c45088751106219c85786e10e72504465388bf193d219e5419617114220042d38b090bf6183c65b88672c2248e4845898527f9323e7db899f15061b6458487b50bbe5b5465b88a1114a523c202880120d221cc6538213042241f405481430e72519c64f8c9508861154adf4b8189e25a649e8486983ce21a4588ca0518462c249e28c9e949b2c1c9e38c2090d3079c5418a0503ce102c10f82a30b22437c2fa885b018248cc28c8868936b464c5b3897090d3183c2dd8b111929219e65b8b091b32329a41dc4f119391a6ea2696248a33146426cd5012271117e3e2924f24a10c6627286ed0bfa166c491889f114a20d443a88c109b2582c18c90ad0e22135c02a869b0d3a117c24f886910ce107445a89f30d910e3634f838c862f0c5c41d484d898e2282281c4e50a05131e2f6880120d2422c9fe907d27e6050c05487390d7a25f4263438d8ee20ef41c6884d0f3d266e27e8a4c931b09846f748f989ce039426b48c59e2a2a6245fc0e50dae1bb44c684d6917713acb1741e7a812079a42cc77114110c6e2fd858f278e4d2a18bc87b10b2417c30941e783ce0c6c9af8a3b26be109c82e860f16522b842d383c7118a2d0c37684e50d3e42b457988bb117e2d1441a87cf0be62a143d08ae90e720c5ca1b8b14918b109c82e8ae1165213e482d8b15052209d47a0887189be2c7a18dc1e70635185627380e52dc2185218dc60f063621c451d929111f217dc9198b8b155616dc55881430f6a266c55089b50df6176c27e936515721bb446288a1114a0f5444188c11fb253e428e4871863621c44e587b5168613c4b0b8b35914a1f9c59480e5043a2c7a438c7b50c1e4a4447c8b8b0b6e437c14c82a30df602a41f0877f10e2286c5048a270dda1dc482148719da21b5c3b88cc28daf139c07293bc86370c6c203860f14762aec9488b8b0dae087c4bc46d78bba4a4455587431f6e17d4532942d2bfe050c9c243e1884e0f24ae993c886374b8418d83e101061b647db80011396164427380e526fe2b84a6980a90dae4df21f0c5fd080e2cd410f83e10b4e21c259ac60f0002164443885b70b223b1a438d2911396139c0728c8f0daf01cc58f43e187c22ba218dd27b080e0c6c594821f8bea48cc438821e87c32d149608b32863700042fd831b1a0a33d49608c3686374a4459441e78636177c1f081e70dae1ed4213905d118b295c55c869f112e139438888c510f6283454b46d78c1e1ed421386d7150b42bc37090992c351b5e3da86d709ca137c67546d7884e41743da85fd0bbe183c30c88a1114a200446086d708025a541088143150a3444b268bf4950b109c82e87b50df617cc3ac88052cc20a445428eff0966539a542c6ed180a517c66846d7989659345db41e787c20c6c0f386d6941b17f426f913492d74b8c54246d7884e) (ReplayFast.packedGroup 6 0xac43da876908660fc45d886af0aa6185c30c922b09be2e422a9c8a1260a2b3a281c7a30f7510e65ce86ed175d0ac630787bb07ae0cf4932929505610dd600582068563491c932870f0d5e185c4508801159e2d7cafe8401015208440a183d724ca101c21983f11e920dc41ba92870f5e415c2518a5f228a021409440b7887248bc92382b10f6a1da404186af16be185c20188a1123241a45d095ff0a0a16bc05b42b18f6a0ac221cc083248e2ebc4ed8b5f159e13c42ef943127a22ec4400926511423f8a158c08313b224dc5ae4257877a044c12b82b104ae13e418ccb9d0e5a2e42158c1130f6a2ec4525808316be100c2ee86af0b4e185c45287e712322e8415889d3170e4f1c2768073158a33e408f42b193b6219410e8b9084af0c649af84390ed2101c2818553148e2d6c5d68acb019e1b2c5a78b99171a0f1c3518a0d00ee2284452825727e220a41e4824b200e0ac22a9c4390a0618bc3578bb1232a154c91c8b5f173a1af406794d315e62d4a365c3d515b118be9af8769157e2b3451585a7019e2b142728af3209a2af445083d529a641a4b1b8c588a0710e45d7935f0ed2140c4b386cb173659242d3862f11d91b2e17486ed09ca413445088a520d22304388869d0d95259e51f88fd1491140e5668999158910e65d784390a065aa45af45038d5e4d7c5208acf0bbe185c5af8b9d114a1bb427288c1030242b45a94439a6be2ebc21c8805232a1af42818b9c88731abc5208acf0bbe100430b8ba1114220045398a4a86330c6421c4937959a4f145cd443981062d7c4ed86af2de64f0c5674319a5c210e43d18b9d175e2e844328318893f10142ff93b71ac2185c43c849e8197032c4cf48bf89da4522448c5dd0bb6344a433c0ed186d20ee2cd8cf49017026c00e47c387e60fac97b899e8ee713e493147698bba177c5664741825e04ac02b80928e6b04ac97d812e8e5b137c762470f8bbe176c56346e98bba25ca365cb5521222e3a364c4f10fa9039e2cd8cee804b177c21085ff1ac24edc30b804f01ce22848348024816f05d405b4025a1220092349c5a71469195689784e5277d18be43d861b0aa713942758b8688b317b484a43df8b46453a1dec1ed18a90c1e0a186548513161427e814b0e8211643e585530ee618ba131d0bd07e20f5c203860f077a336c04585b52bbd07b60f683d7080e0a242ee811316de17fc18383df02ea1a4c17f90bd07e2106c1b8837527d6098c39c8f130b5e52ec101925703161af49cb82268d270f5c0ba8407251642f49f583f10b5e156678f907a87bf17fc2ac80cb07bd15662ff928b217a4fac1f883bd07bf2be4202891918ed0ef61eb840702da47347a480b9018a297a183c559022607b41448b6f07ae101c183816f07be2b8c1de85a318150ef620281750bfe177430b889f1142419c83493050f520cec39c8f6307790f7e5b7830707ae101c3d183df0d26160c2c785a3000214144f78175016e518a349c4030bfe177430b93c711422004834930504261eac199833b05da27b420f87c687bf05bc5b785ff0bba26fc1ef8aed0c2d0f7e0b784070bba227c450906720d257fc39c92ff15d653bc57743078bfe0c1c60789e50b3624641ef929d18190c1e2ff8403123227c4923830715e1127e02792e904210a260f6811316de320c24f87b50512101c1f0c2ff27d50ef62ff89cd278e3044a1c8c0885134e8c93286930bfe185c45187cf113e419c1eb840707c22be436482ff217a0fc420d8289044e320462f8bc50d3e0ef463483850f3d1b262ff86171142200444f906707ae101c60a84012bfa084405481430caa107c62f833b036e3d2232ac3d7080e089c114818b01b607fc7a4807f010a0fd489f9474893f1954932849e87c317fc04183e08d27177c2ed8af08cab163c405449f8b3631da19cc3cd036e1de41d686930af90cde34e93610e221b0436186e9066e22520f6cc5502260ce453b85a70f6a07b49af840715f2177c5b785ff2c26185c45086c918bd0ce60898a7703da183c5b787bb26be101c19c96a9019e1b8485781812c3604dc1b5849f0caa2be46408c77178a054c1e3869f1ca50ce62ff85a726be0ce43ac849f2cc2050c57c85df0c2e228440095e51829127e2d38af90bbe1c3a19cc5ff0b4e2be42ef86171142200460a969518ed07b624f83390ab207b219cc3390f6a127c53a89a716de183c3658a59010650d465594ad279a358c2db8a6f16ca0dbc3a18e2e8d971ed453a85ff08062464537817b14d617742ff8617113e228483390692bfe1ce4b308a68893f2dbc36585590b4e127a365c33916de1b2c48e889f20ce1cb44cf886527c11cb6365891d114241a42ff872d06760f242ee8c15080657fc48c8739232231da396c6cb0b4e1774387d61318bd1b2e3da8c828977064c2d3945086732dbc19c84bb0ab3020c82d93ea897729ac24fc5ff07c10ce69488a7706722dbc2ff849f002e186c4f884f118e9127e4fc88a50fce2194638821d18c9115e43293b686bf183c84643398b4e2db214cc10510ca37b20d8c3d1035e0bfca9e8f2b07da5af2089c1b10226502462a41138362044c14c8c5525c229dc25d842720ba183c5428af906be169c19c8c1318ea2f041e3855886730ce460a435f884e4174203880508ae4fac19d83c928550ce637d842720ba101c30785a70672)) (q (ReplayFast.packedGroup 6 0x212c68e94c317f50bee3f2860f0f76182c1a4809d133e3d0c94980fb01fa0fa4203821f0576098c77c860b0692027494980fb01fa0bec1f4cd7926210d0e1a1857886cb0dac021431786524344403868b28010c5607c842d05b6103c87b80cf21261112178c2db081e4f9a173cab909ca2a8215dc9b114ba2a649e2904e856b1414178426384ae289c5a18c4b278a340a12bc4f109ca286a0e4c19d1d39027682d809c83031d748ec968a82c32d944d1413d8bba177c51c409d813a02ec2a483bd0226072c09e8a4b08422aec2ee81c902c214440c041c98a92183c94885b706ca072473c413d8f6a15243bf81cb0c1e04f412b92910b6e0d9473c8ed10aa23bbc87687bb0bee51cc03186fb2b99095e5258a3b0bbe163c2108d6103930674545413d949604f4833889f122e2aac0e49291147507262fd85490bbe506430c923d09e226ca0c0c181033a25820e2d439033a419c44f92ef2c0e1704308931c830324445448a310b1e177424f41618a920d940b08dd91ac22284a3e819d20d225ac5444161922e17ec2a483650c2e1774554413da872242c4d5409d81760ef4089809c818b0ccc1f4409d8b22101c2a4860f02c24ea42ee85df027a108c1e480c5267606043ac87bb168a50d404e41818bb6177c2ec9233166504f60b0813d25224ea42ef84bb162904f69d485db0976331204ec3c9067617b4203943f02f6526c8c880c124862f8c35c809d05ce18ec2dd91d92d16507c15d80650e4e072425a813d0a7d058682d854903962e140ca8e70819742dc18a4023809a008a062c143084217ec2a493a903261704a37912d07661d9c93b95ed223902ee01280b7080e044c0b0899f0f6a03141eb80cb0dd257cc2198d1f07e2106c5d38b3b260a203445082270452186430b818b01b613742c182070256080c03f80bb1ba1058601280b7080e044c06283d70f6a000485e8d1f2be60fc420d8ba703022cec982880d09f2089c114818b01b63d240b0833c830305bc13140c5877a044c05b8025018a06043da8a91038906063da86e915921ed40008a4309f22e94af9931b173e183c54884c7229d031601280b70f6a4d7c0004025877a044c05b860f018a00943dd899f217a0fcc740402583022e9c0128aaf1a360e9c59b8a910bba17fc20386172c2622849c08cc8804b06045d383a70dd23a2c4cf810b04ae2a4467d89870049095e1d38b2283032e9c68e81810caa33f2062c113077a02dc5d382b5074e031461f8ae70bbe0c5a062c3a7084217fc12b8b370bbe1f9406286170b46338a12bc4210bfe095c2ef86c91442031430c84eb19c90ad608983bd016e0ad45d343a7a6be0a8a15ac2570bbe0ad461f83179d1630ba15ac2570bbe0ad41e48ab112aa332a15ac4010842177c2ff8ab10b4e185c6b096131142062c665880108460cec1d3968b04221a448ec851a84af1f949af8b3715ce204c591413783422b8205cc4210bfe2d0c5998b290b3603b44f984e50dda0c5a05bc137077a02dc12b82b5217a0fc41eb80b90f6a3c4c210840709f21f0c2ac8dd9067a036c94a93b6867b04b4095807f11e10ad612b8137077a02dc0898421248e1ed415a85df10ca4edc6ed8c63261d0ad62ff89cb2946419c44f918a84af04dc05b83bd04ae0ad49704307968a2ba445d8b1e856b0f5c19e926507ae02e487382b51a222d0c2cd84210bfe4edc30b80ed018a30ca15ad26507ae02e48738e8b056a20ec74584210bfe185c0628c36856b439c7458b28818b2284400889f20ce1004afe821101520c1a05ccf1302da4ddc05c80c50d66297c03f81fe84af183c12b87ba85273a2c50d4257816e04dc08983bd248e499487382570b3634443648e8b142904de1de80b708ae4d7c09b87b5052614142f681c50b06169c55d85dd056a168c54642b5a25e28ec84a880c838b10840e28abb0bba161c9db41c5884217fc15a85dd276e185cb0980ed1142071466142b5a3ba10849db80ed1a090a4e3da8b8b21ce10849db80ed154217fc30b88a12c260a4c68281c519790a4e2ff861711422004b098d05038a508c5854137877a4d7c085813705262e542c185dd225e24545a1880d191a141422c42938bba10842ff93b70c2e03b445081c512ce1a4a0e2c40706760f249828b28826f4d7c326813711220606b548b8a826f4d7c32687d501da3414067935f084242bcb5486e11d02060409b87570526439cb0d82b507e635841b5818b272207146278aa08c9b3d5c46280ed1a0a19342ef8b288c9b24dc402864d12cf584c550464d8bfe185c450882d165230dc66182d90802193249bc5ff21ce185c4508801154233d45949695186d23167ab87d49123169c55d47d58bfe10841149067113e4edc30d85df0d972c7c2758b428d2733044b780251615115e1de81130d96044c1de87b508ae1a4c51485dd135a095a349c7b50bfe528c833889f0d26177455d86dfa24e33b2349c5ff2946419c44f880d20d220042f685050f6a020c3ea95f11e2a13b42c186df02f62c9c84a86928dbf14149088cd72772309a22bc3bd0f6a224436f83bd0842044c4d884568dbf1ed444885ff2946419c44f88c52be11b2e3078105142e13ec6fa80ed01c2286a317c6df1371095e2108456816f044c05b82568ab316bc0ba85588aa70214a5742b1975e2d7c4cc8b9c816f02dc1eb8407248e) (q (ReplayFast.packedGroup 6 0x276c9ab8ace8d67419c41a9477109d187646b95fe893f127c9b2433d814e0cf407b88f1269200720cec9eb0d92312a0b6c16d0dd20d243598113033a2b3c1a480fb07ae101c35980bb022618740ce87692c0e228485e93af1761127eb048712833b0d2435980bb0b1e0d2407d816d02de187435980bb0a9206742ee85df25161d5a0cec34901f60f5c203816d0d6607b421081751ac2062c0ce8f4908270fc4219419d86921acc05d85fb0c2e228483481ed08424edc07695f101f6101c0b6816f0c3a14440e9819d25fe1ce420995ff1431104e4f489bd11e6127a0cec4211ac20674af88a07082623dc24f461d81f605b430787b507ae50841f88bfc84a31b54612416d86921acc08980fb017617ec128861d02da491c5638abf25822b320b6c3490d6602ec2c7834901f618743ea86b303da108412880bb0bf6152430786171ac222840c5819d11061f0c0a1816d25162c4c6398b0c8fab421c6ec461d8d66094407d93a314ce0d2405d81ed0a922cac2fd81130c2e227c8338d6a882710846b095f1033a270a128c3490d6602ec2a4811304a23d7ca0c88a120d2104c30e8bb088270d2435980bb0a92044c1288f5f2832228440085df0faa57940a195fd015210040f682d9082620b444f888b0bf603ec30783d70f86062c5d093510ee22e1419d84232486068475e92531ae6415a3eac3490d66044c5af425186921acc05d858f069203ec12885df0d6602eca0c88a1100257940a1860f0a9207b42108d6103161f0e1eb94a884a30d2435980bb0a9209440f684210bbe219c9db423f8b1e08fa3abcb13038a2ce2396c4eb27051ba60b780fa8dab3344504935716290cde9d180fa84a3163c12841999ac2107c662414b91422004afe80b52bca052c05781990f92229446083368a2b101440090690a2a084211fc5ff0c2e22842028919047e127a35cc61b114220049da8ace8d674dd407d468b8a4a0e3a337c4e701c6376a317d0e50cde47aa260d09511410d6e19d835b10aa52921f4c5ff0d5d0d7eb7281ad034e5aac07c842d010a022c1f4431badca06b40d380f911e204a218cc6a30f3108f622590e904790a9e7a38d8f054e3ec2130c77f1da21dc458a831b1411065e16d8e80821b3b4473b85511dd903ee07d8349013a0b6c08686d920b20b6c21282af2a29043607d8349013a183c3dd82db215e1b84484951481f73d5c07d810d06be1ed413081970632177455d431987920cec20385ff0c2e22848348abb14ca57fc9828739232228ea0cbc7b506ca065c2ee813d26be26dc94e8a9e832f0d943da85110692065c9af89b9253a2a820cbc5ff0c2e228440083651ac24edc0278319032e2aec48d88c314750c664888a89093e28c207dc26101f6292a130c5a720b613042ee826106324d7c345943f0152584c3178cc31976318c071807326f91a2e2ee96130bfe190e66292c11849098634583190982043407d8b5f26be03ec4ed943f015217741a4809d084a1abc6318b910c2e4db403988a116a64df483483d501b657fc13091a50e72190c4ae468b898203ec5af840317421abc48c461d974244145af43198b4e416c08684c1063217fc2ee9613162a30949e38cc30c5e13e43968cba8633169c08684c10c3a13e407d83188c3b177407d86af0c2e22844008acf13b64ed45af44c1821a130430e905b26be1ed42d38cd3083e28a494e8d048c3b416c260810d0f6a2d142ef85a71c19130608687b501f62ec21b2c41f15150d7627884eb142105f62228ab0821b416c307810d15220d92086c349013a1304a8a94ed084a1a2c2f6860f0a0a05f42c18a4f0d5a2fdc30e87bb100a1d64359853d06ba0434259831f0259029e17080f3094602f40534563825a04bc07b88f082fb0d2404e94ed06920274307868b0982599407d87bb080e1094a8a88050db60ecc356856316fe1acc0a1817d06ba0b8400e80f7038201b4086861d2bf61ae430d86170bbe2b5a35cc8a30fee07a452b46b38eb220142f6948521d6113c92984b32baa04bc349c3610125158e40291b724c2158c88080f70381158e3ac85052622158c908468b97160d7a337c6910af91936a78812c8c3b451c83895d68c23187437a45d9a2c2569a260c60f09f6285c762426782fa099caea42818bda5874ae085d9098101ae040828100d5176628386d48b0f54ac4504579a88236747f390dd1a59156688692168a7f11e4809451b8b9a4cba25dc231046a468499c4459a67200ec152445780ca47aa222c5490efe460c76843e9926a5362147c6f3051d023602d808c81f703ec2a483e915223b1a1f4c0fb0a9223221b2c5bb1d8d098620391a506ca1b541f48329065e1bc48b5875b04c219ba1f4c3f5131a50021b2c4070e324b7419683f505c61a1c8be8644862f10042ef821085f716ec91842bba1de0c5c19641c1825a12e409440fb81f60d2404e82fb085a1f9407c951520ba5b9482d849b213d03ee1a4809d29da0aec3058349013a4a4c17d96a7080e087c2168095088a08d407d85ed0f6a5a9c04181c1056a113c2c1836501523b146318cf711b6271c30b887907d111161a4809d25260aecb5380950c16445c2f6842d094e12a411a836581f6101c0e0917502fa0d9487543e9a7fa57f44f442bb86920274b538083080e087c15d835e85f70d2404e842d05f65454b53905d2dca) (ReplayFast.packedGroup 6 0x201646c8b9c8f93344c44a8cd28c3b4d7c073816d108a37643e4861d0a3220146838915173d20166ec85fb0c2e21fc4508801235d18765998b3b02da039c42289550f921d243b0861d07a22d1440284f9028625740458889275925766dc8ae107065a7a30ecdd90c391f2658484010f92257465347c996ee17fc3e4495d8bf6246465b4955908a4b8249ac3c3049a1a7c79792ab1fbd222687d81fe908b1ed4206816d126a2114444851912aa25661e881a117ea17cc1e1824d26c63a924aac5df0bfe185c44f88470a3234248408cc49113211449a840d111224de1e89175017302e457c488996662cec44a8b14908b24d420680e7159e24dc0d08ba1174e1d240ad918f111221149bd8b52926f039c5d080e7174e1f0c5c24935881a039c0b68b7d0bfe2c242ef86171142200418b8143126e0f4449a49378c1e45d41de84211ac2062ca54493582da248665781c5191114065618b8f2abe2e220a6c7490a02053484149158bfe21ba488c74907861a8c83f937a912b1d241dc8f64868b0fec12683448f9332b448c8ca08f3f16d4103476f87f6107c19a83b929de541c40680a9107e1f1c00882eb2ac51d36b2d8916876b4b945bd4345876a0d12291c74d25e6456c29142b185622dba3a3c33d02c706a40b1473fa72a168c3e6470b924218621c1cb09049a2b8217ccaf916522c7c5a285dd121102d634e804f8bbe17fc30b88a110020c5c0a495fd015e02d445187cf114a230420f863f0772376c02783830f3e262c3e487470e7e1dbc37388950d821c2a0cdc0eb03360be2260c5df02da308460c8c1d209a1414260472d8e5a186a486c0e716bd242621080ed09be376a0a5c4e50bfe052c30b48f581ce23d246cc5fd11b1052e0a5863e91eb05b45be48e591ca061a462c043255657a2448c16d1929095ea5a90f484a317b42eb84a31e71039e073816f04ae0944a14899084af095c128942914410946073816f04a121e640088a12c0d094643c889104a213b46164251918a177c44882510f6a23d447bc5fb2d22313247ac89111af05b461148c595d2224612887b510f217ec12b816d2d2617ec5848b450bba0c6cb48487984ae236c128816d0f6a17ec5028a2924d65a42130c87f14510946073816f084e183c46182610bf6095c128484b87721dc44a847d591222d12130c54904ae0df4130460186fa1524a444389ad4e32ba12bc0e702da095c08986010712316c4258c7d07fe332c62187d52729212e073816d04ae044c300838918b625ec2ee889119865a4426f8cba9077137c77c46018bda41e49e78435035e3cac2e980f11e3a058c6d5801d02e60214ab8438981ce0e243008c5b1a3d18061c485490efe2564669438990f21ed40b680e704ae044c1c482570df650a420696af1996310c36d90bf17f60a44135883a871315243bf85fb02da039c12b86fb0226180420686db217e0a44135884b0bbe0ff41c48cc319a22f742c784e515350e2619a841d0b1e1dc446b88c518960e2460248d7883a0cd461b8beb07130b641c448c5883a0cd42fd84e50dda184c7b388a104ea563c5db484b90962ba243cc16d01ce095c62d93ea909f50a463e472f8bf6044c57c8c7118be32042ef840d09ca163c3b883b9217e184c5e288a30d3e3d3a12bc5ed0c6e5b9407c835f014e095c2e981ad034e0c3c0f788f1089e010c96394da84af18dcb7280a70ba206b40d38f3881cf213c073872f0226095c6898cf50bba17f4273969111ad039e12b88d7109e095c0738cf50e5e31dc07284e713ce02a4433c58f2779213e12b884f143d1cbe39780e690ab1d5c3094257a852039c42785f50bb60a8c4bd8f3109fa1cbc089825710aa48cc0a1934d1a0a4274273961490ab215451442578e5e044c2ed939f0286219c43c88a10c26095c27387b51a0521e6441909c90cf176c3da909d144e220c12b965890ab48cc0a1934c909f18040734757a37a427228cd533100222842cd92cf0601039e3ab851901ce30ec9e28cf481cf14640738a1e8eaf2ccc28cc0e70a3205b43ab88011142245ca1487e48eaf54cc502941d18451466073816d267a50a459588c501ce098459d439f87a64eaa18dd2d91395039e18d8113109e177c1fe80e720f206bc21585f907a20e7c2c1861711422004108814303fe022c28c439f88560e7a073c84f0636039c08983fd18ee30ec66282d9066a1074a148d0919be1d5c673484f81ce2cca18dc0e702da594c1af80f912f62ccc2ef8ca7025a04a426e80a90c3221e417e40e78636044c42795331002228448b85db0c1e50a44bd86170c322154a1481130bb6039c3da886681cf50a468e84e501cd213e18d85db109e2be2462c90d118923ce0b68b089123163c44848d7a8523422464c771162923164e58b09168a4b6497c48c387a22ff2448c3b921f9219e0ad8f3110ce332c68f888f87724cc2433c15b09fa4d343e18cd2873f06bc1cf8207256e02141a0888e909f0c6c08994290c1e213c5958855166618745744855863650a421383d1035e0bfc1f68be1256d187659d8b45162a1d341dc87710c39213e18d811302da17cc3da840d15d21bec85f9363121a0a44425cb2916862b8458a86ed1077093413a8f1a900b1614b5f47d5883a0cd447a47c3866a0ee44ce4757909e227a25dc3d722e90c6e1af831a88b308d422c84ba8dd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c75586a319d5031614386ad081a32545e984010bbe17fc2d186a30c2e3aac78188a110f616bc40089212bfa0f4421182eb22ea46ac3e283bd143a1084062428782de2c24356816f15c2296c5a1404f81ce2e4402780e702da2df45d884cd1739013e3da804f008a05bc0738287008a013c07386af02de1ba2143cacb13ae4f145cc424f89f63bea0e0c5a309d617ec9a1884a809f4b84073804f175d06ae04582d505961a1c36d86a68173022c20686db04e2001c002803927dd013e05c80450bde103447a83fb01ce183c5b782d9009e0f6c04581a117fa2e1420d83b9066a214c42888410f9e20e486487390f62070406d89f31739013e07380450bde103447a816d009d02e602285ef081a23d4073816d271e013e9b18baf13422d4a022c0451876093c022804f017217fc0d58c4c81731ed405c41ab87fe246205cc0451896166c12781ab050e102c02780450e9217fc2ed80b9271e248c5298bb6850f4d7c0d5424f808a235a0d5c04511ae14640228ae8833b0fbc96e411f87fa161a05cc19d1829013e486804582da011402780b9023e329c2ff876103560f6cb478d130c860ee495341ab881605b410c8d13049e3ab205cc7b50c1e1eec1ba8045017213c467840b9808a013c1ba816d04ba279c08f80b90152374c2058c77271e56545fa40b9808a02e208fc04501ce2e82027c04502da0dd402787b5023e4f14679952f192d047e6ec8aff16620a1c590404f81ce013c02281ab06ea17fc08f4375809e011450f41ab83562752127cca7049a2fd20d5cac7278a2e4a08fcb3326ae3442022c0e702da011408f8761172217fc49188a120d244146498cdd1d9d047e073804503560dd40b6825d0f6a279c054939f0286102c2ed859b172217fcaf88923114220fc08f874926f657c42058be5271e319208fcc91077a13c49c7811f0d5a2f1c03691ab0d3e07ec78140458356176c0b6859909da01143b0824f0bfe184c4509069220a378465b424f82da01140d584ed06ea039c1da824f028621f2127c599049e2ec21dac5db16f6100c97288ed10f628345b9424f92924be20a6c5db0bf62152022c1ab06ea05b412e83b50f6a13b42ed85990bfe184c45287e7117e4e7c0a189e70152057c21c85990bb613b42ff8613114a1f9c45f80a9081601149c78c811bae31c2022c5990bb613b42ff86131142220cb6c84ff029a1d2405488a50fce4eec45187cf11821ab4602894b0d3a034c24f93bd0e221e6475580450d82037433a824e887313b49dd840b077a4e3c5e78dd717910ed63da83750356039c2ed859902da2df45d78805273e050c48888a5118213b42058baf16a61a749c78711050b10e45b741ab809e284c027859b01ce05b40d5861d050a17fc1da84df14350ed697c8a28850b176c50189ff2bfe23b443d8a0d13f906ae1ba804f01ce05b43da89db140a285c2cd85ff273e050c2ed86131142228c44187cf122242745108a270e921a74580879907660ee43b3939f02be279c06981ab13c60a1450443758b36039c0b68501076a1ae49bc83750bfe4f1c48c8b1c8d730ed428085db09da4c9435c85ff0daa4be45a246d582da4b0452646b981ce05b45668ac1099a2b1230ec9cf13b213344e94501809e14043da816d01ce0c6428c8b1e8a031ed428045878bb6056c1a24501876a176c02780e702da14042ff88bf0b0e13b42ed861311461f3c45288c1264a2d0c57c87490d3a1e84388879907860ee4372876715c2480436a458789da4c9458445018bb613b435c43b5809e039c0b685db2bde185c4508801118d0dd62808b7086332bec64889fb16e217fc9ab421190d227020ccc375041102e60b68ca6809f4a549af804f0c3a376405c83db011608442ff8199036e108c0d081ff07da0fe40a183ab0ece0c641a28b450e8a4e5447488ed0f9e21ec3cc861316660ed458f43458bfe161c30b4199842217fc05c808b07b6013c6ec8319108a0d1430b955f033222840c588012c9607fa1a2c04f063221141fd80b901160f6c6ec87450f5223a442087cf162a0ee419a90c8863308442ff804f02da32dc2018842842302e404583db009e3764108861d01ce05b45be83fb063206dc0ff814317622b3c9ca88ed20aa085405484f9025d0c666ec80e7159e2ec45d08b8502b6223a05cc04f1bb2187407380b907a206dc21182ff07da0fe41d58767063217fc1a280e7009e02e4211861d036e0f4417f83f907da0eac3b383190bfe05b465b88439232329a18cc16d10860c621dac4830a450c665a38b7b16ea2dc41da874311d21f3c18c434590de211205cc04f01ce02e41a288450bfe37644374845968a1c3e28c8d12868b039c02780b91bb205b465b84030bfe05b430b88a120d24b9465340b99bb205b405c8b7c8423013c970414b8e8a1d2468940b997622b3c5d08b8516a6056c58c404f8f6a4d7c0a5804f16861464688404f8e1e052c206816d017214644ac83fb0bbe17fc30b88a11002084428c8993198a3844275869d009e33d205cc70f0296103405c8937162902e65998749068a2b849c780b8868b0d149a7960e82971c3c0b68cb5194e1034584814b05fe32220a5c5db12d232540a58c9e8e1f4d7c073840d02da2df438781a110872b3c5d08b531722056c488470f82da039c3878b7d17422e141dc8335159e2ebc990884310f6) (ReplayFast.packedGroup 6 0x1143078025035b0b6c74087ba804b075c30787bb012e075c022960d035a09d42d185df087613ac34e861b113e22848338801004a17fc2108ddb044e036c0c5849f025202a4107814303fe0f6c05b449f811602de3568ec8804b2e1424f8b7d004a02dca44449f8b4613ac30d88a30f9e2284400869d0bbe25fc1dc81c12c0a2e843d094bf174d10ee04b85df175e242468142758b46177c64083bd16de317c275869d07fa146431f834518ee4fac0c581430b5e080c77c8f0307b622020d6c5a3008a583420481d7012e177c3079429084e42fc0d6897b17fa1eec14886ad01ea0ecc888843b04ea13ac34e861311461f3c43b87a084eb340c6688d1d180a115435182751ea510ee04b820b0e5e213a1b5c40925ed075e0eb804484a30f5c97541ad8812109c2199139035a069c0f894b283af1b64067943329a6075a04bc045012e0944045890684a3011404b81d78db239fc17b8773019e13e4128912103ae04ac09784a32605094636c8e7f05ee033c9334097a5c201149848b4304a2011406790af0dc2586c04b836b24ad09460cb8044812f4c2406790af0be61b84b0d8e810df6495c21782dd07b6025c93686390d5a04a40048005296a132408485d3285252dc1288b2b0e05106e2f0852286b70f341ad43df8bca14521dac5fd11f10e662f694d686eb17b4547435d87fa35f218cc5e118e506ae00281aa80d703dc03543178bc65042183c5831b410bde86d8db885e32e2c54942678eb6099a175c0c705e102de2a480b6843f102c10f4287877a314a10dc1d301f502761a4809c81770d2405d413f827e086a127c0c31ee107b61a481ec845b0e6417b40d1882a0342108cc5d252506ae004843a809f17ec3f74045809e30b410881ab008a17b4027824f045a000428285af0bbe42942d1861711424254626422d8f6a013c1438c4a8423013c616804f008a08b418382eb062e08442ff81ab0bbe1cfc46b43179892310461a84f90b5e168c41d42eb845a013c1754307845a05b4027824f182e30a443f87b51855093e11681ab009e0bac2ef824f09be30da175c7b5189508b60278c2d045a08442ff81ab0bbe13ac30c88a120d20bac3d188ad008a17b40d5804f02da13042d78c1c85d7013c6268287881a08b43808045042206ac2ef804f188630dc2d78e8b0d3a168c7818c15271e1ab2116c16d009e08b4143887f182d0a1e0d5822d080a08442ff85df008a013c0b684eb0b1a339c91c9611068a228445286bd0e72050c400887327fa02a4a3384432d22306422a9352849f05b447b8c22845b0844027824f185607142c7822c849f05b410881ab0bbe013c275858d19ce227c8339439045a23dc610422d881a08440278c2507a245d460a8655186d0846027890c8357013c022816f15d103169e28d04817317fcb68404f82da02e406281ab14264f149e8880911de013c10890a71915013e05c81ab018a013c2ff8a1326ae4f143da8cd4842328449e28cd68357013c06280b902da06ac2ff94450bbe28142d187cd214d06ae02785ff018a511405c8a290f6a013c2ff80c5288a0844062804f0bbe17fc05c85a30c2e227c83381ab081a5114073938f045906ae02285ef081a013c2ff80c5288a02e40b69363140a1ab402780c5080206ac1da4211809e03142ef85ff017228941ae861911422004022816f22d9031605c804502de05b40628211138a2bec9ca88ed10f65c0458b4211818a177405c804f0bfe01140b7816d0422228483488ad1611084630c84ed138d0316062804502de1ed45a240c58172013c2ff804502de031417580c50bba1e8c05c804f0bfe01140b7816d11760a1c10840c5808a05bc58f80c50172013c022816f0836093c5a085ff008a05bc183424f82de2d0c1ed816f0b4613ac30d88a30f9e2294460889f20ce1a742f7840d1396242c492871315f21b9435e84250d9e1ec4323873905061e643d0832b0ece0ee490a8b14818b02e402785ff008a05bc12780c505d72c6cb6889c4850f2724276870a849f02e4022816f01ce05b4062831915aa2c6c1438b1c818b02e4022816f02da183c06282eb0d5a06ac4dd8adf09e21a7412742eb808a05bc0b6860f160a2b4c27586a10d5a093a143c40d0bde1ab49b18a5a8173013c2ff83170bbe02e41ed808b050e13749d682eb2b7102e602783170802177c05c85ff02da0dd41ef85011b72127c40688a10c2e18642c184dd214e1d1447488ed293e210482a81432bfa02a409580db044a08a40c583e3083e080c1d983d106aa09345ea450186ea22421efc37501721ed46764375809e0c5c2ef80b90bfe01140b680c506ea0f7c24fc401100241a4afe96f70f550dd602784010bbe17fc0b684390b460d1430b88a1114620043e795fd2df21ed438f83750d46301a21cc7b5196d0c5e022816f163e0c5c20d8439008a13340b78b28887301140b78b44883701140b788f2862f1ed405c42eb8152036cafe87ff1002419c45082250c2e062ca4e42878bbe17fc30c88a110020c5cafe8143015207fc5eb8128835709343518eaa818b46a4959916704d209ac9278913118a001431893ec8173183c3dd80c507b60114073816d081a45d405c81aa818b4b84027804502da10342f786ad26c60a1c20080c505d62f941dac5df0bfe168c1a2861711461f3c85c83759d560d2c36e42eb849a)) (q (ReplayFast.packedGroup 6 0x1bc36183bd14ee25046414097835a0ef2037c04f00de02ec4cf80971216419c44f880d20d20114210804f015624747bb8d0481572aec9ca8a82812f011403eca29134a26e2037cfb7008a05b4027806f1216419c44f804502da01f4541891d196d01f64859067113e5bac407888d0fee204441c80e1008a10842ff843b0b224ea40c9929d0b8217742aa89df189a071416c80ca80df013c130819e802f013c00b806f03ae2be2037c06f009e005c6ec890b2be2203403e8dd92be2242c406880116664f4461d80831e6101f683485850b3a02ec4cf804515760f7c9798a2e80df013c00b8eaf13f2272c5148349043602ec210823e802f013c0378017077a320c63b874d187a267c0228a76802f10844859067113e1ae400b8d132e0233d200bc5ff0bb6005c3378aa080df013c50f8a290d7202744dc8c3d1409013e3da8011809e2ebc008899f009e2d7c03e806f05622ec203ec3e90dd101be0278011133e01bc5af8045017613c412e810510ca1bec1429195277a37fc177960a802317ec03e806f09e2013c0088b7d02da03ec0ba96a9286a2ec43b48acf2472186435e88a1114a2004834887327fa41f40548739061a519c5a98b91088616341a74011809e2dbc03e806f09e202ac525809709e2164430d88a50fce227c43a94b9159e1524307860d00222e72055c04f00de13c40558097812e2ec2055c04f00fa1b0c56785df00de13c42fd86191142200417e80a9008a228c3e786e1215e1ce42c78eb116a60f6c92b407d80fa267c02280bb00de013c5b78ba116fa2d7c52584f10b3a186c45187cf0fee229446088a1110620fc0ab83fb0e922b6c28f9313078a1baca70835909fe1dd43ce407d80de013c06e81ed02da103c07d85fb09e224f45d089170b0a227c450888b100241a403e8bb1248e0f5c56793052c224ff484593f306761d2c05880ab0d7e2e140c78b9c80fb24f40b682e904360cdc567807d17390376037804f0bf613c45d08b7d122e161427e88a10b36220c56786b915b6292a037c9db009f170c1de82931902257c30e85c30526013c64183bd190213c404b404f8b860a4c64085f718ee13c44af83bd0bfe095c2e085df15f21b0c53b85910326186c44f88a51146419c44588730fee1f3c1e2804f27c2155c2aa863f0776078c06f80dd0eda117403781470ec5095e2e18293190217dc63b85ed09e20ef42ff860f0c32227c45090671002163c43293e114ee011414486e1215e095c57c45f792be0ef42fb861d933e011460a8a77015a31c22fbc3bd09e217fc2ed861911422004a998af91f6e0ef402284ed14ed170e14984210b8617dc2ef85db168634443618ab90b4e4a7468145f7884219bc68145c38526242c40887d101c217fc364963109e2170c2ef8dd30152552459489e71a090a4e4fc8a270526267c4f5881314350a4e14989b90b22195450d4293808a0a4c2ed88db21fe287a144c3bd02de48cc1448c7688b705bc2fb9233143e0a260a186ae833f18744d4418f8bfa161427e828908b6067c2aa40eb831e03ac112424f849e026cabf46c3a1fe0112360c3ef227d1ae67db8044802317bc3078de70dda02a41da8011093a32a2357c5db0eae248a12bc3fd2c0a084c0a180a924d255ec12b84a71df10d5e43f899e86a7169c1e393190d3e1b0cae187a10e561d3a0eaceb10d3e1b9c388418d89f63db2056c3fb09e2585c45287e7114220fc44f9067078a169c2ff80e3253a178c6eb822507c607540378049015a06341a983570f960bbc373960a8ceb0b6c20486d3208d025e2ee80968c8f55ec321c6ed131118fe0398d5f0d3a5b4c4a8423f8bba08fa31cd2d711c518764e78a030bba4ea230ac87f13ed184e43f89d88bc7139c071811c877716441dd45a381f626a22cdc94f2a65166634383ac8b0f01cc2d286148a47232459d4515a652282208dc0e302364a8c1124501884e4a7a266cc89125e2df21c1c18314762ccc570838302ae3902263c585153913061f695f8860313f42c783008933444495280630461125609e86fb08720c5408994b90b2200943078499092a2d1224cc5490efe2be437688c90b76410a24ac13d0df610e418a8113297200942c8860f086a1254376840d034212621c1c38315d112662a485bb22221ab480a903d08aa1a7c56a4495a9722be221cc13d062a044ca5c8b42862b00940e0811315060c540b641c1838204f40128ab9154217742fd84e52d21070601284c1004a2aec51d840d0bbe00942c7813d15722a8446c88a510e60b9c2a4860f0b762a5c0e0869d08aa2a2c24c8495086a0684036844322221ab42bc413da6be04f426685910bf610e42ee86171142086c27c8549004a183c58484c72636329a21cc13d099a086c21c44cd90fe1332276c5fb002e176c3a491bd29c9133609e94b90f6a4d7c5a2413d89f2009407d935f0f6a04f42768a2f150251ec01280fb0bf6152430784cc89db21fc01287b51575133648c9607109a29ea260d3a11575127e55084cd152d117e06786d908be495a21dc87f157509d652b8a5b14c9089e8c18ab0841f03d489c80590259075e1de8c772abe320a0d6c87f1905025e2fd9690804b011430781d7035a00940eb80970bbe0114204960d18ca33ac1078b911d163362107ccbb18ca50a485f86fb25fa1dfc672829117ca1dc4b83402583ae) (q (ReplayFast.packedGroup 6 0x292c07d8a83002e042c00890df27b64e7c3da821f05ce03040a182a3088a35042c7814d0ffa059c55540bb8d72005c05d80c581f62aec05588ed10f65c0455040bb8d7203ec008801710da299454187b5157202ec545876f154102ee00b86b9002221b43da8ab901f609742ff8a83154202ec356827481770f3c13f82cb016201b46fd40b18f6a10941e7827f059a0e8447d90d6812f53ac758404f914a230444f9067002210942ff83cf04fe0b341d086970fc228ca00bd35f1372005c008804502d60b6c20a804f0139005e008804502d6027400b86132d0e145200bd3a1002e168c20c8011008a027416d816b009f004450289db22de07145044017a74233dc4dc845b013900460588097009e005c008811315f24aec64140b18f6a025c02780170022044c57c8c711902177c0584097809e4d7c008821f0546164400b8c7113f2139c30d88a50fce044c1a481d3012e102c8c085f510c6034c05493eb1cfa4f22027c04f013a005c53b409d808a00944cf404f802e152453b8017008a10241f040178022044c00b804f0176027406293dd10022284893970119b103163d18b35231502ee0088113009e005c1a4809d01760314065813d09f2117c95d820f16762ba49ea850125262c540c581bb110e0dd447886bd025e0e1c0438ae08197177467b89cb27ba200445093f7142503160088113187a4aec59940bb809e1e8c97040b1a6d64f7204ec0110226013c10f887f074d013e00b80110226013c085809d016203143da8b452972267c05d40c58022005c027809d0162044c61c80c52c2e30e444f88a110ea20049ee8b43267a2ca459d80e50c16190c88b40c59872042c30785fb297216445a18b290c360394376889f277a582c43a80a90d7a191a058c10b043e437c15180a90b2202c43da86d71a0902c6085821f054616442f692330286102c8c090df01a602a461c861b0b22229445187e70fee379c68184f122a24ef466180db27910276027810b002e074c00881130692025c04e899f01621ed45a280bb818a3132058c04f0216004408980170692074c04b809d133e439c13180b11e2a318430d40b1913e228443a880101624f742e38b4316521bb41da40b180de439c0e9880111064f74599904f2db10276a5c84ed1665025e21385f50816437c919885b136901f62738d0480df055c0a88b32809f005c0088427009e177c0088113078a169ca13867b0bf2538a027c07d0022005c027806f168a4cf459487b5092a2d0c59d84e50c164a4cb0b911701b6227c24e88752a9101f6008811300fa025c3da870e812f004400b804f00de074c0898349030601f40a8809721ce1bec71e96af0a022e2c0c5875080fb013c00b81d30022044c1a48183168a2ccc59487b502ae2d0c37d807c812f005c0e9801102260d240c194b9027a10e45998b290df6055c03ec6ed1c7901be00881131452272c46d87b527ba289c40088a1209a286a027d35f1452286c3da8a270df61bf200bc04f002e004424f8112809f00440898017008a00941ab4017802e013c55d87b515721bec44b8ecc809f0114008804f08125a04037807d05fe301c008829128be334a03ec011004a109ca438045133e044c30787b50dc2093cabd80a901aa0c3c89c80db00fa177c43c82fc80fb0094022899f0636219a037c025008a267c51488db0f6a282cb03960900dd013e0128045133e17ec0088113009e01f45a28d131a0a1614273859a80fb0044022968121ce00944cf85fb0106044c85787b51e621ce430b88a30f9e01f42638bf51d62344203ecae11d622d0a037c0451452286cb4087b513c65934513404f8022044c50f85191395005e00b85dd009e1b0c9af90df13722a840548f151156379a027c0110226005c35c8aab0e9a087c55840178022005c3618abb274226e455080e509ce4e844dc89e7043e02a443382a2802f004408983491f6e039c55d958727b24e84ab991388023013c1f48011004a02745be8a4b002e509c567404f809e0ef4008802514ee01bc64185dd07fe005c57c81511c860d12037c011004a013c53b83bd18e2005c57c85df27ba20043da88a1209a3202027c04f0bba0044012809d00fa025c03784050bba4f740a887ff068a419c2d2912f19b1025e2ee8025152e2424550407d8022013c3d1935f05f101be64f89091929013e0278011004a027403787b5157632dc9ee87ff20ce44bc682406f8bbe10842ff8025013a01bc4359427193d01be55c8e8b1541013e00b8011168a1ed45a180251476169c32a8b28802f4d7c008c011002e2dba008c017009e004404e8acf13b6292c5be93dd100222848938b90802300440278017159e005c022899f0bba21fcb038b7d04a22282027c06f002e01f4525804f176217745ce8587172101f60228083133e005cb47940c8023005c00887b5176101be4ed80178bfe01bc04b807d002e02c44cf8af9182a511463240b1877a2be4a5c8a76802f005c027806f012e01f44859067113e203440085ed0162267c000916d0a0a1774b8095f11652160c84a40b181621774a2a95f08163108405d407d812e0274027807c812f013c022899f012e02c4022899f00de013c4859067113e1084b7e80bb968a177c3378d04816301144cf804f016218541de40b180de013c2108045133e074c51489cb10fe08fa037c017009e) (ReplayFast.packedGroup 6 0x11402785df008e00445028cb5196e2a0c03e84f10c364c944518c230f9e02ec0628c88808b011c04e80450106102417f834680fb169c541404f802e2c24023c04f1eae011a027c0470b1e0272023c07d008e013c00880970bbe02ac9ee88011142185c2fc863707d102ae027807d004a004452581c12d4e2ac204bc01700222b3cb53942f167501f62ff8047009e009400b807d012e177c1fe83450c2e054445090690155025e51d8b15147a2d1203ec5ff004a042c0088311032e01f42ef83fd068a185c0a8815902922284545891b06ca299440093b71ac20bf407787b505ce2a5c05a8ab880fb009400b8a3b162a24bc833889f0c361ed4365407b819e411a037c5b71c75011e0278011008e177c1fe806f00f6009424f8aba80df011c1fe85df009e0044037807ba7ba054440083451142185c2fe897b2d122e72037c07d009e011c0378011032e0ff42ef8429004a2ac4b448aa114960fa41a28617113e228c83387cf152e137c20687b515721a7403d87a11d621e641d9943b14ad01ee0a185f30e720d4403d90ea80fb013c0238011032e0ff42ef8025027a52e4a0c8ab91236299418a88a1114a228c525880111821f3c1a282fd015e10341738aa10336262c0ea81a114ad01be00885df004a025c03793dd1002228430b897b2d120fa2037c02515562ac408f96891495011e0278025002e28ec02380dd1689011e0278025002e28ec008819700de10343da8b43078a011c59d8b2910e2186c45187f70f9e01f40f181e9031601b405883cf04fe2eec2b040b195c201dc58f407d8a0a17cc0a18b1f0d3a1e8439c83512ce201ee3d8916709663aa2023c04f002e1ed45a1840d0022065c574854900f62b3c023872c80f7004401280170c1e03e40d0885f2b2a5302023c8a30f9e1fdc45288c1113e419c2a48025002e28ec1e287b516860044499842906fa042c18893e107ce0eec06d804702aa051c59482bb09ca03a43e587c103aa1f6c40f8ae100f609dc1e7827f08aa3d2a037c0170022013c0cb8ae9004a28ec599806f081a1ed45a18749126204da027c0b1009e039c03e80df01cf039c2ef809d2832228440082fd01520114008860f059d039e04e80170faa2c52027c0b1009e01f407340b98022267c2048965283101f603e80b9133e4aec4dc952f14c901f655d8a2900fa5a0a073c04f0162037e00b8b45002e28ec06ed33d127502e6a5c843a8163005c05880dd01be02e44cf94b92832460c54588a3215e0ee413740df8bbe0044022809d2832228440082fd01521b8482340dd8162005c02780dd0173037c05c968281bf177c4dc8a650f6a4c942788ab881bb02ec00840b1802e183c3da80b12b0503164cf892b215d02ee20682db0342559204bd4b9012d02e63da826281632c944e5409786022aaa027c0112d0e011200bd35f009e02c400b80110172086c64f85fd1e22308c50287b5043e32dc15197010806164445189190fee025c65340b98162013c00b821b03a6183c5028cb5043e3edc2788c9f0546308c2c888fd018a32da058c04f002e086c5be80170b4e005c10d80b1009e1ed465b85dd0bfe02ec30b88a50fce327c64a80e3043902c6058804f002e086c05d8b7d196a02e47db8c22816302ec0278017043600445be8cb5196e13c4436825d0b4e585c6a7889f17a6419c05884cc8177013c00b821b140902c644f90670bfe02c400840ad92a62d2204bc40b0bea48cc9c3885b2302050c1d9921d0ff9013e00b81d3009e4d7c43f8325043e005c2ee81d307d225048ca886e809f025c02787b500fa1ed408580ad19a603745d8821f28e102b600b87b50216169c30d889f20ce02b4151821f17623414071937f124e301a056c0170f6a00442768d1301762ec4aaa8d04809f025c61c804f015a4b8206ec017125e419c44f86de815b0044085801710da102c0e9860f01ba0a8c10f80ad232a2e145af861b076e228441f9313174205e40c6939f2302513c76388a92bb902b600b80ad094a3342056c0172c2e004400b886d113e419c4978975184a02b466140dd802e16442a481d30c1e031620585f524663b1ca2785372bb9013e970810b009e0a8c10f801704360044436825d018a2ebc2d385ff0c36227c45290670fce02c460280710bc6340a062c10b009e0a8c10f801703a6183c0629195078a585c6a78b5301970f3c0c640c58bfe005c10d801110da09742d396171a9e227c83380b1176e252c0568bea809f005c2c8861b11461fdc008804f078a13b468880bb175e064c6af8cea809f005c2c8861b11461f3c3fb88a510e6004402780c501760f1431f8b90818b005c2a481d312ad013e00b85910c36228c3fb889f20ce152410d801110da09740c9955513be013c5f54097812e4d7c3da8a28812f025c9af8a0a812f4d7c04b801714120edc0628a21043e12944ed40c5802e17d42c881950c36228c3fb9088812f03149af8a21012e087c4ed4097818a005c10d8a29144e267c4f5825d0bfe005c00885a72c2e227c45088a320ce20b441f87cf0162278c04b82f2818b03149af80170022276c05d84ed143d03169af8a29144e005c10d80111f6e097448285910c36227c83393e10326228c3e787f7114a23041e281e30776286c0aa814700da011c07487cb03aa278c1e78f348177102c4ca40178d72005c06286b90176)))) (q (q (ReplayFast.packedGroup 6 0x8542e385c509ae136c27083df077e24e40f2804d00510f7e0ac85b925a64f5462b43bd8f6e4b4c64143bb877616c40ac43bba5a631f463891db22223194270845525a631f49788c5f09ee1dfc8a54199824206621dbcedf2a6a3b6a1dac24d01690e9e05980b0874317943d64387a0d64fca18ed5232a610ae634e9662854f18c4a824243a212184210fc193032a2e0a0dfc6c513c1059695f87a480c3087c03040bf806200bc8e64061876a4d7c1518011084e37f420581bf2272090c11a85cb10c600dc1d387b500c202fc4cb894d2aa645341c3816523520c7c18d8761128e0e841284061874e4d7c15180110f6a06fc89c8427046a172c431809b048637f408184d900c2597c4939387006e02d406f80dd05721d14a8f831d054d0ae613b80dd0572165c29b8f2c857302d406f82b901b90e9e6fe81971bfa4d7c0238dfd1f6e02c46fe935f054600440df9139084e08d47db83a7068a09dc2e588630136040c030965f0df6013c00b80b50fae037c12e83c51dba0f3c79380dc874f3edc0df9139084e08d42e58863048600dc9af82a3002237f42058997129a554c8a683870682059418f83b1235216dc3dd84d5074e38542c541bf837206fc44e43b59bfa0c921d3cf2d01b90e862db870d07130c6c4c74387884e102c1c3823502760fda1c3c4270816172c870923286c71024a5e43598026011a021c6f7003a0c24259804286af0fb4a86435383e236da14ac07f01160a521a7c46321de58ea046c2bd01190c06243864f11260c021a3c4f706e9000e0018b2c868b000caa5433f80061a0219bc003067d0c96001873c8637000cab543198006564218ac00309e50c3e0018a60861b000c5b4430780062cf2180c0030b550bf60018aa485f3000c68542f380063432173c0031a2d0b3e0018d188563000c5bc42938006307a148c00314fd0a260018ca2850f000c658427780062ada13ac003146d09be0018ab484c7000c622426180062d6212bc003186109460018a54849f000c5e6423f80062efa10ec0031769086e0018b4c8427000c5ff41ed80062c0a0ebc00315b907560018cfe838b000c65f41c180062f9a0d6c003172d067e0018c9a8337000c5d44197800634820c7c75d20ed06360798d1511bd06260c188150b7105e673c85d91bed05b6003800505d604220b5c45509c240320b3c0a30a71057e1f5925482b317a42e441559ade0cf207fc7450bca03fa0a7c003167d053627b932c8293000c3d9833e828f051c5ef83631fbe1e3c82441478e7222641b190410f2a3f820a2c2a901b904f63688307027a3fcc2428ffc827b12447f8411f88ce15f2089c003082d03ee0018ce881df03bc5f98745179503be3a1874917a103166b28046812f3b243c98ece8023025c20884bb0021025e04b80c51f6e1edc96d814302de32dc6118ca70173162405c9104818b05bc00880970f6e4b6c0a18dfd018a03bc1ff874500fa33145d08335077220f484040ef8f922ec2062d2db0286102c9c7816f0f721edcb4383d10ec203143a2807d01d734445fa8935187503166928c071a26031462640e98e661bcc3bd40e78efe3b4206fc0031a4503760018c0081a7000c5d540c58e92162449840b18006311a012c27f2a89004600880b1274a315405893a5002228140b78dfd274a5a3c5be8ca7004a322205dc5890173456c18c40b1800600440588287002627d2058c0110162109c85e80b481630044b47816f248e000c0588ca2816b000c65940138006004a058c0031402321c0128b78815f000c6674011812e37f400840ab8b265322008c0970f72004204bc003012d027600180e301c231aa04bc5492d1e1cf2041c0032a39004604b808300224b6c0a1816f00fa31da04bc08302de004404b80111f6e4b6c0a192a9015205bc03e8c3b05b21d14a8840979a224b6c0a1807c8107140c008407d89fa16249a6404f800631fa023c0031445004600185f502de437c7db92330286057c06980111452313469187b9000634945d88c8301c2344c69183490ec216243a481891262334c60381b3262e18ac67684ef020a38a2008c7b7002101166818a1b09de3362008c00302de3434b478010804b03840c4401780063402008c003199e22545d54003800603ec9ba8010800700440238017000604f41c4804f00fa101400880170006011427c813d0bbe00940238a8316fa32bc61185ff2636327c65385ed192a169426f8617068a584445081430e72200483490eb27fa4fcc8b3970280fb000c3da8047196d000e03e8003009e005c0128047002232d454196a70106543c657407d812e005c008800301f210b402785df004a011c3078cb5196e065c6118c9f0802413445088a310021fdc10980a900fa5b945fe81290316509204bc003002e00940238011062a5a9c53e4003809e177c0238cb516fa000c04188a1209a327a041c04f008e0044400906927fa59249f980a925be308a001c047002e009403e804f008e004400b8cb7032e308c200840d0bfe00945418cb512d2177c30b9613068a227c45088a5114632240a7814502a6419c40088c10f9e084c0578c95193e13ac0758003119a0d4c0d08bd2808b033c6b44017808a011c00b8b10808b013c04187b5008a011c5418097196d020e0228083008e005c5028b09196a2a0ca188c23012f267c2c880b88107) (ReplayFast.packedGroup 6 0x53a094d05b08524a5c094920122ea430c206815515d208ac0a787b916862c249b48ae084570c1c58387b907822d020aad175081a055411580df06431ee4692422b82aa0c84094917507de4b7406d842907da0eac0c592d107f2430c90083b701a61d1485388e311d2419c420822b07c61252115d6fb0455125606e935901610ede3dc8d03180a312c5d7824d078618143a290a711c623a4833884126aa08aa0aad05b025248048619175081a0c841e0815517d64da461b4155a0b604a490090c322ea0fe4206842907da0eac1f792d125ba0c840c580db078212543028499076e1b1484888e311d623b4833883120aa08ac70183e5263e295c27b8154876f1c045db869f0e8a0f0c1db4499a18602c482d81292402430c8ba83f9081a10a41f683ab07de4b4496e83210316036c1e084950c0a1b1484888e311d6419c418822b07ca4c7c06e449596a64da45af43c1989a301c12684ce864345d4206905b196e416c8618c2320b60c843dc8cb507531b1484888eb1182327c9b08c948643416c05a412986421254214929720b645d41f6840d08120ea41d5827f064e217c053849902521d940eb849d093e0f041438293196a1b147658ea30e2a0aaa1e0c3c11d4a38d4126815115d1127e1489595061d127642f871905563a8a0ebc21303ae093c95d8250825343ec6b785530251126627b812d025600bc87d8092892b10a499143218642485222ec213293e075a22dc42923f1111e33c921a834f32d40a881a6888b0f541b8443b88761114819846d2009111623b84711ff510ee8088fef0906408221ccfbf1f8a11cc6cb428982a60a22180c5130601107619b80de882f29e49f94415881e11dc6e144119d521aecace8d74881f0f9c1f4848d08ea36ba1f4c491091e14fa1f3cd331a4e124c23e900887c3173492f43dfa66e25da1ded1b108a10eee2a5854d1d3d0c5618a8aad0cae5a321c6ce951d2611b4748438b8efe3b4419ad34517f50c5e75b8e6f1d763acc2418670862b2ab418a848508da36ba18acda308f23fa215cc5cf2411096e663939a842b17a485d934083cb05d471841c3878a56d20b5c59702d5069e65a8157165d05ae2a285bf0cf503fe6a09559003903d6380804d866e1eea021c6ed198500a60148fdb00c21edc06d81a7009a010c34e80f52d0205aa07ad2d30e021bec021869d009a109c0d3905d05363f6c07880f501b61edc030962b005218240e18121024a021c5a892fd01fe37a428885e702d64284174840908664b2418484ab03ca491492e8f8283cb3aa492e8ff681ff1d8437d92fd209603fa0e1cfdb009a010c34e80db0f6e0184014814d02d72c7c66c8ced185a455465d40ff8d6a39aa021c04d084e069c82e8fdb01b61edc0308029008603fc6448c9f196e455458440ff81fe50a402687b700c205ac6698b1525762a2a0b5c04307f600a416c87011fb6036c3db841d066a05ac986929a82d70fec01482d90c721e9a021c0ff2852010c0268427034e41743db806115d230946118c4d14ca215c1dc8939187503fe021804d084e069c82e87b700c203fc5748c25184631349a583b90e8a4b3485340ff805201843db962b0316109c0d3905d009a010c07f8fdb01b605ac68f8b3b22aa332a0b5c1a725a61c0402686fb005258ac0c5842720ba010c07f86ed1fb63ebc5078f910efe3eec22a81598ee232ea07fccfd1986327c61b87710772132a021c04d084e069c82e829b1fb603d4030962b00524b4c304870105d21024b4086fb08660ecc02190c701fe179c24c90a109ee0564067814d0b064b241648309095648b439c87a111a6211c0b58cfd1542330c1c58c9e82d71bb40f28f37088e400a07fc1a72d02010c2dc815880875a04213905d1fb603c407a80612c5606ec6f488570dee021c12d818300864d72026c1a7079e3f6c0788bc3010e182483c804d0d2e1a7416a8039007a2a5c0b5812e809b069c0d084090c1241e49ea842720ba1edc0268ce5152e33b46168c950b2e598a026c0290f6e109c0d3905d0c1241e40d0840903864f5424c92d30e021bec030821509c201346578c431a3e03fc59d421599fa2a846828c9f186e164cb3141c38e024c34376963f112e327c61b85a90571069e030962b0052182438086ad034e41e418a81c30dda58fc44b8beb165201dc82d8d89193e151c0a88e4683874b4c38086fb0d5a3c2a0d3c1c325a658ac0c58029034e085438086fb0d5a3c2c18ac69d2195085638086ed2c7e225c2d48214834f58ac7ed80f1034e154c07a84f7051723c409741c389ee4b4c21393d503863f6c0788de92c5606ec38086fb0d5a03d4014810b02b223c42b3812f243e00cc14586ed03ca2ecc5f2428b8e021ab45f5869f28d23d147bf8f8d08da0c5210ac701042a5aba132c03b025d08565f5838d1985079637684e10515071e2138409086609940e3416b8c56077a026c4f702d500a60148857084e126496987b709ee31c463e87011906319427084550d3a4024356905d18aa43543a2900e80530eec9698a77009a00a403092d302a62be2026d2d318ed00a69698c7100c24b4c57c83bb25a629dc1de92d30e024b8c3a1802911d2221418b96af27aa317c63283bf0d3a24e2014c3bd080a17840ac85831fb6036cb15818b07764b8c3a188e311d223b443a87f7110a415418b851d292e)) (q (ReplayFast.packedGroup 6 0x69406488f123920d8409641a58bce04bc1b081d7068e130c91682a70cc504e60ec800b0bce1ee421287b70b660cf41f0854102721ef43af8977034a43442188199065d076600587b9084a1edc0ec80a70ac60d840eb88f1068e43e491640a7814e4ec4478935d003907668d880ab25a6072c00587b9084a1edc993850907da10cc1ee82bd0ab204e48d881cb0efe05f4768934b127e0484121862103b1090e0e5956d23de43541904139a1f24844b388621071d002e3db80ab02864d7c27b91b10efe002c09c86bd1da2148c12088b31a3d04e6053842506c200c400e816902e613dc8d880ab0efe179c3dc87b701264384218802302420ca419782830582201c86882430ebe14cc0a3402389ee13142998976801713dc8d880a70a22109496980ab021604b409780f70016156401b88f102e605a409c8533048e4acc138829b0cc205f418a86711a7e39cc0118e74848f02ac27b91b126be1dfc09781390c4204b429384af0f7203dc478842521c210c40b4803702164b4c0058559014e05cc299832120a60bcc3db829b02fa091c1c185230d2e0fe429a858327261ffc40488ef071a32dc848934a871b4b4c1c690a717610e3683380db27c2347cb31934a848f347410f8d3f1cee39d473682471cf50e0e7878fbb0e0a3e82190c31505730c840be413989ee04b407b812f11e204e40b48037084a179c3dc87b701564d0415c95a321c210c41c184bf21f214f21c1d1b10efe0a9429d844d06ba1ab40a3435d85aa478416543218ce239c2179c52f100e475413882cc85bf443488742bd86520af409641d7806a1a4a0dec38d090611dc747418da7822e9a075c749166102de31a9634815706f43dc818d037a02ac3dc90c301d613dc0eb87b7016e416c1db82df06420bcc3a28c49180609341e18ea48643079c8ec42f3980a0f0c797824d18950b7e27b87b923621d841168c0507863dd2116c7450e92343a055c1bd016e10941ce80ab08121ee486c88df100e08b2055c3d1037a03ac9af81d70f6e02ac5748c4d214e23b482a87b91c06298a055c1bd03ae0fec16f87b907a206f407584f726be075c5a185e5214e116c47691b120aa380c0558aae85bf06f407587b7064103ae0eb81bd0f6e02dc82d870101d613dc0c682df073a0e541ae969b076e3134aca8c0685bf1c040c681bd01d6075c3db905b21860f02075c1d70e8a1c049af81bd0f6e02dc82d84f7031a0b7c86183b701d6237c1cb40eb89ee17a43a2939b23621d841c1955f01d50b7e380818d037a13dc0eb874507fe4d7c3db80b720b60ecc1ce83d1072a0d74b4d82df05e646c422d8b331476237457042df8e020b7a1cbc2f305bf1a0c0f382a705bd0bce38082f286bb1094344880721a210c491f42f3a3b21dec31a89430d520b7e8c68fb10e0e3ee20c6c0b7084a09fc1e781a123e60fbc9589367031a201c8ea966a83af4d7c8bd80b703ae0f441ce83cf037a1edc82d82df08020ba41d98767196e2a0c5e992cb194e566427b914723621a0c3bd86350f7247ea16fd05b05be0b6c61142df837a1ee405b81d7073a10941958689072a416c61186f508120b7a0ebc1bd0f6e416c86187b9184632d41d48cb6837b416c05a905b009a075c86d84f926be06f420e80dd0162053c12690a706ba23b41799055072e1d1c13b43979c06053a193c49d0099075e1e7827f066e02dc82d84250866430c8f983ef03ad06f619b80b720b610941d9843321860fb41f781bd04fe465c0ebd2b126ce03cc34481d7059a59ac1388d1523e9075e38c87ba837b416c0aac0b50786037205bc0b7066e06f406f40b78f6e055405b832082531edc55d40b782520f3c3db815503ae04a41e78701016d075e34e938a82ab055482d8129079e0f4424a81d7064e4aec38086ad1d921a7434f8bc6864f055482d812907a212540eb92bb0f7232d2115cfad0e0a3eba0ebca8309ee46c42f28405156202ae1d987450f721ea455c88e90f9e02ac54b41bd83ae08ac07b812902aa1254281849d079e0f4482d842907ea0c7c19183b109f206f435e849904ed06f62f687a30e4e0dd409a8509037a18342eb83ab12f908ae09484310852472c0948431085208ac1cb832a8457125428181d701ee10a4193871d0e2e0ec41a0837483af04a41e787a302aa140c0eb822b07a213e4095812d0192024a0ebc20b079e0f4482d839b22be0cb442f8719228e075a24ec0f909a5126612081510169125682d87a3025205541e883cf076610a42188495063641f447488410932094414882fd06ba44f41268333226e0c3a24cc12902aa125482d87a3063641f447487cf0ec2082c1e883cf0766060c2de82f10f42399c33386a30d691256094905b0f461d840aa87b908b618ac9578f0888b71ee482d87a30ec2082c1e881830bca116c65a8745115a23b482a957d1c062a9a22dd05b0f461d8410583d103060f3c1d9845b15564aec653445b8e864b8c47487cf08b617a452b869f0f42160c2c492230c59116e3a181531c91055609483cf07a20ecc82d81550f724d7c5a1845b14762b845848b3307fe237222dd05b02520f449af8b091476055422d91b102520f3c3dc935f16862cec2cb8ae10e8a4da47588ae911aa41a48a086bd00f5116e27b8154876f09a48d48033025d0eae0f388d0845704a41e8905b26e603dc22d4155a6be) (q (ReplayFast.packedGroup 6 0x4b6c0bd8aab0bc23edc532874306421b144b143239f6e4aa4066840b25b60c8455089b91516299427487b715761b143eb8a772aa6295c98c9369117a2a0c834817b220a2aaa190c7b915710c7e2549116863b1c9c513822ba31a08ac8c687070e123ed218bc0870102007218ad49127d50c36033857721ae15e217ec009001e024a179c69d00cd02b60568ec881af1bdc06b42eba7a6443a171ca0f02590b864c1806683af075c03342c3802a003c08442bd8f6e0cda063c0c7222a0e0209ec13d00cd0aee8dc834e8573019c356813c852f0cdc1ac4289a50e0a0e253911684fb0b1c35642759f023e3c2378fa484cf1154033424788525502121c7b5027e4aec06f42378b2e31b2116c15102a6306a113c7432385087e42c8a2083c301840b541d7887221746c984791f7901de03b8066829b075c03341238e1a09da07cd2d301ea065c07c909f02464b4c07a83272d4e065c3bf80832dca0d7c03392a5093616ec16484f903c1048e96983272d4e03e407a81970efe020c21682372dca10cc1f792d1029a15cc38e87190246019c2dd81e1919e087a0e0d5e900cd064618a806682b315e403341558026055207dc5a900cd02b676287071d99019e07d87b701f6056403380ad163e5ad46764067952e03ec2f487d32736019a056c5f526be03ec05680110f6e00043e9939a815b2a5c056824301f502b607d80ad0f72064495480a91f6e4d7c5098c2d19be33ac66c87432a220f94a65419181f60566033860703c102b60ac8061081606445c481a100c24a445b88fb716aa4d7c4e880952b3202b20c8c0fb00c23edc5aa935f13a2056496d81430816168488288e90fee52c40d08b4882b301845c880fb02b2181c3db96770b5a16c42c18cbb25b6050c20f8ced152e337c3a185e1077e064482281e30b8a454c3fa406780ce2c7c6728227152e165c07d822d192a05441e281c11722064cb7882438f6e33b20e0c227152e08b464a83c500ce2c7c0a88ce50b2e03ec3db962b038233b2116d05b02b1089e07d8067163e05649788b91044e33ac1168a132c1a02ac6168c6510263362116c0fb0f6e33b41138ceb2862583461642278f7203ea033c1592d1e03ec2f59233028601845c8840b06fa339454b8227124e284c6728a970b2e2e440c9814317ca02541e38071224656d469f87f3084240a4033806520ce354c6a5955504f9089e0d080ab17ca31941e394148007000c13a829102b60bf2001c003051207b210bd2872c0107862d69676818b04b406241d980ca0f6c21894950726442a0acc0e702b23392012c429004906567db81952c1a05aa0cac04d032a42f41f9836a832b0cdc22f87ba82d702bc0ec8047084e053c0f0813f04ee4aec06f816b0c16538c1dc81950b5203ea0cac15107fa078c3fa8801107e083424b80b30e7242bc058416b87720b3c041819502d50786a14832483b3053c06981d9008e004c05a83192df608a44069069214e03ec09d84ef0e02560a0ecc0470397038c00b41c183165bc20ded533219e47f20d6c11301c6067e0e0819f049a095a035c06b29e106961168cb482fb1ab4a61414d884a4ffa072c10b020a37b404ec09d061a03940d6413f802602d2052c0a507ed04ee06f87b5032d04e619b804681ef353418e8e32814f05440598e33244e3752035c07f084a0fd41f782e10866154c28683528047102416d90c30046033c18282c30299008e16d80ab084a06949ba802302fa53c2011c1a526ea109405582db0f724214861840900164b4c01180f717460fdc09f806b014e080409d83a32cae0742053d0e12502085c182406b8c564cb2011d2b905b65364a7a812d2b7a18ac100400b8156109400582db2186008c2d9862b00d60f74a5082eb23921932035c0230c5616cc00593b103b1008e09c800b05b61ee421292d30156029c01181cb037a01ac0ecc14d21860b6c2048297259238020dec0230016069686180ab07ba033c35b402389ee1ee4011842500164304356937503ae0a5c0bec08502420782011c4250f72002c16d802321821edc2049375015642142d985e707ee2604aa1873101e603dc7f241398c0e4d02011c0ab10ae008a053c5590575008e96981d880174b4c05584f7236206940e5800b00460ae2005c1a509ee109400583ef086602ac948918927620f72011c4f72362090c8dc87b9084a002c1f7843302fa090c9f1806d0c42160c27b91b101564b4c0d281cb0efe0ecc1fa87b7004604ac0178bb9065a201c123843b037a53b40538227264e0c5c0a18e7103d20a0c09c83850fea310c68f891f190906f63bf843b039641c413381bd0506451c5fd4283a766460a133c1cb28d22fec8c1967b16a5091e8b191ee80474f8c1918121063e036c03691b10efe0ecc17183f525a61a5401191c9010e0f743a982670c89008e2c191b103961dfc99381430a6610ec0118523044e1af40f482410fe6347c83393e11761090e27b91b128ae3b1476184791a9905f60d284f723624b4c05581d92362537c0be421fa056410423b901883b3072c15c41a589ee46c4212800b07de10cc17083f50f724dd42d9938f07c2069403f8352834b244c096831f28ae1ab40d281d787ce103c1f484151b5906968a38be4801713dc0054139843e3472005c0ab23621dfc00587b9084a1edc969813926ea53b43a981cb16fe) (ReplayFast.packedGroup 6 0xfc2a140219d4608ec010809905360b2415f8249039e09e41f280671f2a3cfc7bc867d096a1c6c6ef8f9109663e3c790865304a61ac402588170ed61efa13cc249083e35c46c18d910892360425a871b1a52363413c84b31b1509e633f80550476194c12986b1102e207433b876b04f5073e1248ea304761a0c9f281cf1ae2360c6c580550cfe0ea43298d81096a1c6c6948d8d04a61ac440b881d0cee09ec394837d0ef9073e34183e500ce3de439281ce849309246c283e51f1109261dc83fb1b05026635680990392025427c8249246a1a0c8f3865b0cba0a94140890f05e1092604c81c9012a1ab427c82491f2a0ee47d042498132072404a86ad01f613e41f4878704f20ee41d48f9f1ef6503c468803506ce024c9308057051e15f41248a7084f3072404a84f91f263e24468865d069e47fc3438f791f223cfc01a809324c2015c147857d1c0e0c4c538409981320fec1f288811f1102666c183b901310086342802123d2119c13c83fb00ce22047bd42799b020d3c04cc8811b0900863428ea305360b2415f80211ae202646c0834f005a19646c292751a5e1c9435386330cb619746c58d8f04f245cc6c64279847619e402886b1103e209c64c924c8133483438084811b0a026425f8d8b24ea34bc24184d10cf2014418986ee81331204342837b1a5236146978111013209e4241d40f1b19120690684b524ea1c6c3908d291a5e36346c5825320e60142010c2bf07f6019c0108f3d1e821c9490640218536019c1fd868501f63a8c11d80211ef649d43928e050d4e18cc32d84831bba45cc24044838d0a1c9483b8f850f0e3e1c353865b1f0218d493a82bf083e03ec1f48483090a0bc455184a90ad610fa242ce0505360f641e990c51f060cb433c805106261ac44138c9918a1120e2b8831f0ea9008675180210476483432f940f0e021c9438f8f9d1f3619e4358865324ea3824028881f116a206445786c704aa1ca43d1873b06921d7c7cf4481803e1f6c3ec8819103a094c0288fb488ff0414081805f2c5511f604586ac88f7013427d4479800a114223bc5971d8d11c68d88ef91e0611b41dd8eee88df3b9c2388f0288db46e403c812c88ab372c81883c1203d02ee0a980ba888b1b1461b43238bca50f49da41f786b202d205dc0bb25c907c691b90a30d1219220e4c3d703ee11540f881fd08de1ab40e487b70646111421d846d08ee3c0c20f8ca688ef115423786ad03920c8c222843b0f6e0f5c0fb81fd03e211b43b092db08ee2ccc3a4841f207d11de22a846f0d5a0724191844508761edc1eb81f703fa07c4236876108ee344c3a28f0c88ef056c20f8e6288db179c83785052d7215ea222c32303e211540e487b707ae07dc96d83d1076611141798c0715c22f4c5ee85e5214e4cac474815b0f9e2fd4b63879a888b1ce483780ee864711bc60281fd03e211541eb846f03920c8c3038445064e11541eb846f03921edc35685050ec206947d843238f6e181c356930b0ec2069460283271e190726237845503e258ac1e881fd2bd607240fe84552bd646e423786ad03e20c8c23b8d1d08da10a467e44778d5a46e419187e488db13dc7cc41c985e60c9c5fc83e908da0bcc19381c917b511d61798a2688df1ee422a445b88de116a239c473080610b477c44739dca0e547714471869e3bea237c46f078610b4770446f9dde0ec477243df9bee37cc1d48df084b7181c1f096bb04b508561ef821488db0c9c1798b4e88b73dfc7c683a91f4511561e8811e848b0fa4763411f864a020e041804707ae0654927833700fe03740f881fd03ee18bc22d824508aa079c08f910f2509047e0f3919d023d09163b0831b0489116e19b83ab08da0c6c1af845b1f0911b6282921088b70cdc3b0831b1f520d3c1d4888111c2403a22ac5050a82172c54a408387ae06549278ea307ae042c0fb808302de4e7c223c76106363b3a0f6c10b02d5020e22a870102760f5c0ca804701ba01b422d824d03da02cc04181ad1d41020e0ca81f1285244e4af58083088d115622a845b832a02c222ac19707ae065492780dd076a1a7c3568f24888f0d846f14445a586366a033c48900cd10ee35080668873122c033442d890e019a03ac07500cd10a62708066883f167c033441589de019a207c48500cd100e241806687f7123c03343f98b2a019a1f4c59300cd0f9e23f806687cb11f403343c388f6019a1e0c47900cd0eee23b8066877311d403343b788e6019a1d8c47100cd0ea62378066874711b4033439d8926019a1cbc49100cd0e562468066864f1a8c033411b8c0a046a191c3270645031e06395ac871b0184069425b8b62096a07fc42b01fd085627b82148703109433a416d82da56b21b5c40708890d8609091a680a30144223435f8cbe455a014c02901e90d4e14d8f16869f1204033432fa50e0642193c3bb1d32154482043239d26404c2a7902080e701cc033417ba55203344dc817b154209d6271806682f71edc7db8a65255203344dc806114962aec3dc8ab90d8a05ec25c84b500ce2a840718061255218ac707921304e905ee7db8a65157605ec52b87b915721b14954840300c20c8ca768f9b15061d1487c8f9e8647292c0548a7726b620ac41a88ff154105ee7db8a6525520c8c05492db0286102c14d817b15060864417824d0d8a3aa427a8ab882f7))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c8c289ea873f0f7c24780470c561a94513848d073e0b04010865f0cb61974362841f0f6e11ec23f88e72b9a27da20fc047083e0fa43f28bef143d123e35282bd09ee1eea246c6a50cb6197c1ef839f0c62119c245862b1f023e3c1d48fa489170134023439f87be0e7c02386a500990e7e315848b220e197c1cf447f88f611fa1efc3df0d4a042c27d865f0c6218ac24682c108ce3ae475a83a91d651236315848d1d72352c0338eb2891b18ac883839f873e355c87183b71ddd0e7e1cf806707ca3b82245c0210d4a18c42b043df8d4a042c27d862b04e6008432f865b08f611fc7ed865b0cbe042c352802104e611ec23f80210cc2197c31882cb08ce2d841ef447f8bd211fc051809b099112267b48f6b07523dba23dc4250866239c858438187023fda010c02f1d8a11ec33080211d8d11ee352862b08f5121e8f692ec890b18c4a2e44839aaa0edc77643cb81f61d148b8437f81160d82017c02f0cbe3b021b0cd5107823b820eac40f1ab500be1d1840f069e196c32f84dd0d4a07541b08a2704ea1314330865d0c620dfc0178ea286ff103c2338d4c805f3e4c6c18f8b05920b0401792731ed63cfc741834d06fe32d466095e107950d8632f84dd0c625174152cec107463b0a12bcee907463bca0eac4dd0cc2197c32d81d506c21314b13961b01520a940a7895b08521b1412b42a5885207541b0865b09ba197cb1386612c361314152865d0d4a1a5c318934128ba201c2c1843701160b24241846f1f5628d4574966315f911be382846e8907578482e436188521a9402241d5885210540ea80470f6e28620eac42909ba198432f865b0d4a18c426296272c3607543db945d100e10dc1608361065a524463741d5866e075221bc4370e0a3e0c2078d8c88df3e0c1d18f90886f10dc1d183c11b4910de7f5840f1b61106627b8734882f071c315845a87433b1c76283b91d850a0614882811aa2100c6ac4281872e0a021c3cd39077634d21c0c3b7081e4032140cee7081e0a0213dc27b201e36fc1db8ff886cb40b42078dc8868f100c21c8dba82b34a940ac432ba2d2007a075c0eb160d0c861878dc51b4a10b46e4430f861e3ffc1ce9000861f10e4033903a814b02942eb430d9d52580c0168d9e84f709ec7f683c11b4d09ee207827a856f12dc2b7857506190abe3bf8ed11c2a0cd204cc0991a3908d63049341085610d497882350b7206e41a3429787ce3552148c2811aa90a360a98157158109765988151049b32940a98b06846f18a4239846e844b0cec3558407079245f20e3c0fd038e3b9c0ecc3a31de1071e20183bb1dc104a63fb82368233054409f40cb88421aca041c7b5009e046414b80b5032e011c09480b101060a5c12e84192b2a062c00b80dd09d20f14065418b83420942094c197008e279c05480d30632532c00b4083884a10640b7968f00224e3c94b939f010607ec27d843705710466436804e82071d8400181831ccd03f67768ee307623bea06ac291061e0a6c12695991d45030e21282db0812461cb4d8a872b5a42d418282af056d0286253853880f709dc09482770642030c53b8aa10142292c076842100f6299413b817b106e28ea061c07b14ca2a8413b80d502062ae40618a4b01fa26e427b800b057a2aac2bf8abb054e1d0c21482f323c640c2061c2770f6e030a081c7b904ed035613b87b7157601ec5328aa101aa26e427b87b900162ae455586c508521d0c1799035031e40b206ac27715421edc0618a4b00f6299407e832081872aec03d8a65154209dc0bd8a3b0f7203e455c89b909d21b14179838680f70354061807a81ab030c13b85e90142035427b80cf244a1cd206ac0a1149609dc3dc8ab90df60352061c2770f6e2aec35e86d91572030ca2c8277154205ec51d842905e6105a06aca77154203b41119459020d030e35e80c30206292a061c2db0812030c58780d5038e0c12081c2770f6e2aec0bd8a3b27e6238c833802313720b6c202840915421814071822912b608941f183650152062c481848307020a341828a832d36092c34483a107660eb207ec27702f628ec27480e30166414409440c384ee05ec51d87b715761ee455c802913723f6c0508aa109d2030c1c38697080a179483686e527e623ac41887e701b6109c30483692c56121453280b31162046417a82d700da0ab41258a5705aa076419540c384ee1edc55d87b91572109c30483692c561b142428a64814309dc3dc8ab9005226e40bd8a3b0f6e2aec20285e5084e18241b48fdb14ee2a84a2c9493020613a43eb906d0142299435e8409061501ee13b87b7157605ec51d8409208e433405480d5018620349fe880911de41f4241807b14963f6cb158de901fa12164808393218501ee03d89b906ca511c550448384ee1edc55d89030e8a2a0a1f5c3eb23ed0c1e1218306830b4734ad98184848f0f3c13f8246890310b46a844498892120471183b91c3d12061ca83c31c3511267108e1d077638aa1cfcd53075235421b8d0bd080e0fc4af0837102ea063a1b3c80708a10cbe05a874501bd004600882a284a70f6c129868c857f36a41d18db4851f3fec80883b71b810a0677d84391dc509ee6d983a31b7d09e6085945b0f063592133c2d304a70b54877832e847709d41338eec81d300941cf80e9232d073e1ec81c881331dc4668404b88b6) (ReplayFast.packedGroup 6 0x7fa00cc1b7003200961e88206803306dc12d810f0116011c00180c5003206dc2be81150e6e067c0128105013a382470383b91c150096012827f0e32229c166866d08b5067e08a8197031610547e6410f836e00642be819f018a043c03f80ab248247ca087c423018a4a5c0ca8003008e42a45598155021d067e0db825a803306dc00c8ccd018b0f4c0e44019836e441c00c83d1075900663bc910f00320dec0624019836e00648d8820120b656f20c5c6ad0042435a08ac19f0f6e04540cf85b1036e1d841b694d1237e062a0cfc19f066e06ac945876083570cdc0db85af251602ac1e891f3040e079c14a419f808e067c0cb84fb082a3b120cfc359035e05bc1e884230b5e06dc3da81ab199a441c1028af70286067a0d5c5af036e06ac2be41af8ec24a249e987af0f6a065c27d90770dea08aa0d6cec71a9a019c76041ab8b5e1ddc0f2919d2a4e116a0cfc7392a4e19ac16882a908b9062e0db85b10c0e0ce448783cd199a41dc22d4149878a0f2a08ac5ad0c0e06dc1e893fb258a470206ac4f50035025e3bf821f1da1006e27c84dd008e5bec3da801b032a037c00b80b101c6025c84d967d029e5a3c18c4097808e02a405990df029d006e27c804709ba035400d87e30fea005c03d80e300e603ec1e2811703d202a404b40d589f207da00dc7b50036037a04bc143239a046200dc3ff00360fd408a842101aa2404027401b87fe200404b801b01ab20fc27c80d506b21ed41f18421009e01ec19783c506aa0df438e8246803713e440080970316035426e83ff1002011c0a4807b0162249c00d418b89f2011c091c07300f5045606a84f9008e0fbc08a807500e6062a08ac0d509f25bec023822309ba048c0a4871d048e04520a4c3592df6011c04a8223282e0e7c0d68ea2824713e4b7d8047044613744808115813a505a081c699015d03e6a2391310389035603d84f9008e01cc18c96fb09ba072ca0b40978db21024ac6830b2906053a034c0590625000e001806901a9000e00187bb081a0682034c003079e10ac5fe842b035e03e40ca942900060f3c034835900c21ed40d08ebf08b2130439280b7233e025a001c06901f20d6403080030856040c0d7819507a22ff4acc84591d461c9415580dc820703e41ac800301aa1eec20685ef02064d8c1c0410381aa040c06a87bb00d2000c81182db009d040e188834529a9035607c8061029e011c121807a80d303e41ac8061029e011c00186bd020624a408a80690f6a048c0a480d504a1052608c824082470c1c1374069822a040c07c835912524dbc02381af285254f475187e500d21c8c11d819e822b1eec20682ff020603e4023892900c2053c1d380471baa2f6425f84b9057201ec2c1813f02320ff410688030fee4f5c06e4103820624a40584103879e1af403080f9029e011c21584010166040c03d81af0462036c08a883305ea092ca9e8dd5066209fc4b84115a0aa1fa410694ab0229040e03080f9029e011c1ac813f01ff074c17480a68037053c08c801a81f303e4001842b086a03fc0d8807a81ff0cdc9ea80f5032e416c07f83cf03a610d40018603029e13e426980f10206221c6a08341264e050c45c812f015210742f296a5101223bc197907c820713e4004828b117216ec0d540ff83a603e407a8197086a4f54001842b08660fb427c84d301e203fc12c81b91a8223c4145844f00620bea07fc0f5032e0cdc0018603029e4f5482d842b083a10cc07f876719c202d4197937081ff134c0788435098203fc0dc8087051501bea8482208007040c21588c30206065c07a835900c2060c00193d5024601ba081d05b00c2098c0a487a327aa040a131c42b279650240a481af0f4610ac17f83d12a7a1304877876106361a4413180011f263a242a685b50711098e0d780f9052a1e7a0a4c14900c2053c17387b504c60654121826e85cf01840a780b320b601840a793d50f6a0b9c17c92d5050d0526023814901bd0e2685e838882070c6c2db812302050f7e0238105013a384a145c4f905150ed67eb802123a90e7e92992ab04d609a48ae8d811b060ec46c442f781ea065c1be82f71d450e06751837d81620ed406e41198232053a189c5e7011e55742d692ac861b17a491240558d5a00843534053897a2d8a028c7270456065a017c02f00a2406c1d1902c80a3100c1d8900a805f40047f583bb1fe90086017865f073e00841609107083d00b61c08dbc80431984017839f1d52008432f865b0cba1a94318829b00a63f3c7fa90351eb200b493e8817103a0154233837b1c4a201c0284055804200bc1cf865b00a63f3c32e90350cc23aa414d865f1fea00b493e8817103a0152029c6a5100e1984017839f1d52008432f865d0c62192c14d837d08ce0dec93f830d00a60c4c1ef80511c2e389c9378dea87bf3d347ad8d7500ce3d547ee848280a301446de8fd123ca019c81b8fdd204d0c4e7a88ff700a23862029c81f1032095423f881f103209541ef8fd31e9a365c7e88e171d1a019c358831300a63f2c7ee8fd487bf0d34780437d8cc200bc75480210cbe197414d837d103e20641ef8f7a86fb0084017865f053601567b68f7b1e823e241d480551136468c7cb91771d0a0df47d085690f01120e3c48f5c88ff588c7df441f89063dea1efc02d1eda49f47cf439f87be123c01086610cb6)) (q (ReplayFast.packedGroup 6 0x42e3048002820f1ee400141038f6e000a07cc4f7000503de27a800281eb18b400140f18c4e000a076c625000503a6311800281cb17ac00140df8bd2000a06ed3410005034e0698eed07523b8a069c3b9069e3b8205ac0b51dfd0346001847101a23bb41ca8ef081a30ee41e18efa8197032c7be84391b0d032e1ce8480818b18ac00140b587723bd2029c0030c0e13dc09780c9025a1c040c883bd097e12b4318863304561be402940b18d164cda046c08d016237042018dcc816310e42079032815f18c4228408da00a36a41cb8ffa80d70eec1f38dc0809f2d7ca188bb0808f000c2329300802f1a1c02a40138846418417f40038006004c24540038006053c009935f008d000e046800301a60c640578013008e13e4058880d28720b3c00b96fb225e44c4114804f00f6036c03540b18006034c18c87010276004c02384f9100241a49fe90a727e602a405a86bd080e02c4185926705ba004c02384f900061cd2058c0c5016101aeadc812d084a01aa062c405080e200483493fd27e602a435e84c505de0bb475187c724a60ccc1ea9304811b416c062814f016a0ff400180130272011c055804f0846023406980df01624aec85382d900f6238c1e896fb002e03b406540c5811a102c49382190701023682d801308be011a00dc2491b0e0f047c540038026011c07a819709f2000c046801b041e0c9438f850103760dd200dc01b0026011c07a819709f2000c1928501252606ec2b38887017f02740e340a7813a4742046c003064a006ca1485bc8037004c02380f5032e13e4001808d041e0c942809293037603c400e809d003611cc1788f031df23b9488983a31ddd006e009804701ea065c27c800300360c9494980f1041e14040dd82b50039027601a8264811b006c0018013008e05c4192401b8026011c00180f5032e13e4107801b064a140494981bb01e20c5c145401b8026011c07a819721b6004c17b804680270234009800303d9004e046810b02d6029c04e80bf07b6042c0ca80130f6a006400080c500360912062d1671d820aec76183b7076235341638ec88037029c04e80bf07b63afc04681950f6a004c0a78ea300360ac4130819b069a518a00dc09d017e0f6c0ca808d014e006c0628f3504f1031604e80a71d4602fc198810b011a06543da8013003200041ed8ebf029e481c0f98e3301d20d2c027828706460a4a05fc09d021602340b583d102a90276053808d04ee090c0a7408d80c203942058061021645d4009808d22c256b405f818522b2015c031805f013a029c00980110e0204ec05a87451ab9027600980830ec217c49198535013a0314192409d81061d842f892330a76249c04e83ab027902fe008808302de0f6c1e8831b0ec2047c6c7408d8026020c08980a7084a004c2059175011a0e448af80d107b9023613b80a7084a004c20591750e02042c1c696fb0036359405f808d065a0ca438c82d706a60374493813b016a0c6407c8103101903861ce8f8c814f029c03d81270846230a060c40b02de030201ed0e102fe00f401b8356814f029c069810b00060782053c127022a03843dd840d0342029c49481190026074c0858e3301ee060c038902305b608fa053c013027e053c0e9810b014e02c2070c223032e042c18880e10df60cfc083412782161eec041816a822b020c3dd40118022004c08a816f024504560088083088d044e0b7844681ab0b2c169803d274d0316901857c802301b408592a90bd601cc0bd8011273618ac25a81ac813b018404e821b01aa3edc0cb80830426093c3a2896d043902767db809d01aa05f40cb409d8816018408985208107042c03087b70106018408581050f6e042c030809d01070c44041409d8f6e1ed403086fb032e0cfc04e8df88183437c43e885b018204d48c9801d036a0042026c39d072a3612012cd891f320fec7d14019803200940628115009a13ec39281259a9a3b241ce8ec6822b03140128019022a160c2d783d10846049427c8bfc824b000c21184fb0e4a1ed406a968f217a053c18d82b11742066c6c78fb102b610e420d40c5804a006408a80c50b5e07e440a9661024a13ec3da8446824b049c09285530d820bfa062c1b7018a33340128019022a1cdc2be8779033e141498585cb0a8214f40d5804d89f201320d5c4b3018a13ec226871d0c8a0b9493c817307ea0fccb0f419fa516009400180c50846006408a81b7280a2ff427c87b52d1e47cc18d81ab2719009600c81b70c0e16c43148025018a3334a02930b2caa00c494585d511ca218c3dc84b500a2116a0a2c0ef08760692012c5b1036e0092028c6ad07a600840cf4019822a00642d885af07a201440fc9661028906ae13f83de828b0bfc206844680a306ac00c85af036e01440d881af028906c602880190b6206540d585af036e06c40d7d107032247142284051803216c40ca81ab0b5e06dc02881af0363597c16883ad22ce15940c841afa20e064494382d480a300642d881ab028a441c0c8866500a218cc31886ff0156011c0aac1551d7d05162d885af036e0eb42b28191250e05120d5c0190b5e16c408a81b703561ab41e887b5021e06bc3188225063609ec7ee9218835f1aac91a8598835700642d785b1022a06dc1e98021021e067c0d591f3220e09ea0d5c4230f6a42f418d419f83161664353410fa3ae) (q (ReplayFast.packedGroup 6 0x1541c1868508de578c7b640ed95be2fc496a8bf8815f1d840d28d3c804f38e40ed8ed6803f007c0138d5b07823bf200fc01f1de5012609c80a701b204ba013cd5b003e031477983e51e09007e00f8443004e0c840628027003e0d1c1b24027803e009c0ea8efc804f1a1407b8054803f007c7d68ee90eaa444c00280d123a1007e34b801f1b4a009c00d8dc5072a36ec0248dcf237e34ec06f84a701da441c7878d7b015e152409d82890bae3c642b686731a8d03b606f84a7090d02be3f292a50a9e351a024c0270f223712013c049023e4a1c6b686510ace351c2b28f0f0ab604ec34b91ef1a56441c0138d7b1e32190440f881904aa0d243c28dcf239e0baa024c1270a6208646e7401f842a007c1cb80ed1df9007e10a801f073a0e5c812801b00e603dc23a401f872e0e7434b8049204a007c877852d21de3d8495292ed00f23a6c78784b51c5a19041958de4803f0e741cb8049204a04ec1448f33055a0a0c8838f61096a379409d854901be129c2eb91ed0ada3c3c74d83850c82208c41287f10fba47c400f8e651c5a00fc057837a80930e5c07681ed0436152408f85650ace4a1c7878e971d52580c88380490ca20ab47ac83850c82207c41188190fe209548f881a30692397c098911a843703b40938531206a08667ee963c824f4444093846283db045408c81712222049e318847881db03b409384a703da175c2ad911108c6003c2874215872e1a5c18780c51fe9084e07c846c841f0e1c69b406b80d636d41cb9010841b0e541fd8dcc840b0a3c0fbc2bf081e0f047f741e781f203f206ec3e7077634da00dc0dd03ce006a06ec01b01ba46e477781f701f23c0c1dd8ef883ef006c06e911f01f20e820cec50923dd006e07c80df033a07dc00d80f91df107de07c824881bb04ec06e41e7816a079a075c22701d5067607c80f5027611b2070c0e1033907c6282816283db044c09395d083cf03ec03d40e183ce0f9407041e79b060f0c6c441e58d0a01520f0c437083d072628485b8836b06d477541b79dae3b6c2018ed2836b3c042018f0c835f11b40c840d788da071a063c0c701ad06b60d281a71cc106767d1819d1b0d032e8da914280cf032c7bf8fa300ce36220cec3e71ddd066e38f90d6833304ec08992ac828f447c171404b8062114c08a80df0032141495081b10096066a044c3db0391006600c803108a6045404493e303163b44244878f1d8d022608a80190062114c22d404b8276297c2b7816a8033045401a845120ea0d7c00c803108a612dcb428146806300c4044804b01a2114431884671d8503460a78505094e0682048cb6b144d012e025809125860454068846722523c240e793d281a3045409d850521ea07ac3f540918096045422d404b81a21c9401880210d4e1a140c5811505923e2c768878f1da900c608a804b0062067409d80f50032024447081b6812306ac09d85772416116a025c19d022a016402e80190332116a018c19d039204540e980910062080c02581ad1c9a392c72888e1085a394a0d6c549035e1a5c0d68575036a3f043c58fc2836b0c0476c41af91023b6a025c115039202440188203009615d44709128809700cc75380311c6e04540ce801900965acc77086591d6a3bbc14e8513103649c2025c1c9022a012a048c13b022a037404841ad9f7a3f1c7e483011c99067609d811501ba06749479248833b06b409d811501ba06740e48ed4835b0d7c09d811501ba0674778879706be04ec08a80dd033a00d480990750f26405a0cec035249506662be868302760d0a0b9c42904ea289a0b5c0df2165058e09d8055031619a2079c41504ea2fa2069c05503164af2068c0df02d502d607c807f01ba04ec888808b01a202d437280d301e6058c0f640f3811607240688199016a1b9407941638e4e12fc22d40f3833a45d2069c0b50dca022c0e480d103320374042807f01a6474478e96b3065a04ec18a40d381f201fc06e813b2222034c7728eef07463be2069c0dd027603e403f911101a502d606e813b01f203cc0458fd700fe444405a8f0681e703e403f80dd027644440d6808b039203440cc807f01e6078437d40f381ba04ec079808500fe44440dd8451016e022c0e49075028d03ce06880f3017a1bc403f80dd011607242e88173036a44a2079c0f900fe037409d91110e2e03442e9808b0392471c4659221017a154c0b181af2c8a1f140f38335223241041dd901881a303e406e80d101f204ac0f280f300fe037409d911101161bec23e81ad03db5abc1f48fa305e64ad20d6c1ad03da409c1e1900c83db0e541dd9014835b40f480e83b9205d0346068871f2671034607c80dd00fe04ec888808501a206b20f3c77f22320e541dc964683cb037403f810b01f204ac0848085001606b20f0d175015625141f54003861a000a0e5c235000501a60348002838b106400141bb882e000a0dbc237000506d60f8800283634fec001417b82f6000a0d7ccb9000506b610a80028047008c001400b8016000a0d5c3e10005068621f8002833f24b4001419ba902000a0cbc43d000506567948002830b41bc001417fac56000a0becfdb000505c69fc800282d74e6c0014155a5e2000a0a7d1b1000504fe8bf80028277181c00141398c42000a093c61f0005047e2d68002823316cc00141158b62000a089c5e70005) (ReplayFast.packedGroup 6 0x56606381750232041c83d80f3058e0ddc3ac8370818f05640ba8119039e080c02c80c72b26502482d81d082b304640ba90f50356564c104820107b222040ac407d80fa33d40818d0502d22ca40b7806102f621f49488b9d0b2e050c64f8193078a1d141ff81c303c60f8c3fd416980fa33d40bb8aa1023205a400d8a1a82d305a40bb8aa1020e040c6828d032862583461b417782d2040c68292bb282505a62a4941a80fb1804661905b0206327c682807d0286056c43e8b2882bb142c28385b882ab14340e44147823e066206bc50502c6035a077c0ef0cce3922099c3fb041a0e542a78d4481e7006c1048035294d011e13d91d1008d018e03180f2819b04540f680cc82630264768406380c60f041cb8ef08203101484b40f39dda0a5c77d40e5812a017488f90ef02ed01be072887d08162d9c03740ed849a0d240ab825c81af047c03340c98942128c32284610039031e08981691e75003600680c7019e0412063c00d0812008c21282db150e031c064923b2a6d032616d84252a2a48eca2140c78046109400682db150e24048b090c3058a55e41b190d0801b10240068023208e0b6cad6871f060a1adc8d688212d3500362048105058603e439a812f001a031c042c10704f9019603280ed243e000c2b3808480cb000c08a80d70006045409180c900f5007e10780651cb20f0472e4003824603c409c801f01ba06cc0fa8155005603b490f9287000603cc01d84ad08a218d4b5840f3822246ac4f14003ab5a456408093370005037601585b8804f009c6aa4065841e03741cb8e56808f115477b83e71ab9007e079812301da487c015801f266e11440838807028d007e0788047022a03cc09180ed243e00ac9438007236e1574255801f020605f4083945b06120c7451389eb0fbe38540df4047805616e407980ed243e00ac94381f500ca4cdc22880470c6204cc0984065805603b494381f501be01940798123243e001425581ed02620aa44a28147a8b60c72098c77f0261019607980ed00560194aae96c280cb03b40fa838b243e00ac94382a900ca47ac31e8631088211442eb810b054103ce076802b01e504ce22b82a8824703b490f802b025e03ce01d84510c6a110409c91ee81db11940e3408d866a1dfc04640cd8eaa4bb404640bf85462cea015c02b0232033405f40d780ee01ea05fc1190056025405f8d5101ae1ab46ac8403018a0a4206bc1190056025405f8d51023e03dc6aa81a308061d546ac40bf820e02fa066c07b00ee032603989e2817f00ac08c80bf0192048c23a40c9817e1ab406280c900ea03cc77d40c9817e00ac35680c502323bec0b989dd00ee26ba05fc02b0d5a046404a8d59027200ac0628119012a11d408f8d5501b20eec08880791aa502166aa80639ab20eec6a9402b827203e4015812b01b2018c02bc0f9054a3b12015c0f900c6046402b86ad010a02fc0154085827203e409080d90321015e04280f900c60464064812100ae00ac1cc809d0e3e071a064c0f9027204bc06c806301f201fa042c06301f204e408c800905fa00ac0ce807f8346107a031c0f900a7047c236405181f204b4095805d280500ae07c87408043041c07c81150042051c08c80a700560dfc35640218042032408c811500a201fc0fc808b010a014c9439075266e455c9ce83770c6200bc8f587c5020e32d45ed8bf917e21f0c56f4053822a03e406b405181f204540d78115023200ac064802100c6014407c812f015204b4943809d20ea4cdc01c80cd00a618c4a30925101da0dcc65a406380a203e4096877f00c6027499b8727253214bc9288131866a01aa031c77f01f2064404690ef2bea0cd2028c0f904cd00e607c809d08a1008608380c901f2018c35680510042022c0d981a906ba04bc09680391015018e06482ff084602ac1f6813100c601fc0f9808b04b104c617f8119022a03e404e8451016e13040f990fb025d018e08a80f9025e04b40c890ef00c643cc34790fb0759032607c81fd025e02a409681fb023204549ce80cf01920f6c1eb83d104d204c425f91d12c721144081802f0c62518408381a5196a0a7c076406b80d63eca098c1fd01f200ac08a846d06c100ae08a83a3081e084c01581fd1aa500ae07c84430056131405e9315022a084c20783a31aa607e40f9855302820fb4209402b81f2045423680f903aa04bc20783a30886074c0ec827b033634d4015844b0a2e21843f6813103ea350c099815d06920d441818d66826334d407c812d025e074c0ff8d9500be08f409888f0833703e40ea844303b209ec20783a303f6365422180f90322196c0cd878903ed07660ea844301f2064409780cf0232501a0eac1150116084c08386ad080607620d1c3610746103c6c14053803e1c2407c822b1b120f047c68053245100be01780f9034608ac096929903aa0642029c0f900a5075607c81a304561c0404e836680a704b494c8052834700bc38080f911ce015434280a703c100be38080f9034607540ed802f27c6062c02a8fcf1e1e4f4cb56402f81f200ba0edc1d5034603e40ed802f805e459411541db83aa068c38080550d0a095a0eac0f903a9068e07c81a303ab0d7c115803508a21c0440341a381f2040c3b081a3045607543848f7f074645947c641d582061d840d180f9045645940f341a38e0203e49f1818b11ce)))) (q (q (ReplayFast.packedGroup 6 0x5e00580568027027c095400f8182006c00780f900ca00ac00580030376014402e801702424a64017920f221e473488380ad0c6218ec8a384c50d7a041c0818013020e040c0bf816d0dc5003e07c8281001700fc00d8003001600dc07c809d0162146c0aa80bd062e05740028029001e1c9c1158c04801f002c00d803f22c6041c403400b820e00dc01980f9013a006c0058039071e4a1c01f91bb005218d400286330c62006c00185b9006e05ac06f80f90422040c9af86f50456003c2c084b720b6062418b8c04801f000c03d801b0b7203e402c846922663454881836b001e06940d68e690776396a005c037071e05ac00d803f005203e408f802b062e067409580410e4e08ac00582c303961dfc09840418016041c37d403f81f200cc0148062806f04e400d4033803603e402980f9090a00e2014c10701f2029c00d811f02721494005838f02d647bc0c580f90e6a00a40e581308063000c03d402582ae056c5154005820e496c001807b004a001403b832701f6370a002c0c50062009400280628063041c92d40258536000c0188025008100c614d8003006600c40028057012900ce01f8003053600ac0198005038e4a1c01b805b228d00fe09d829b000600cc01f404180360252019c0f9012900c61af80950056006a007c1a700f50016883800f05360014aeb801780ba00cc0174005801e005c002855b08ca0a6c01580030276441c0bf803101f21f1421784310206517402884610eba05ac08482df01560fd41ee837911723852018c00f002e441c229829b00623852002c00f002e114c14d801b000a00c60188094800b00140078066804b000c06e40178536000c06e800300f646e488380fb1aed003e08381e4800b0a6c8f4829b0086037c00280f90006006c01284ad025d001614d8043000a12cc02392870056005a002c29b0086441c002800f063a01d46c28e15220e0a6c021925100824a1cacb95db0056061402292ed254a04cc3f2400f801e0a6c021910724a203dc25a8047250e010413695972bb62944015815f242206142e88079254a1f94a05823901221c0c1fc820102c1011e14d8043220e3852007d1070536010c0074005a20e0a6c0218005001f19b470a4005a11e00140079229027611440649116804b0a6c015855f0b71005e00b8024808b005c7d1404380ba00de01a802f8006024a016c0031a920a6c1ee92af2bad00860c180ee8033531c9024017809a361c1cb8f96802732d46018adf037a2fc2004c407042d000e0048003002e046400c8107020603140168127002607cc03186ad23a2063ca8b825f289a044401089ff1e01004e00c801702320314016812700121f940099157016e00ba009c019002e046400980c5005a049c0878062805b005c0628019020e00b48dc8017020e031401681f3003200243f281c7031600be017810c805b01fc0f28280804300240174013802e0314025810707b602241e880090032004c10f8099066a01d420a8d848027005c08383db0d5a0224066806a8013000c00b8019020e03e4010800907ae0f6c1e880890d5a04b49969569271257ac2088335011a07b40354009802e03e401080030232006408380090116094c0968049141e01540c591df005a08143438013008500260048017004203e400c81070d5a048c01b91f30efe3e8404c94e9066900de0ff80032b4253ccaa3400981f2000c00b81190032041c0fc81ef025e04b40bf809b00121ab49fa80f924a247cc19a808d0efe049c035400981f2005c0fc812f006e04b415e81190032041c1298049141e062c0c7804703ae1e2410240038206005c0628003001200be08381730089000e05a8017005e0f4400193df271e09fc0f98848800700bc05a80170232006400180d303021d82069c02f002e02d408c810701a6101c1ad966081a73bec0a28f00805f00bc05ac425020e015435688e70d0e42c49c7402f805e006400b877f0012000408c81070ec21d74a769077000605c4086402f80321dfc8954009802e046400c810701f200840559375067a008c09c800928ae02d401780b1054e015407e40b58ec21dfc04c81a5207100fe06f80f4803b01541da86872731005e00c8017016a09143f24017802e03543468019003a034c01f9529055d00fe1eb8158803b005c00c83d1040e0074074814d08d643bc009401d81a60f44104968f20b600fc1038135030e14ac0d9816b0039035600b801921de0382069c01700cd031e01f817d02ce065a025c0192bd5005e083804b018e0f4400b8012818f030400c83db020e0154473868708f6031c07940c1820e1ab2025c0190efe1a0c00c810707a20bfc104820708120e9402580b70d51012e82d80d48033041c08a804b0d5a049402581070d5a0f6c08a80d302c60154343850d03e2006c00c80c105964fa41044125a9da04fa025c103024a05a40188453022a04ec089804b0a0a22dc0d881eb2add05a60838018824b04540924159aa2a04fe00d9409053103ce3bf8fa71ee61e3c7dd40c78efe3b44021d6af0ee202640218c5e8097031c2278119003605d40898169039e080c0798059009603a425384b50bae14a428486cd003a44fca7694090209012e0638175023205a40e780f30036041c02591b902b2044c09f94ed020a2194224416982ea04641eb820882b3056408383d90d59) (ReplayFast.packedGroup 6 0xb0402880350375001607380010319000e0e98017000a000c86f806f20ba00a41ea83f1001206ec04280812bc10016081800101f6004c5d0801d002a074c005800f0766001402a80850eba0ddc5bd948f1581003e00080fb00262e8400e801503a6002c00b800f159a2b043a183d5000a020476f400f8002004c5d081d3002e03ec0368153212e003c20284010fea32dc5ae880107aa2fb40549306803b00040098045291e012a00ac00103a6002c0098ba1002e03ec1a483c5004a1d243b08e671caa014c1e78e6905e601144bf804880270184081817f003a0d240358013002a1d84046808f1c7d004e17981d302fa00741a48103002a1d8403d801302963c3200ec1d3002e05f40e980fb00f653b402380050027109c00e80132a7d00560bf817d03a601a4049809f002e113c01e807b037600fc831400f81f60052000c0310002003c04180fb005b01cc006400f8062074c000804f0446020c07d80871bee03146fa400d9aaa03146ab400585e63c0c062800c8003003c002802d0f46013486f807d00820002002c077005a00140448ae916421b143a18ecb00ae3b3a044c02d00ee437c3d18089088a3b2a044c089097201540064077800a49ea026c005165100b60028d0500062ca2002c1031a0a003c0028059186d005603981e8801b0bcc0488efa800b003c08182230062003406280152186025c02680051a0a2fac95d94ed193d0056111801500ee02446fa400d84460bcc07d8f03076a003402a91870d0e57346384019820e00b2005c00b0031004600880c68143002c065401d820e0072037c00b00dd027e0058146813b004406c409b820e02ba04cc00b01c9020e005810702e5000e041800280ab041c02a40698016004403440978016030a04ac1070131024e005962481231054001407380e6000a047c1070349023608381a6811700442584089820e0a9a043c00b28f10206083818e80ff002ca43407b80161a6a03bcb61000501d60088b4a80e3002ca26400180160002035c00b24b1019e005946480cb516c001406380220da202ec00b0022514a02cd4310005015e083857e80a7002c8e940518016023a027c0e30005013608390d08097041c5d64049820e2e0a023c107196901160838aca807b004401e40438016041c021403f820e062a01ec079254a08ca001c03f0016108c001807b007a01141e383c513c64174502403d801600f40818a28807b002c510800300f6011c50f803d139621f47db8143017227aa023c1070016289c001807b1442165c1798047139617940a4905b1409011e083800b144e0bcc7db929113d6598c502403f8016000c03d8a09077e00fc022c00b020e000c0818a29009203140238045143d011e083800b000601ec07d8a2705e6011a024c1070016040c514800300f603ec51382f3029e287c023c7430bc224e40b289cb0d8a3edc4f54023823e008a022c0d10087051c06b404180220c7c0a7403f8016025a01ec405017500e60838b98806f041c6014033820e2b7a017c10717e1004e00180128053002c02e9508802304e40058011027600a400087b51a3900a608380110062042c5d7819307d2003c01480e30016000c09d810b02f100a60058011020e289a008c00b027600445108031027211da008c13b002201f467e40118062004407180370326002c001813b021639c42ec8dec80230044274813b01ce00cc085803916be1c04017842508660f241e78b7d16a600a4959959480731c0401784250006042c48082db12062df47db803d005100be005810b020a1bec1428b611bf100462748031005e038c01b955510221f9cb50803100e6004201bc00b02761f92008c00b002200dc01780e309d204ec2fc959b022e02a43f2840901c604ec0189555101a200401f8335020622cc8458e03028600e42199307084a315201cc039006100fe0188423086600e61d98c788023002c01b8409005e038c274813b006202fcaaa88110fce5a8401c90df00225b5a01cc13b026e148a01bc00b005e04ec0188037017e555440887e700e608ba01bc00b041600bc274813b006200fc82d8039006e03fc621403f89d204ec018934b0166541c08d8193199500e609d8031184632bc0598193023500deaaa81930252203a017c4e9005e00ce0858409081610340278ace805f002c085813b00622e9c3b88b8520b62df41e284230b2e00a40a18433079e00bc5a9959500e252c434f8b5f0ff21f9c414811d0566036c432827322bd00be08583cf2506530c5a94029827600c41e2810b174e165c43e8acf02a2522c5d08029079e00ac722402981d2393a011c14f00460ad40148505022604ec2eb8135005e4b9ca67402f81ee04ec05082b680530344ac940238a0a04ec203811308460cec05282b51a29006e00185b8802f002c04a401580160412009c00b2365003e0838d02801700a400d80f1001e005c01b80f908da156c2eb800b062e028c009400b8036005c23280150016033c0bf80230389002e00d802901f2005c236945d002a18c42ad800f0102441c2329113010e002c01782cd04e251d40a0836f036e003c0148081002e006c88983af001603e47688789036900be00783d5003600a407c801708da517431d8631023e003c040908f2226002c9e9810702061b8c11581a5036900a600580f90502005c07c92750259)) (q (ReplayFast.packedGroup 4 0x19401d821080170024062800300e602446c240058006002c03980051aa9002e26e80090b06000c01640098006002a000d05b0012000c00083cf0056002e07d80731aad0026003800303be031403980270122011c1e28d7e8003001c43e80030002040c0be905b0022003c0ef80c500ca067c033800b00120b2c13f8070801f0044000810320b64f54211806302fe0f3c1cd800f000654a413592ab0c6243cc0e0401180024f54211806302fe06e40be81d3081210cc1c983f7233601c403a400f8ec2001c43e800303a600640104009878e0022005c761000e21f476f80eb011e38d4116805901d900263b0800710fa03ba000d05b00022e840048007000601cc69840098002001c43e828c800f01cc07d800700060014006400782fe04d40be805f084e0184081800303a603ec039800b002244cc0ee8007001e004c0e085750ace15b409e8dc71b86068403f878d29da0022009c427018253b402e400f83a6003a008c00b02fe04d40be805f0006074c011800fa0b60732005c42700c2074c0c180110016010c03081d30306002c0018427002205f403c82e08017065400180c500c9002603980fb05e60c9c0198037020200ba002c0010122020c01c400383a6004c001809f000a074c0098003013e028400b83cf013247cc0e9801700b6) (q (ReplayFast.packedGroup 2 0x140be80090006001c00d8079000206ec04e808b00c9000600380730012160c000800300160254048800c801700fc768400780e600140bf81030012001c001811f0ace002c007809b018a004400f400f8016002408f800710fa02340078011800a109c82e80c0801f00140bf80090ace000c06280f10382) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33390 : (runProg 6 (evenMask 217) (s33390,get4 s33390 0) p33390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h96 h100 h102 h103 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s33390 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7754,(R u1 Z9 1)⟩,⟨(R Z613 u80 80),Z4833,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z173,Z3707,Z173,Z173⟩,⟨Z968,Z4989,Z968,Z968⟩,⟨Z1829,(R (R Z5583 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4042,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1139,Z5121,Z1139,Z1139⟩,⟨(R u45 Z2090 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,(R (R Z7465 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z507,(R (R (R Z4587 u63 63) u100 100) u127 127),Z507,Z507⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2241,(R (R Z6819 u24 24) u88 88),Z2241,Z2241⟩,⟨(R Z3049 u124 124),(R (R Z7647 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7785,(R u1 Z38 1)⟩,⟨(R Z722 u77 77),(R (R Z4893 u63 63) u127 127),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1567 29),Z5441,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 Z2467 128),Z7145,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z993,(R (R (R Z5035 u63 63) u103 103) u127 127),Z993,Z993⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5632,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2647,(R (R Z7398 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z380,Z4138,Z380,Z380⟩,⟨Z1187,(R Z5165 u103 103),Z1187,Z1187⟩,⟨Z2161,(R (R Z5865 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2878,(R (R Z7503 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z535,(R (R Z4731 u63 63) u127 127),Z535,Z535⟩,⟨Z1400,(R (R Z5297 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u60 Z2258 60),Z6841,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7665 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7821,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4930,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5497,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z7204,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3829,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1025,Z5060,Z1025,Z1025⟩,⟨(R u102 Z1971 102),(R Z5683 u103 103),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2738,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2738,Z2738⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4251 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1292 93),Z5188,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R (R Z6767 u24 24) u88 88),Z2185,Z2185⟩,⟨Z2952,(R (R Z7570 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z556,Z4755,Z556,Z556⟩,⟨Z1427,Z5336,Z1427,Z1427⟩,⟨(R u45 Z2298 45),Z6861,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z7690,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨Z1811,(R (R Z5543 u100 100) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z7269,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨(R u93 Z1082 93),(R (R Z5087 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2036,(R Z5774 u100 100),Z2036,Z2036⟩,⟨(R u102 Z2780 102),(R (R Z7444 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z488,(R (R Z4418 u63 63) u127 127),Z488,Z488⟩,⟨Z1342,Z5222,Z1342,Z1342⟩,⟨Z2221,Z6793,Z2221,Z2221⟩,⟨(R Z2995 u124 124),Z7613,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z585,Z4797,Z585,Z585⟩,⟨(R u29 Z1470 29),(R Z5377 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),(R (R Z6979 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,Z7721,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7770,(R u65 Z21 65)⟩,⟨(R Z617 u80 80),(R (R Z4848 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5419,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2412 109),(R (R Z7110 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z181,Z3715,Z181,Z181⟩,⟨Z972,Z5000,Z972,Z972⟩,⟨Z1833,(R (R Z5597 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4047 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1144 u88 88),(R (R Z5126 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R (R Z7471 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z511,(R Z4635 u103 103),Z511,Z511⟩,⟨Z1382,(R Z5270 u100 100),Z1382,Z1382⟩,⟨(R u60 Z2245 60),(R (R Z6823 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3056 60),(R (R Z7652 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,Z7800,(R u1 Z42 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z4903 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5469 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 Z2475 128),Z7149,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1003,Z5040,Z1003,Z1003⟩,⟨(R u102 Z1954 102),Z5638,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2676 u124 124),(R (R Z7403 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4163,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,(R (R Z6719 u24 24) u88 88),Z2170,Z2170⟩,⟨Z2893,(R (R Z7509 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z541,Z4738,Z541,Z541⟩,⟨Z1408,Z5305,Z1408,Z1408⟩,⟨(R u60 Z2262 60),Z6846,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7670 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,Z7840,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4935,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5504,Z1736,Z1736⟩,⟨(R u113 Z2521 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3835,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1035,Z5067,Z1035,Z1035⟩,⟨(R u102 Z1975 102),Z5694,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2759 u38 38),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z465,Z4307,Z465,Z465⟩,⟨Z1307,(R Z5198 u100 100),Z1307,Z1307⟩,⟨Z2189,(R (R Z6779 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R (R Z7576 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z560,Z4764,Z560,Z560⟩,⟨(R u96 Z1440 96),(R Z5344 u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6869,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3325,Z7699,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,Z4967,Z930,Z930⟩,⟨(R Z1815 u100 100),(R Z5560 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2556 113),Z7280,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z315,Z3876,Z315,Z315⟩,⟨Z1095,(R (R Z5101 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2040,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2040,Z2040⟩,⟨Z2793,(R (R Z7448 u16 16) u80 80),Z2793,Z2793⟩⟩,⟨⟨Z495,(R (R Z4465 u63 63) u127 127),Z495,Z495⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨Z2225,Z6799,Z2225,Z2225⟩,⟨(R u60 Z3002 60),(R (R Z7633 u24 24) u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4811,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5393 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7056 u24 24) u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3397,Z7735,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,Z7774,(R u65 Z26 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z4866 u100 100),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),Z5425,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2446,(R (R Z7114 u24 24) u88 88),Z2446,Z2446⟩⟩,⟨⟨(R Z190 u100 100),Z3724,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z983,(R Z5015 u100 100),Z983,Z983⟩,⟨Z1837,(R Z5613 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z7356,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z4073,Z360,Z360⟩,⟨Z1148,Z5133,Z1148,Z1148⟩,⟨Z2136,(R (R Z5849 u63 63) u127 127),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7489 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z518,Z4667,Z518,Z518⟩,⟨Z1388,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1388,Z1388⟩,⟨Z2249,(R (R Z6827 u24 24) u88 88),Z2249,Z2249⟩,⟨(R u60 Z3066 60),(R (R Z7656 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,Z7805,(R u65 Z63 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4909,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5483 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u113 Z2506 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z258,Z3773,Z258,Z258⟩,⟨Z1013,(R (R Z5046 u63 63) u127 127),Z1013,Z1013⟩,⟨(R u102 Z1961 102),Z5645,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2682 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4183,Z406,Z406⟩,⟨(R Z1199 u88 88),Z5176,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2176,(R (R Z6749 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z7546,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z545,Z4744,Z545,Z545⟩,⟨Z1412,(R (R Z5312 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2275,Z6851,Z2275,Z2275⟩,⟨(R Z3209 u125 125),(R (R Z7675 u24 24) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z901,Z4945,Z901,Z901⟩,⟨(R Z1762 u100 100),Z5514,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2526 49),Z7241,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨Z1039,Z5074,Z1039,Z1039⟩,⟨Z1987,(R (R Z5704 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2769,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z471,Z4343,Z471,Z471⟩,⟨Z1327,Z5206,Z1327,Z1327⟩,⟨Z2209,(R (R Z6783 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2978,Z7589,Z2978,Z2978⟩⟩,⟨⟨Z564,(R Z4774 u100 100),Z564,Z564⟩,⟨(R u96 Z1445 96),Z5350,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2318 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z7708,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z158,Z3654,Z158,Z158⟩,⟨Z934,Z4973,Z934,Z934⟩,⟨Z1821,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨(R Z1116 u24 24),Z5108,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2050,(R Z5819 u103 103),Z2050,Z2050⟩,⟨Z2817,(R (R Z7455 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z499,Z4496,Z499,Z499⟩,⟨Z1354,(R Z5237 u100 100),Z1354,Z1354⟩,⟨Z2232,(R (R Z6806 u24 24) u88 88),Z2232,Z2232⟩,⟨(R u60 Z3009 60),(R (R Z7637 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z599,Z4819,Z599,Z599⟩,⟨(R u93 Z1489 93),Z5399,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,Z7741,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,Z7780,(R u65 Z30 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R Z4881 u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1536 93),(R Z5435 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7129,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z988,(R Z5029 u103 103),Z988,Z988⟩,⟨Z1843,(R Z5626 u103 103),Z1843,Z1843⟩,⟨(R u60 Z2633 60),Z7377,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z376 u24 24),Z4115,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1171 u24 24),(R Z5150 u100 100),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2157,(R (R Z5856 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u128 Z2871 128),Z7496,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z529,(R (R Z4707 u63 63) u127 127),Z529,Z529⟩,⟨Z1393,(R Z5288 u103 103),Z1393,Z1393⟩,⟨Z2253,Z6832,Z2253,Z2253⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7661 u24 24) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z7815,(R u65 Z67 65)⟩,⟨(R Z776 u77 77),Z4919,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5488,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z275,Z3825,Z275,Z275⟩,⟨Z1018,(R (R Z5053 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u102 Z1966 102),(R Z5666 u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2720 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4215 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1273 29),Z5181,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2180,Z6758,Z2180,Z2180⟩,⟨Z2946,Z7554,Z2946,Z2946⟩⟩,⟨⟨Z550,(R (R Z4750 u63 63) u127 127),Z550,Z550⟩,⟨(R u60 Z1417 60),Z5327,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6857,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7682 u24 24) u88 88),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,Z4952,Z920,Z920⟩,⟨Z1782,Z5525,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z7259,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R u29 Z1044 29),Z5081,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2002,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2002,Z2002⟩,⟨(R u102 Z2776 102),(R (R Z7437 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z476,(R (R Z4366 u63 63) u127 127),Z476,Z476⟩,⟨Z1333,Z5217,Z1333,Z1333⟩,⟨Z2214,(R (R Z6787 u16 16) u80 80),Z2214,Z2214⟩,⟨Z2991,Z7607,Z2991,Z2991⟩⟩,⟨⟨Z574,Z4782,Z574,Z574⟩,⟨Z1453,Z5358,Z1453,Z1453⟩,⟨Z2329,(R (R Z6938 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3351,Z7714,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3684,Z162,Z162⟩,⟨Z959,(R Z4981 u100 100),Z959,Z959⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,(R Z4011 u100 100),Z334,Z334⟩,⟨(R Z1121 u24 24),(R (R Z5114 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 Z2072 102),(R Z5824 u103 103),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2836 u103 103),(R (R Z7461 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z503,(R (R Z4511 u63 63) u127 127),Z503,Z503⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨Z2237,Z6812,Z2237,Z2237⟩,⟨Z3045,(R (R Z7643 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z606,(R (R Z4825 u63 63) u127 127),Z606,Z606⟩,⟨Z1500,Z5404,Z1500,Z1500⟩,⟨Z2382,(R (R Z7078 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3436,Z7745,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7755,(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4836,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),Z5413,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R (R Z7107 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z175,Z3708,Z175,Z175⟩,⟨Z969,(R (R Z4990 u63 63) u127 127),Z969,Z969⟩,⟨Z1830,(R (R Z5586 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4043,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨Z2107,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2107,Z2107⟩,⟨Z2841,(R (R Z7468 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z508,(R (R (R Z4588 u63 63) u100 100) u127 127),Z508,Z508⟩,⟨Z1370,Z5254,Z1370,Z1370⟩,⟨Z2242,(R (R Z6820 u24 24) u88 88),Z2242,Z2242⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7648 u24 24) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,Z7797,(R u1 Z39 1)⟩,⟨Z724,(R (R Z4897 u63 63) u127 127),Z724,Z724⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5442 u63 63) u127 127),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u128 Z2469 128),Z7146,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z997,Z5036,Z997,Z997⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5633,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u60 Z2648 60),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z383,(R Z4150 u100 100),Z383,Z383⟩,⟨Z1190,(R Z5166 u103 103),Z1190,Z1190⟩,⟨Z2162,(R (R Z5868 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u128 Z2880 128),(R (R Z7505 u24 24) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z536,Z4734,Z536,Z536⟩,⟨Z1402,Z5299,Z1402,Z1402⟩,⟨(R u60 Z2259 60),Z6842,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3158,(R (R Z7667 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3569,Z7828,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z5498 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3830,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1029,(R Z5063 u100 100),Z1029,Z1029⟩,⟨(R u102 Z1972 102),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2747,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2747,Z2747⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨(R u93 Z1293 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,Z6770,Z2186,Z2186⟩,⟨(R u60 Z2958 60),(R (R Z7571 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z557,Z4756,Z557,Z557⟩,⟨(R u60 Z1428 60),Z5338,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2299 45),Z6863,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z7695,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,Z4962,Z926,Z926⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5545 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z7272,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z309,Z3873,Z309,Z309⟩,⟨(R u93 Z1083 93),Z5088,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2037,(R Z5775 u100 100),Z2037,Z2037⟩,⟨Z2782,(R (R Z7445 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z489,Z4443,Z489,Z489⟩,⟨Z1343,(R Z5225 u100 100),Z1343,Z1343⟩,⟨Z2222,(R (R Z6794 u24 24) u88 88),Z2222,Z2222⟩,⟨(R Z2996 u124 124),Z7618,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4798 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5380 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R (R Z6980 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3393,Z7730,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7771,(R u65 Z22 65)⟩,⟨Z671,(R (R Z4860 u100 100) u103 103),Z671,Z671⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5421 u100 100),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2421 109),(R (R Z7111 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,⟨Z979,(R (R Z5001 u63 63) u127 127),Z979,Z979⟩,⟨Z1834,(R (R Z5609 u100 100) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,⟨(R Z1145 u88 88),(R Z5130 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),Z5845,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2861 u64 64),(R (R Z7475 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z512,(R Z4643 u103 103),Z512,Z512⟩,⟨Z1383,(R Z5271 u100 100),Z1383,Z1383⟩,⟨Z2246,(R (R Z6824 u24 24) u88 88),Z2246,Z2246⟩,⟨(R u60 Z3060 60),(R (R Z7653 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,Z7801,(R u1 Z44 1)⟩,⟨(R Z750 u13 13),Z4904,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1591 93),(R Z5471 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2478 128),Z7152,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z249,Z3764,Z249,Z249⟩,⟨Z1004,(R (R Z5041 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u102 Z1956 102),Z5639,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7405 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4170,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),Z5172,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,Z6726,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z7515,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z542,Z4739,Z542,Z542⟩,⟨Z1409,(R (R Z5306 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2264,Z6848,Z2264,Z2264⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7671 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,(R (R Z4936 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1737 u38 38),(R (R Z5505 u63 63) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2522,Z7238,Z2522,Z2522⟩⟩,⟨⟨Z287,Z3840,Z287,Z287⟩,⟨(R Z1036 u88 88),Z5069,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1976 102),(R (R Z5697 u63 63) u127 127),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2763 102),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z466,(R (R Z4309 u63 63) u127 127),Z466,Z466⟩,⟨Z1321,Z5202,Z1321,Z1321⟩,⟨Z2197,(R (R Z6780 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2963,Z7579,Z2963,Z2963⟩⟩,⟨⟨Z561,(R (R Z4767 u63 63) u127 127),Z561,Z561⟩,⟨Z1441,Z5345,Z1441,Z1441⟩,⟨(R u109 Z2313 109),Z6871,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,Z7705,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨Z931,(R Z4969 u100 100),Z931,Z931⟩,⟨(R Z1817 u103 103),(R Z5561 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z7287,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,Z3877,Z318,Z318⟩,⟨Z1101,Z5103,Z1101,Z1101⟩,⟨Z2047,(R (R (R Z5785 u63 63) u100 100) u127 127),Z2047,Z2047⟩,⟨Z2794,(R (R Z7450 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z496,(R (R Z4466 u63 63) u127 127),Z496,Z496⟩,⟨Z1348,Z5231,Z1348,Z1348⟩,⟨Z2229,Z6800,Z2229,Z2229⟩,⟨(R u60 Z3003 60),(R (R Z7634 u24 24) u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z593,(R (R Z4812 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1484 93),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z7060,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3399,Z7736,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,Z7776,(R u65 Z27 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R (R Z4867 u63 63) u100 100) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5427,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),(R (R Z7115 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z191 u100 100),Z3726,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z984,(R Z5016 u100 100),Z984,Z984⟩,⟨Z1838,(R Z5615 u100 100),Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z7364,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,(R Z4083 u100 100),Z366,Z366⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨Z2151,(R (R Z5852 u63 63) u127 127),Z2151,Z2151⟩,⟨(R (R Z2866 u24 24) u64 64),Z7490,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4669 u63 63) u127 127),Z519,Z519⟩,⟨Z1389,(R Z5285 u103 103),Z1389,Z1389⟩,⟨(R u60 Z2250 60),Z6829,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3067 60),(R (R Z7657 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,Z7806,(R u65 Z64 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4911 u100 100),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R Z5484 u103 103),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z3774,Z261,Z261⟩,⟨(R Z1014 u24 24),Z5047,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u102 Z1962 102),(R (R Z5646 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2708 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4185 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R (R Z5177 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2177,(R (R Z6752 u24 24) u88 88),Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7547,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4745,Z546,Z546⟩,⟨Z1413,(R Z5317 u100 100),Z1413,Z1413⟩,⟨Z2281,Z6853,Z2281,Z2281⟩,⟨(R u128 Z3304 128),(R (R Z7676 u24 24) u88 88),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z906,Z4946,Z906,Z906⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z7242,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3858,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1040 u88 88),Z5075,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1996,(R (R Z5707 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u102 Z2770 102),(R (R Z7434 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z472,Z4355,Z472,Z472⟩,⟨Z1328,(R (R Z5207 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2210,(R (R Z6784 u16 16) u80 80),Z2210,Z2210⟩,⟨Z2982,Z7599,Z2982,Z2982⟩⟩,⟨⟨Z565,(R Z4776 u103 103),Z565,Z565⟩,⟨Z1447,(R (R Z5351 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2319 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,Z7709,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,⟨Z936,Z4974,Z936,Z936⟩,⟨Z1822,Z5566,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3989,Z329,Z329⟩,⟨(R Z1117 u24 24),Z5109,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2052 u38 38),(R Z5821 u103 103),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2820,(R (R Z7456 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z500,Z4507,Z500,Z500⟩,⟨Z1355,(R Z5239 u103 103),Z1355,Z1355⟩,⟨Z2233,Z6807,Z2233,Z2233⟩,⟨Z3019,(R (R Z7639 u24 24) u88 88),Z3019,Z3019⟩⟩,⟨⟨Z600,Z4820,Z600,Z600⟩,⟨(R u93 Z1490 93),Z5401,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7073 u16 16) u80 80),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3432,Z7742,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,Z7782,(R u65 Z31 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R (R Z4882 u63 63) u103 103) u127 127),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),Z7137,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z989,(R Z5030 u103 103),Z989,Z989⟩,⟨Z1844,(R Z5627 u103 103),Z1844,Z1844⟩,⟨(R u60 Z2639 60),Z7378,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4117 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1172 u24 24),(R Z5153 u100 100),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2158,Z5858,Z2158,Z2158⟩,⟨Z2872,Z7497,Z2872,Z2872⟩⟩,⟨⟨Z530,Z4715,Z530,Z530⟩,⟨Z1394,(R Z5290 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2254 60),Z6833,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7662 u24 24) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z7818,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4920 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5493 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z3826,Z276,Z276⟩,⟨Z1019,(R (R Z5056 u63 63) u127 127),Z1019,Z1019⟩,⟨(R u102 Z1967 102),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2731 u125 125),(R (R Z7417 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z4247,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z6759,Z2182,Z2182⟩,⟨(R u60 Z2947 60),(R (R Z7567 u24 24) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z551,Z4752,Z551,Z551⟩,⟨Z1421,(R Z5330 u100 100),Z1421,Z1421⟩,⟨(R (R Z2293 u100 100) u124 124),Z6858,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z7683 u24 24) u88 88),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,(R Z4956 u100 100),Z921,Z921⟩,⟨Z1783,Z5527,Z1783,Z1783⟩,⟨(R u113 Z2549 113),Z7262,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u93 Z1070 93),Z5082,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2003,(R Z5769 u100 100),Z2003,Z2003⟩,⟨(R u102 Z2777 102),(R (R Z7438 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z478,Z4404,Z478,Z478⟩,⟨Z1335,Z5218,Z1335,Z1335⟩,⟨Z2217,(R (R Z6788 u16 16) u80 80),Z2217,Z2217⟩,⟨Z2992,Z7609,Z2992,Z2992⟩⟩,⟨⟨Z579,(R (R Z4783 u63 63) u127 127),Z579,Z579⟩,⟨(R u96 Z1456 96),Z5359,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u45 Z2330 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z7715,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z164,Z3686,Z164,Z164⟩,⟨Z960,Z4984,Z960,Z960⟩,⟨Z1826,Z5573,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,(R Z4019 u103 103),Z340,Z340⟩,⟨Z1127,(R Z5117 u100 100),Z1127,Z1127⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5826 u103 103),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7462 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z504,(R (R Z4559 u100 100) u103 103),Z504,Z504⟩,⟨Z1359,Z5245,Z1359,Z1359⟩,⟨Z2238,Z6813,Z2238,Z2238⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7644 u24 24) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R Z4828 u100 100),Z607,Z607⟩,⟨(R u29 Z1505 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3437,Z7746,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7757,(R u65 Z19 65)⟩,⟨Z615,(R (R Z4837 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 Z1510 29),(R (R Z5414 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),(R (R Z7108 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨Z970,Z4995,Z970,Z970⟩,⟨Z1831,Z5592,Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R (R Z7335 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4045 u63 63) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1142 u88 88),Z5123,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2110 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,(R (R Z7469 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z509,(R Z4623 u103 103),Z509,Z509⟩,⟨Z1380,(R (R Z5257 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2243,(R (R Z6821 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u60 Z3054 60),(R (R Z7649 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,Z7798,(R u1 Z40 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4899,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5453 u63 63) u127 127),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2472,Z7147,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z998,Z5037,Z998,Z998⟩,⟨(R u109 Z1917 109),Z5636,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2667,(R (R Z7400 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z386,(R Z4151 u100 100),Z386,Z386⟩,⟨Z1192,(R Z5168 u103 103),Z1192,Z1192⟩,⟨Z2164,(R (R Z5871 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u128 Z2883 128),(R (R Z7506 u24 24) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z537,Z4735,Z537,Z537⟩,⟨Z1406,Z5301,Z1406,Z1406⟩,⟨Z2260,Z6843,Z2260,Z2260⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7668 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z7830,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u38 38),Z5501,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2517 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z284,Z3831,Z284,Z284⟩,⟨Z1030,(R Z5065 u103 103),Z1030,Z1030⟩,⟨(R u102 Z1973 102),(R (R Z5692 u63 63) u127 127),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2749,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z460,Z4296,Z460,Z460⟩,⟨(R u93 Z1299 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,Z6773,Z2187,Z2187⟩,⟨(R u60 Z2959 60),(R (R Z7572 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z558,(R Z4758 u100 100),Z558,Z558⟩,⟨(R u60 Z1429 60),(R (R Z5339 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),Z6864,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,Z7697,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z927,(R (R Z4965 u63 63) u127 127),Z927,Z927⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5550 u63 63) u100 100) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z7273,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z310,Z3874,Z310,Z310⟩,⟨(R u93 Z1088 93),Z5089,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2038,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2038,Z2038⟩,⟨Z2787,(R (R Z7446 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z491,Z4455,Z491,Z491⟩,⟨Z1344,Z5228,Z1344,Z1344⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,⟨(R Z2998 u124 124),Z7620,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z589,Z4799,Z589,Z589⟩,⟨(R u29 Z1474 29),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z7017,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3394,Z7733,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z7772,(R u65 Z24 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R Z4861 u100 100),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5423 u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7112 u24 24) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z188,Z3719,Z188,Z188⟩,⟨Z980,(R (R Z5013 u100 100) u103 103),Z980,Z980⟩,⟨Z1835,(R Z5610 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z7345,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z4051,Z354,Z354⟩,⟨Z1146,Z5131,Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2863 u24 24),(R (R Z7476 u16 16) u80 80),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z513,(R (R (R Z4647 u63 63) u103 103) u127 127),Z513,Z513⟩,⟨Z1384,(R Z5273 u100 100),Z1384,Z1384⟩,⟨Z2247,(R (R Z6825 u24 24) u88 88),Z2247,Z2247⟩,⟨(R u60 Z3061 60),(R (R Z7654 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,Z7803,(R u1 Z45 1)⟩,⟨Z767,Z4907,Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2483 u80 80),Z7153,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z250,Z3765,Z250,Z250⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨(R u102 Z1957 102),Z5641,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z7408 u16 16) u80 80),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4175,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1197 u88 88),Z5173,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2172,(R (R Z6733 u16 16) u80 80),Z2172,Z2172⟩,⟨(R Z2916 u61 61),Z7516,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z543,(R Z4741 u100 100),Z543,Z543⟩,⟨Z1410,Z5308,Z1410,Z1410⟩,⟨Z2269,Z6849,Z2269,Z2269⟩,⟨(R Z3183 u61 61),(R (R Z7673 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z894,Z4939,Z894,Z894⟩,⟨(R u102 Z1755 102),(R (R Z5508 u63 63) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2523 49),Z7239,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3847,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1037 u88 88),Z5071,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1983,Z5700,Z1983,Z1983⟩,⟨Z2764,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z469,(R (R Z4310 u63 63) u127 127),Z469,Z469⟩,⟨Z1322,Z5203,Z1322,Z1322⟩,⟨Z2198,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2198,Z2198⟩,⟨Z2965,Z7580,Z2965,Z2965⟩⟩,⟨⟨Z562,Z4770,Z562,Z562⟩,⟨Z1442,Z5347,Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6872,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,Z7706,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,⟨Z932,(R Z4971 u103 103),Z932,Z932⟩,⟨Z1819,(R Z5562 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3878,Z320,Z320⟩,⟨Z1105,(R Z5105 u100 100),Z1105,Z1105⟩,⟨Z2048,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2048,Z2048⟩,⟨Z2797,(R (R Z7453 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z497,(R (R Z4467 u63 63) u127 127),Z497,Z497⟩,⟨Z1349,Z5233,Z1349,Z1349⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,⟨(R u60 Z3007 60),(R (R Z7635 u24 24) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z594,Z4814,Z594,Z594⟩,⟨(R u93 Z1485 93),Z5397,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3417,Z7738,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,Z7778,(R u65 Z28 65)⟩,⟨(R Z696 u13 13),(R Z4876 u103 103),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1534 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u16 16),(R (R Z7116 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z192 u100 100),Z3733,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z985,(R Z5017 u100 100),Z985,Z985⟩,⟨Z1839,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1839,Z1839⟩,⟨Z2626,Z7371,Z2626,Z2626⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4091 u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1169 u24 24),(R (R Z5137 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2152,Z5853,Z2152,Z2152⟩,⟨Z2867,Z7494,Z2867,Z2867⟩⟩,⟨⟨Z522,(R (R Z4671 u63 63) u127 127),Z522,Z522⟩,⟨Z1390,(R Z5286 u103 103),Z1390,Z1390⟩,⟨Z2251,Z6830,Z2251,Z2251⟩,⟨(R u60 Z3068 60),(R (R Z7658 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z7809,(R u65 Z65 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z4913 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z264,Z3811,Z264,Z264⟩,⟨(R Z1015 u24 24),Z5049,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u102 Z1963 102),(R (R Z5649 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2713 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4186 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5178,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6755,Z2178,Z2178⟩,⟨(R u113 Z2939 113),Z7552,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,Z4747,Z547,Z547⟩,⟨Z1415,Z5322,Z1415,Z1415⟩,⟨(R (R Z2289 u100 100) u124 124),Z6854,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R (R Z7678 u24 24) u88 88),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z907,Z4947,Z907,Z907⟩,⟨Z1770,(R (R Z5520 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z7245,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3859,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1041 u88 88),(R Z5078 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1999,(R (R Z5764 u100 100) u103 103),Z1999,Z1999⟩,⟨(R u102 Z2772 102),(R (R Z7435 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z473,Z4363,Z473,Z473⟩,⟨Z1329,(R Z5212 u100 100),Z1329,Z1329⟩,⟨Z2211,(R (R Z6785 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2989,Z7605,Z2989,Z2989⟩⟩,⟨⟨Z567,Z4777,Z567,Z567⟩,⟨(R u96 Z1450 96),(R Z5353 u100 100),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2322 109),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z7710,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z160,Z160⟩,⟨Z941,Z4977,Z941,Z941⟩,⟨Z1823,Z5568,Z1823,Z1823⟩,⟨(R u49 Z2586 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z331,Z3998,Z331,Z331⟩,⟨(R Z1118 u24 24),Z5111,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 Z2070 102),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7457 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z501,(R (R Z4509 u63 63) u127 127),Z501,Z501⟩,⟨Z1356,Z5240,Z1356,Z1356⟩,⟨Z2235,Z6810,Z2235,Z2235⟩,⟨(R Z3025 u63 63),(R (R Z7640 u24 24) u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z601,Z4821,Z601,Z601⟩,⟨(R u93 Z1493 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3433,Z7743,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3498,Z7783,(R u65 Z34 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4887,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),Z5437,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7138,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z991,(R Z5032 u103 103),Z991,Z991⟩,⟨Z1871,(R Z5628 u103 103),Z1871,Z1871⟩,⟨(R u60 Z2645 60),Z7381,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4118 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1173 u24 24),(R Z5155 u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2159,(R (R Z5859 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u128 Z2874 128),Z7498,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z531,(R (R Z4719 u63 63) u127 127),Z531,Z531⟩,⟨Z1395,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1395,Z1395⟩,⟨Z2255,Z6839,Z2255,Z2255⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7663 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7819,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4923,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3827,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1023,Z5057,Z1023,Z1023⟩,⟨(R u102 Z1968 102),(R Z5680 u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2734,(R (R Z7419 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4249 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z5185,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,Z6761,Z2183,Z2183⟩,⟨(R u60 Z2949 60),(R (R Z7568 u24 24) u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z554,Z4753,Z554,Z554⟩,⟨(R u60 Z1422 60),Z5333,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6859,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3317,Z7688,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,Z4959,Z922,Z922⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z7266,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z302,Z3864,Z302,Z302⟩,⟨(R u93 Z1076 93),Z5083,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,(R Z5772 u100 100),Z2030,Z2030⟩,⟨Z2778,(R (R Z7440 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z483,Z4414,Z483,Z483⟩,⟨Z1336,Z5220,Z1336,Z1336⟩,⟨Z2219,(R (R Z6790 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z2993 u124 124),Z7610,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z580,(R Z4791 u103 103),Z580,Z580⟩,⟨(R Z1463 u124 124),(R (R Z5362 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z6972 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,Z7716,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z165,Z3689,Z165,Z165⟩,⟨Z962,Z4985,Z962,Z962⟩,⟨Z1827,(R (R Z5576 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z4023,Z343,Z343⟩,⟨Z1128,(R Z5119 u103 103),Z1128,Z1128⟩,⟨(R u45 Z2084 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7463 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z505,(R Z4563 u100 100),Z505,Z505⟩,⟨Z1360,(R (R Z5246 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2239,Z6815,Z2239,Z2239⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7645 u24 24) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z611,(R Z4830 u103 103),Z611,Z611⟩,⟨(R u29 Z1506 29),Z5408,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),(R (R Z7083 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3439,Z7748,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7769,(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4847,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5417 u63 63) u127 127),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2409 109),(R (R Z7109 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z179,Z3712,Z179,Z179⟩,⟨Z971,Z4997,Z971,Z971⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z7336 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4046 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1143 u88 88),Z5125,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2115 109),Z5841,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,(R (R Z7470 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z510,(R Z4625 u103 103),Z510,Z510⟩,⟨Z1381,(R (R Z5269 u100 100) u103 103),Z1381,Z1381⟩,⟨Z2244,(R (R Z6822 u24 24) u88 88),Z2244,Z2244⟩,⟨(R u60 Z3055 60),(R (R Z7650 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7799,(R u1 Z41 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z4900 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5465 u100 100) u103 103),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u128 Z2473 128),Z7148,(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R Z244 u77 77),Z3762,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z999,Z5038,Z999,Z999⟩,⟨(R u102 Z1951 102),(R (R Z5637 u63 63) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7402 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z392,(R Z4159 u103 103),Z392,Z392⟩,⟨Z1193,(R Z5170 u103 103),Z1193,Z1193⟩,⟨Z2166,(R (R Z6716 u16 16) u80 80),Z2166,Z2166⟩,⟨(R Z2889 u88 88),(R (R Z7508 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z539,Z4737,Z539,Z539⟩,⟨Z1407,(R (R Z5302 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u60 Z2261 60),Z6845,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7669 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7834,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4933,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u38 38),(R (R Z5502 u63 63) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2519 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3832,Z285,Z285⟩,⟨Z1031,Z5066,Z1031,Z1031⟩,⟨(R u102 Z1974 102),Z5693,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2755 u38 38),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z462,Z4306,Z462,Z462⟩,⟨Z1304,Z5195,Z1304,Z1304⟩,⟨Z2188,Z6774,Z2188,Z2188⟩,⟨(R u60 Z2961 60),(R (R Z7575 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z559,(R Z4760 u103 103),Z559,Z559⟩,⟨(R u60 Z1433 60),(R Z5342 u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2306 45),Z6867,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,Z7698,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,Z4966,Z929,Z929⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5559 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2555 113),Z7275,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z3875,Z314,Z314⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨Z2039,(R Z5779 u100 100),Z2039,Z2039⟩,⟨Z2790,(R (R Z7447 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z492,Z4463,Z492,Z492⟩,⟨Z1345,Z5229,Z1345,Z1345⟩,⟨Z2224,Z6797,Z2224,Z2224⟩,⟨Z2999,Z7628,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R Z4803 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5392 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R (R Z7041 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3395,Z7734,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7773,(R u65 Z25 65)⟩,⟨(R (R Z693 u13 13) u16 16),(R Z4864 u100 100),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5424,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z7113 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨(R Z189 u100 100),Z3722,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z981,(R Z5014 u100 100),Z981,Z981⟩,⟨Z1836,(R Z5611 u100 100),Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z7353,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z4055,Z357,Z357⟩,⟨(R Z1147 u88 88),Z5132,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2133,Z5848,Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7481 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z517,Z4659,Z517,Z517⟩,⟨Z1385,(R Z5275 u100 100),Z1385,Z1385⟩,⟨(R u60 Z2248 60),(R (R Z6826 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3062 60),(R (R Z7655 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3530,Z7804,(R u65 Z62 65)⟩,⟨Z768,Z4908,Z768,Z768⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5482 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u49 Z2505 49),Z7155,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3767,Z255,Z255⟩,⟨Z1009,Z5043,Z1009,Z1009⟩,⟨(R u102 Z1960 102),(R (R Z5642 u63 63) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2680 u100 100) u124 124),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4182,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1198 u88 88),Z5174,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,(R (R Z6736 u24 24) u88 88),Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z7519,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,(R Z4743 u103 103),Z544,Z544⟩,⟨Z1411,(R (R Z5309 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2272,Z6850,Z2272,Z2272⟩,⟨(R u128 Z3195 128),(R (R Z7674 u24 24) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z900,(R Z4942 u100 100),Z900,Z900⟩,⟨(R u102 Z1756 102),Z5509,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2525 49),Z7240,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3850,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1038 u88 88),(R (R Z5072 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1984,(R (R Z5701 u63 63) u127 127),Z1984,Z1984⟩,⟨(R u102 Z2768 102),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z470,(R Z4331 u100 100),Z470,Z470⟩,⟨Z1323,Z5204,Z1323,Z1323⟩,⟨Z2199,(R (R Z6782 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2971,Z7582,Z2971,Z2971⟩⟩,⟨⟨Z563,Z4771,Z563,Z563⟩,⟨(R u96 Z1444 96),Z5348,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2315 109),Z6875,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,Z7707,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z152,Z3653,Z152,Z152⟩,⟨Z933,Z4972,Z933,Z933⟩,⟨Z1820,(R Z5564 u103 103),Z1820,Z1820⟩,⟨Z2574,(R (R Z7294 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z323,Z3879,Z323,Z323⟩,⟨Z1114,(R Z5107 u103 103),Z1114,Z1114⟩,⟨Z2049,(R Z5817 u103 103),Z2049,Z2049⟩,⟨Z2810,(R (R Z7454 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z498,(R Z4481 u103 103),Z498,Z498⟩,⟨Z1353,(R (R Z5234 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2231,Z6803,Z2231,Z2231⟩,⟨(R u60 Z3008 60),(R (R Z7636 u24 24) u88 88),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z595,(R Z4816 u100 100),Z595,Z595⟩,⟨(R u93 Z1486 93),Z5398,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3424,Z7739,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,Z7779,(R u65 Z29 65)⟩,⟨Z714,(R Z4879 u103 103),Z714,Z714⟩,⟨(R u93 Z1535 93),(R Z5433 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7120,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u100 100),Z3735,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z986,(R (R (R Z5020 u63 63) u100 100) u127 127),Z986,Z986⟩,⟨Z1840,(R Z5625 u103 103),Z1840,Z1840⟩,⟨Z2628,Z7372,Z2628,Z2628⟩⟩,⟨⟨(R Z375 u16 16),Z4095,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1170 u24 24),(R (R Z5149 u100 100) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2156,Z5855,Z2156,Z2156⟩,⟨(R u128 Z2868 128),Z7495,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z524,(R (R Z4691 u63 63) u127 127),Z524,Z524⟩,⟨Z1391,(R Z5287 u103 103),Z1391,Z1391⟩,⟨(R u60 Z2252 60),Z6831,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3072 60),(R (R Z7660 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,Z7813,(R u65 Z66 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4916,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3823,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1017,(R (R Z5050 u63 63) u127 127),Z1017,Z1017⟩,⟨(R u102 Z1965 102),(R (R Z5652 u63 63) u127 127),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2714 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4187 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1267 29),Z5179,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2179,Z6756,Z2179,Z2179⟩,⟨(R Z2942 u125 125),Z7553,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z548,Z4749,Z548,Z548⟩,⟨Z1416,(R (R Z5326 u63 63) u127 127),Z1416,Z1416⟩,⟨(R Z2291 u124 124),Z6856,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7679 u24 24) u88 88),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,(R (R Z4951 u63 63) u127 127),Z908,Z908⟩,⟨Z1772,(R Z5522 u100 100),Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z7257,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3860,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1042,(R Z5080 u103 103),Z1042,Z1042⟩,⟨Z2001,(R (R Z5766 u100 100) u103 103),Z2001,Z2001⟩,⟨Z2773,(R (R Z7436 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z475,(R (R Z4365 u63 63) u127 127),Z475,Z475⟩,⟨Z1330,Z5216,Z1330,Z1330⟩,⟨Z2212,(R (R Z6786 u16 16) u80 80),Z2212,Z2212⟩,⟨Z2990,Z7606,Z2990,Z2990⟩⟩,⟨⟨Z569,Z4780,Z569,Z569⟩,⟨(R u96 Z1451 96),Z5357,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6935 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3341,Z7712,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z161,Z3682,Z161,Z161⟩,⟨Z957,(R (R Z4978 u63 63) u127 127),Z957,Z957⟩,⟨Z1824,(R (R Z5571 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z4001,Z332,Z332⟩,⟨(R Z1119 u24 24),Z5113,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z2071 102),(R Z5823 u103 103),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2835 u127 127),(R (R Z7458 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z502,(R (R Z4510 u63 63) u127 127),Z502,Z502⟩,⟨Z1357,Z5241,Z1357,Z1357⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,⟨Z3041,(R (R Z7641 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z605,Z4824,Z605,Z605⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5403,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2365 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3434,Z7744,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3500,Z7784,(R u1 Z36 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z4888 u63 63) u127 127),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z5438,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,Z7139,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z992,(R Z5034 u103 103),Z992,Z992⟩,⟨(R u45 Z1885 45),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u60 Z2646 60),Z7386,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4119 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1186,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1186,Z1186⟩,⟨Z2160,(R (R Z5862 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u128 Z2877 128),(R (R Z7501 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z532,(R (R Z4730 u63 63) u127 127),Z532,Z532⟩,⟨Z1396,Z5292,Z1396,Z1396⟩,⟨(R u60 Z2256 60),Z6840,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7664 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7820,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4929 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5495,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3828,Z281,Z281⟩,⟨Z1024,Z5058,Z1024,Z1024⟩,⟨(R u102 Z1969 102),(R Z5682 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2736,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4250 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R (R Z6764 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u60 Z2950 60),(R (R Z7569 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z555,Z4754,Z555,Z555⟩,⟨(R u60 Z1423 60),Z5335,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2297 45),Z6860,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z7689,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,Z4960,Z923,Z923⟩,⟨Z1789,(R (R Z5531 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z7267,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,⟨(R u93 Z1077 93),Z5084,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2035,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2035,Z2035⟩,⟨(R u102 Z2779 102),(R (R Z7441 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z486,(R (R Z4417 u63 63) u127 127),Z486,Z486⟩,⟨Z1337,(R (R Z5221 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2220,(R (R Z6791 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z2994 u124 124),Z7612,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z581,Z4792,Z581,Z581⟩,⟨(R u29 Z1468 29),(R (R Z5374 u100 100) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),(R (R Z6973 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,Z7720,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z172,Z3706,Z172,Z172⟩,⟨Z967,Z4986,Z967,Z967⟩,⟨Z1828,(R (R Z5580 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z347,Z4035,Z347,Z347⟩,⟨Z1131,Z5120,Z1131,Z1131⟩,⟨(R u45 Z2089 45),(R Z5830 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7464 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z506,(R Z4583 u100 100),Z506,Z506⟩,⟨Z1368,(R Z5248 u100 100),Z1368,Z1368⟩,⟨Z2240,(R (R Z6818 u24 24) u88 88),Z2240,Z2240⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7646 u24 24) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4831,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),Z5410,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z7091,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,Z7749,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33390 ok33390)
