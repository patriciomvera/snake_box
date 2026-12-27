import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32353 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539277) (lf 7305739396888977145876) (lf 90117)) (node (lf 990895282651873420) (lf 1008892088102420508) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 783720898397323308) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 882790749048438804) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778631) (lf 123158389719136) (lf 135247849455648) (lf 10268778631)) (node (lf 7046750217) (lf 5829873772398985314328) (lf 7046750217) (lf 7046750217)) (node (lf 97926681115943859833552900) (lf 11677581358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507192058031) (lf 1130538757407031332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245908618) (lf 819744752982736926) (lf 828753594659766310) (lf 783713206245908618)) (node (lf 4362477615) (lf 138548666662936) (lf 4362477615) (lf 4362477615)) (node (lf 64327135158341) (lf 112163071557696) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913385) (lf 1062977065811017832) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985504407) (lf 1008911880586788928) (lf 1153056756886061112) (lf 100615985504407)) (node (lf 135802102669479) (lf 9298239962830412316700) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 85221278965768) (lf 6510321749) (lf 6510321749)) (node (lf 3326229) (lf 9002839845076273135624) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1071939182068498454) (lf 1335443)) (node (lf 35736342749209) (lf 810742500590780460) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058205) (lf 9297978762848117375020) (lf 12685058205) (lf 12685058205)) (node (lf 15638257831) (lf 85222217875478) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 810737553325326360) (lf 1071984262045827104) (lf 24740957888523)) (node (lf 7181033515) (lf 86871619387416) (lf 7181033515) (lf 7181033515)) (node (lf 1908933) (lf 8265006135112823734324) (lf 1908933) (lf 1908933)) (node (lf 132507192107241) (lf 140748629696550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 878297596391964716) (lf 9003056034351061729318) (lf 14161436819)) (node (lf 16308953267) (lf 8264916049926136627228) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 9298167925027583557696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050138345532) (lf 1108016358472204398) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7896026205551489900678) (lf 117653516173347) (lf 1153055660595642472) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 7822203200455068467230) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 828747552714588168) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 6789140486433576091660) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 7305739397988488773654) (lf 10000375941)) (node (lf 1351717) (lf 819754097892048948) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 11543363628) (lf 12819292335) (lf 12819292335)) (node (lf 16040943819) (lf 8254783520) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 1134996726496591896) (lf 8781397866791225835556) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 7084360455804573614104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 117659824472116) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 135250333057072) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 1135001675037114412) (lf 1071965570347876400) (lf 117108525670547)) (node (lf 134702322573477) (lf 7896026204447548293148) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272597) (lf 117661435084876) (lf 6510272597) (lf 6510272597)) (node (lf 1157563658807279808) (lf 828737101985218568) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 31338296188937) (lf 14362632278) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107974297) (lf 864777995108745246) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338081) (lf 140747891343368) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 140747018076174) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 89620667826204) (lf 140748494503968) (lf 4765048839)) (node (lf 100617059360903) (lf 954875280852942924) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 7527091332868290822190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057627309) (lf 1130494776941264932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750411) (lf 107212853329948) (lf 8707691955289546227748) (lf 25840603750411)) (node (lf 61026049777679) (lf 112160387203096) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174915729) (lf 8265060179407863906358) (lf 16174915729) (lf 16174915729)) (node (lf 139104664330421) (lf 1130531062973005892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957683957892) (lf 819754099167117364) (lf 7305793459875714990136) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 9298077833243826683932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 117661971955796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 774702708455473176) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 1134993975838097438) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 698140415144149006) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 828743699054985236) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 8560181044298291658772) (lf 1106053)) (node (lf 86440483642843358226989070) (lf 774706006990356510) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389140541) (lf 95669054717996) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 1062934734143586324) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268844169) (lf 1335440) (lf 1044936275599491104) (lf 10268844169)) (node (lf 3825508361) (lf 702645109988229144) (lf 3825508361) (lf 3825508361)) (node (lf 8412670172895966150788) (lf 117659421818926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436268718) (lf 828753601303609382) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731956877) (lf 107212987547678) (lf 1098969576328527910) (lf 9731956877)) (node (lf 7583703085) (lf 7526983236581629083676) (lf 7583703085) (lf 7583703085)) (node (lf 7852433429) (lf 1080969471202017344) (lf 7852433429) (lf 7852433429)) (node (lf 958569) (lf 1130537662458789992) (lf 958569) (lf 958569))) (node (node (lf 118209782161559) (lf 12885450816) (lf 9076843027138708570180) (lf 118209782161559)) (node (lf 135802505322663) (lf 6641602572536254922782) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 698139315229851656) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 1153049057083326472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3539297) (lf 7305649325995941199894) (lf 872488965)) (node (lf 53328528777241) (lf 954857688666898476) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091037) (lf 8265006130714777223212) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 1044920335768289302) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 878307490654584856) (lf 140753326932000) (lf 42334217805837)) (node (lf 11745452171) (lf 7895981166252251250712) (lf 11745452171) (lf 11745452171)) (node (lf 127556637982856) (lf 7822338320538517733428) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194345) (lf 138001863180336) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 918828887084204067) (lf 9003083055948826001446) (lf 29139004497941)) (node (lf 31339638464533) (lf 7084333436405832597532) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 138551351017536) (lf 5839052823) (lf 5839052823)) (node (lf 141304224653501) (lf 5534689829625983565832) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 13745439023113) (lf 639043) (lf 9076897092324469669996) (lf 13745439023113)) (node (lf 3825655833) (lf 7527082316872943042590) (lf 3825655833) (lf 3825655833)) (node (lf 9298167940976408625308) (lf 891797947497889800) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3375405) (lf 1062926485121531916) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 9076843001849941131286) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 1135006071808557108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9298113870836938735660) (lf 1581121) (lf 1581121)) (node (lf 68727060930667) (lf 138001863180320) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552868493) (lf 13087473688) (lf 828752495148138532) (lf 112711552868493)) (node (lf 846771849111306380) (lf 98966247473176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 9298239976024551850036) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 17181925424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525703317) (lf 13087637548) (lf 1071984262045827120) (lf 117108525703317)) (node (lf 134702859493557) (lf 7527136358968959959068) (lf 134702859493557) (lf 134702859493557)) (node (lf 712729) (lf 9298239989218691383372) (lf 712729) (lf 712729)) (node (lf 3187075) (lf 140746615422984) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 1080987068958376032) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897460) (lf 8855301933377975222302) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752589668572) (lf 1130493675819008012) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 8781478919489890746382) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 94568939913260) (lf 1062940778772611104) (lf 13355786375)) (node (lf 1035923583015338118) (lf 116557896908878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 7527136368864564609070) (lf 565315) (lf 565315)) (node (lf 9298240007368016167116) (lf 882795697320525860) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 1008895937198424092) (lf 8560181053094384680996) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 10201186328) (lf 96218744414351) (lf 96218744414351)) (node (lf 16175079569) (lf 116560447045686) (lf 16175079569) (lf 16175079569)) (node (lf 1103514964915290292) (lf 1130537660042870852) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836387863) (lf 1135006073083625524) (lf 8707908139066776682552) (lf 47830836387863)) (node (lf 65424767508503) (lf 1080949679992717340) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 9298239993616737894484) (lf 2056413) (lf 2056413)) (node (lf 3391755) (lf 9002758780282980319240) (lf 3391755) (lf 3391755))) (node (node (lf 1269907) (lf 864774701003046936) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 9298113863140357341214) (lf 2056381) (lf 2056381)) (node (lf 8929278100447367282850) (lf 828747553117241358) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 6125057704176870785044) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 9076861015148939018260) (lf 1597573)) (node (lf 855771350710796430) (lf 864777999537930270) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 8264952087519248678956) (lf 4094009373) (lf 4094009373)) (node (lf 7047274567) (lf 1098963531162615828) (lf 7047274567) (lf 7047274567))) (node (node (lf 80396297311661228071944203) (lf 878287699444989976) (lf 1107986671322202144) (lf 80396297311661228071944203)) (node (lf 7046897713) (lf 6346391613663047041048) (lf 7046897713) (lf 7046897713)) (node (lf 15503909063) (lf 138550143057966) (lf 15503909063) (lf 15503909063)) (node (lf 62129856946225) (lf 1130512369261789222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 1008913529518686238) (lf 7305739406784581795878) (lf 1543675923)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 8265096213702441074752) (lf 134704470319253) (lf 134704470319253)) (node (lf 1024123) (lf 140754334580840) (lf 1024123) (lf 1024123))) (node (node (lf 100615985488007) (lf 954875284275494988) (lf 9076843028238220197958) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 7822194193255813709854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 85221278220296) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 9003083039456151584776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 747680004737122326) (lf 2483134469)) (node (lf 303139) (lf 11543904300) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 918828887218683948) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 1098963531296833558) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121271134789642) (lf 954852741401444376) (lf 1108019656671526944) (lf 9887797121271134789642)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 112162266251316) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248952557) (lf 138004279394352) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801187861) (lf 107213927071788) (lf 1044936275599491120) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164759) (lf 13690847308) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 1153002877594271752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1677910025) (lf 1080980471888609364) (lf 1153055660998295662) (lf 1677910025)) (node (lf 3825639449) (lf 8855247890182446678046) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 1062934733338279944) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 8560181039900245147660) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 747687700647411744) (lf 1006706695)) (node (lf 810742502000967812) (lf 12214992950) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568160) (lf 117659287601196) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129722466349) (lf 130852286480416) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552966797) (lf 878296495806578716) (lf 1062939679261065252) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 864774696573861912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339946054) (lf 864791189248278582) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389566549) (lf 1130531062167699512) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626117) (lf 954870335063883822) (lf 1071986461069115440) (lf 99516339626117)) (node (lf 103915996881045) (lf 8265006121918684200988) (lf 103915996881045) (lf 103915996881045)) (node (lf 794649) (lf 14227767374) (lf 794649) (lf 794649)) (node (lf 3260675) (lf 7231862342004387381256) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 1135039060579942512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532881048) (lf 7822338308443889827870) (lf 105565532881048) (lf 105565532881048)) (node (lf 1990885) (lf 828747552983023628) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 9076861011850404134926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 98966986424372) (lf 140748628738080) (lf 11208417415)) (node (lf 3825524773) (lf 1008922874427998292) (lf 3825524773) (lf 3825524773)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 9298226494919463764140) (lf 1130531060825522212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365063) (lf 10940022812) (lf 9003056033251550101540) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 116558433779736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 9298239977124063477814) (lf 16309199059) (lf 16309199059)) (node (lf 135805995245751) (lf 1044943975603830854) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371463) (lf 13087703092) (lf 1153049060304551992) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 8265096193911231774748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 123159664394326) (lf 2056415) (lf 2056415)) (node (lf 3260685) (lf 1044909887320358920) (lf 3260685) (lf 3260685))) (node (node (lf 85835946946058649289785356) (lf 1134990678645768216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 1071934784895041550) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 8707601874500905631764) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 82466593570838) (lf 1597575)) (node (lf 8191210140077751713934) (lf 1008893187614048286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 7084369473998944649260) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 137998775877654) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 140750642249760) (lf 13624270987)) (node (lf 10920940896786848186376) (lf 7895918115857467949080) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 13356277897) (lf 9297978767246163886132) (lf 13356277897) (lf 13356277897)) (node (lf 13577312605488510992432) (lf 1071947981182058534) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 10940039198) (lf 1153022670817132582) (lf 12013707411)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 8855401031261475225664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 1130537662727225452) (lf 2072701) (lf 2072701))) (node (node (lf 6715326495144419672198) (lf 1080976073842098252) (lf 1153051262549065832) (lf 6715326495144419672198)) (node (lf 1515577) (lf 9297933719155262193694) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 747682759421771784) (lf 16980386013) (lf 16980386013)) (node (lf 3473695) (lf 76969035431948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 1044917583901753366) (lf 9463472261)) (node (lf 1351843) (lf 954858788178526254) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 137999715434528) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 963877532842246168) (lf 6789149506826970382372) (lf 112709673787531)) (node (lf 59926672416781) (lf 8855220865286147522584) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249052438445024641036) (lf 8265096207105371308084) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 130850138996784) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 1080958476085461027) (lf 140749836845104) (lf 86321931657363)) (node (lf 101716973740197) (lf 9297969746852769595420) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951382) (lf 9298113888429124780108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419248833) (lf 1153003977105915912) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 2214797333) (lf 14227767363) (lf 2214797333) (lf 2214797333)) (node (lf 532537) (lf 7527091324072197799966) (lf 532537) (lf 532537)) (node (lf 15101321431) (lf 1098963530357309448) (lf 15101321431) (lf 15101321431)) (node (lf 3506479) (lf 747675606019473422) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1044925280483049504) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 1008911879311720512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 9298239971626505338924) (lf 141300197744825) (lf 141300197744825)) (node (lf 139104127639725) (lf 135250333057056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980976582794) (lf 864776894657355804) (lf 140748494602276) (lf 7527046286980976582794)) (node (lf 26941189316623) (lf 8855301930079440338968) (lf 26941189316623) (lf 26941189316623)) (node (lf 1974477) (lf 8855301946572114755638) (lf 1974477) (lf 1974477)) (node (lf 68727329169461) (lf 1130538758749208632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6641530511650192507012) (lf 1080959579020197934) (lf 1108016358136594480) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 918820091125661724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 15033172046) (lf 1007709) (lf 1007709)) (node (lf 3449251) (lf 9076536749378697986056) (lf 3449251) (lf 3449251))) (node (node (lf 101165338640520) (lf 16912449603) (lf 101165338640520) (lf 101165338640520)) (node (lf 516139) (lf 112160789856286) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 1062934733606715404) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 9076897040647423164430) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 116559172468820) (lf 127550328537120) (lf 1122313)) (node (lf 3288653833) (lf 15033565280) (lf 3288653833) (lf 3288653833)) (node (lf 1613893) (lf 8265060175009817395246) (lf 1613893) (lf 1613893)) (node (lf 62129856897103) (lf 1130534359360454692) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 96217938911367) (lf 774706001822973982) (lf 9076861023945032040484) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 8855446045267516456984) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 7896125303430559924288) (lf 16309182611) (lf 16309182611)) (node (lf 135805928128694) (lf 1130534361642156102) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 87421443301523) (lf 13087719478) (lf 1153051259327840312) (lf 87421443301523)) (node (lf 105015777091751) (lf 117658213859356) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 9298240000213807661152) (lf 1728667) (lf 1728667)) (node (lf 3178773) (lf 7231952413996934955016) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 783712106733486108) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 9298239963929923944478) (lf 1400987) (lf 1400987)) (node (lf 15906709733) (lf 137998641659924) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 1044916484390125588) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 8707691946493453205524) (lf 155653)) (node (lf 8117414155484147122316) (lf 1080949682140479516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 1130512368053829652) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 131954482741360) (lf 17180262432) (lf 84122371432581)) (node (lf 3825606693) (lf 6346382606463792283672) (lf 3825606693) (lf 3825606693)) (node (lf 14295867589) (lf 7896161322331974303790) (lf 14295867589) (lf 14295867589)) (node (lf 131957436268774) (lf 140748495478820) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783713206245908614) (lf 864780749256523806) (lf 1044926379994775590) (lf 783713206245908614)) (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 954868679756595264) (lf 46734814781461) (lf 46734814781461)) (node (lf 974965) (lf 1130533264412213352) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 1080969474624847936) (lf 8560181070686570725444) (lf 118208171548823)) (node (lf 135802102669463) (lf 131951865233436) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 698134917183275016) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 1153022668803866632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1107967979624333334) (lf 1597587)) (node (lf 53328528793625) (lf 864785696119324716) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091061) (lf 100067101294636) (lf 16980091061) (lf 16980091061)) (node (lf 16577847527) (lf 828747553654112278) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 810731500307120152) (lf 1099005860212703264) (lf 42333143932939)) (node (lf 11745468587) (lf 7084324427007554584600) (lf 11745468587) (lf 11745468587)) (node (lf 1613961) (lf 8855301945472603127860) (lf 1613961) (lf 1613961)) (node (lf 141303419363565) (lf 101165472088112) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 1153049059096592422) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 8855211860285916020764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 123158187999296) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 1130538762373087342) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551422750854) (lf 117660831105102) (lf 1153056760107286632) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 8264925058224903012382) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353229) (lf 1130504670667014152) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 9002749775282748817420) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 9076626829067826954262) (lf 11074117765)) (node (lf 3557138469) (lf 864790094165835828) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 7896161321232462676012) (lf 12819292319) (lf 12819292319)) (node (lf 15772246187) (lf 101165472088096) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 1135014318682636312) (lf 9002758795676143108132) (lf 112709673787525)) (node (lf 90673421238057828838834188) (lf 7822230218754297856024) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 8855446060660679245876) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 138005219033136) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 1135014320024813612) (lf 1107994367903711280) (lf 117110136283283)) (node (lf 134702322573461) (lf 8264961085922410414108) (lf 134702322573461) (lf 134702322573461)) (node (lf 712789) (lf 8855446073854818779212) (lf 712789) (lf 712789)) (node (lf 141303352131776) (lf 1044909887320227848) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 2214797321) (lf 14362001475) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719513) (lf 7822284265248361283614) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457348640) (lf 140754333794312) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424565) (lf 1153012773601722382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 107212853870620) (lf 91262686642208) (lf 9597689991)) (node (lf 127005875364007) (lf 1080976070419546188) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922748) (lf 7896026214343152943150) (lf 140750441922748) (lf 140750441922748)) (node (lf 139104127590605) (lf 90170355744804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 954852741669879836) (lf 8781478931584518651940) (lf 43432789794827)) (node (lf 91277957880799342247591950) (lf 954846689524039704) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1974497) (lf 112162400469046) (lf 1974497) (lf 1974497)) (node (lf 1135041812513980628) (lf 1062957274601717828) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957885309060) (lf 864790095440904244) (lf 8560181064089500958776) (lf 7822230220957885309060)) (node (lf 1499191) (lf 112160655638556) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 8855446078252865290324) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 8560036922513145774088) (lf 3211529) (lf 3211529))) (node (node (lf 221195) (lf 783709907710230552) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 10603839518) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 738675560569667598) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 1062930883167911956) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 9003056024455457079316) (lf 1138821)) (node (lf 86441664369572614550798358) (lf 783713206245113886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 1130533258775068692) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 1179715) (lf 1062950674377408544) (lf 684626317392527492)) (node (lf 7046897701) (lf 7895909108658213191704) (lf 7046897701) (lf 7046897701)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 882796796832153638) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731956873) (lf 954852741804097566) (lf 1107976775717486630) (lf 9731956873)) (node (lf 62126769446957) (lf 711654508266242076) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 1135012667535769664) (lf 64327135043605) (lf 64327135043605)) (node (lf 958521) (lf 1108013062084804712) (lf 958521) (lf 958521))) (node (node (lf 100615985488019) (lf 13087801408) (lf 1153051260133146692) (lf 100615985488019)) (node (lf 135801968320663) (lf 7084324430306089467934) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1130484879457419272) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 8781713103371979554824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 8707601875600417259542) (lf 1409359877)) (node (lf 53330676293661) (lf 1008900884195442732) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 8855301941074556616748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16577781927) (lf 1130531059885998102) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997285959254020) (lf 918817891968114712) (lf 1099009158747635744) (lf 9887652997285959254020)) (node (lf 15772016811) (lf 8264916047727113371672) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 8265060178308352278580) (lf 5302231115) (lf 5302231115)) (node (lf 17248952559) (lf 108862053597232) (lf 17248952559) (lf 17248952559))) (node (node (lf 46731190542357) (lf 918828892922937388) (lf 9076870032243798425638) (lf 46731190542357)) (node (lf 64325255864357) (lf 7527055294175667142684) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 963882476215320652) (lf 7986667543) (lf 7986667543)) (node (lf 9445872513900345131196) (lf 666607513789169672) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1677910037) (lf 1597518) (lf 1153055660864077932) (lf 1677910037)) (node (lf 4362543157) (lf 810734799580200990) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 1130512367248523272) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 1098955282677366796) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 9076861016248450646038) (lf 13221798021)) (node (lf 99517413499013) (lf 12080775220) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737953509409) (lf 116559775957036) (lf 35737953509409) (lf 35737953509409)) (node (lf 68726792478765) (lf 127553751547936) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 882795691481890852) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 7084369463003828371480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 131953475846196) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 882806692436803640) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 810743601377476654) (lf 1099005860212703280) (lf 99516071190661)) (node (lf 101716973625493) (lf 864776895597117468) (lf 101716973625493) (lf 101716973625493)) (node (lf 794709) (lf 131955086458956) (lf 794709) (lf 794709)) (node (lf 3195139) (lf 6125057697579801018376) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 15033172003) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 9298023791147809767454) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 106994141370981130044981282) (lf 747682759690207244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 9002839848374808018958) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 94567664214060) (lf 1071947978161569824) (lf 10134610055)) (node (lf 1035927981061849222) (lf 123154966773838) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 864786791201767470) (lf 581699) (lf 581699)) (node (lf 9298240007368016167084) (lf 891802896575283236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 1008913529384468508) (lf 9076689887159191650340) (lf 9961593105863866925062)) (node (lf 131404458746023) (lf 7896161310237346398232) (lf 131404458746023) (lf 131404458746023)) (node (lf 131956429389968) (lf 8265105215404137693238) (lf 131956429389968) (lf 131956429389968)) (node (lf 1135041811574325428) (lf 1130538759554515012) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832447000599) (lf 1135014320561684532) (lf 8781695115361749106744) (lf 47832447000599)) (node (lf 65424633159703) (lf 1134992876326469660) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 131955623329876) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 9076545756577952743432) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 918817896531591192) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 116558836432926) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 882790748645785614) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 738671705970737172) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 9076870022348193775636) (lf 1138823)) (node (lf 999886538786652302) (lf 918821195066474526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 8855247897879028072492) (lf 8389107757) (lf 8389107757)) (node (lf 7047274535) (lf 1130537656821645332) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 734173610880778264) (lf 140749836845088) (lf 9597722763)) (node (lf 7046832137) (lf 7084261376612771282968) (lf 7046832137) (lf 7046832137)) (node (lf 14430036103) (lf 7084369478396991160372) (lf 14430036103) (lf 14430036103)) (node (lf 62129856913457) (lf 1044926383417786406) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570207763) (lf 1080953531370700830) (lf 8560118003799113007142) (lf 5570207763)) (node (lf 3691421747) (lf 8855148809891132719132) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 8855392024062220468288) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072827) (lf 1071986464089030764) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532423) (lf 963882483530252364) (lf 9076861042636729712710) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 137997836353544) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 9076870015751124008968) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 9076545764274534137878) (lf 4630618117)) (node (lf 319523) (lf 819750799357165614) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 7822338316140471222316) (lf 4362592287) (lf 4362592287)) (node (lf 925801) (lf 1130537656955863062) (lf 925801) (lf 925801))) (node (node (lf 9887797121271134789636) (lf 954846689523949592) (lf 140753863868448) (lf 9887797121271134789636)) (node (lf 24741897609229) (lf 6641611576436974796824) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1008905279020580916) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 129752774836272) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980840616371656237074) (lf 954857689941966892) (lf 1062950674377408560) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337380) (lf 810733700068573212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 7896161338824648720460) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224686305) (lf 675614713043927048) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3825410071) (lf 1135023665269669972) (lf 1153056760509939822) (lf 3825410071)) (node (lf 466997) (lf 9297969747952281223198) (lf 466997) (lf 466997)) (node (lf 6376054863) (lf 1130533257969762312) (lf 6376054863) (lf 6376054863)) (node (lf 3522861) (lf 8707908114877520871436) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 90163174998048) (lf 1543577607)) (node (lf 1026919682631049378) (lf 918839886764146752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806208975238779502624) (lf 8855446056262632734764) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 68726792233005) (lf 138004682096672) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6346382602072256233604) (lf 783715955829489692) (lf 1071946878650023972) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 7822284261949826400280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423038629232654) (lf 7822284278442500816950) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389566517) (lf 1062950677531951160) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525670533) (lf 963865988708352046) (lf 1108015258624950320) (lf 117108525670533)) (node (lf 134702859460757) (lf 8855301932278463594524) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549291054145634328) (lf 1135024762163740750) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3293443) (lf 8560027915313891016712) (lf 3293443) (lf 3293443))) (node (node (lf 84122707067016) (lf 16107462768) (lf 84122707067016) (lf 84122707067016)) (node (lf 516157) (lf 7896125284738862252062) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 882790748511567884) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 9003083042754686468110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 107214464483380) (lf 101158828245024) (lf 13355901063)) (node (lf 2617548809) (lf 1135023663994601556) (lf 2617548809) (lf 2617548809)) (node (lf 1630403) (lf 8855301942174068244526) (lf 1630403) (lf 1630403)) (node (lf 9298240007367613317292) (lf 1062939682415673380) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387271) (lf 10469531676) (lf 1153049058962374692) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 8855401009271242670104) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 131953610063926) (lf 14295916691) (lf 14295916691)) (node (lf 135805189939383) (lf 1130531063107223622) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 864791188308672547) (lf 8781713129760258621496) (lf 47832447049751)) (node (lf 101717107957927) (lf 116558702215196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 9298239994716249522262) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1062924286098276360) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 10201727000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466539) (lf 8855446048566051340318) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 1130534357884059662) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 8707610881700160389140) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 828744798566613014) (lf 1204363)) (node (lf 18144022470681) (lf 1134993977180651550) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559197) (lf 7896026213243641315372) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 738675561106538518) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 774702703288090648) (lf 1044943972181000224) (lf 13624500363)) (node (lf 1400875) (lf 8264852997332330070040) (lf 1400875) (lf 1400875)) (node (lf 1908935) (lf 7527136372163099492404) (lf 1908935) (lf 1908935)) (node (lf 1657386792662171696) (lf 1098969578946330662) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161191059) (lf 10603749406) (lf 8560181054193896308774) (lf 14161191059)) (node (lf 12148170899) (lf 7084324429206577840156) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 9298122889031309770816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050675347548) (lf 1108015261108060268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7895918115861830975622) (lf 1135019267223158860) (lf 9076870068527682142312) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 94568603549726) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 1130494775062216712) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 1062926485121400844) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 1071939182068629526) (lf 10000343173)) (node (lf 1368227) (lf 1008901983707070510) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 16040960235) (lf 91269867290656) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 1008895936929988632) (lf 7231871364596804927524) (lf 95118293049483)) (node (lf 59926403915789) (lf 9297942723055982067736) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 8855392017465150701620) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 138004682096688) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516071190675) (lf 1080958479508570156) (lf 1071964470836232240) (lf 99516071190675)) (node (lf 101716973740181) (lf 98966515908636) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 116561923440716) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304157569248) (lf 738665108095631368) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 31337759285257) (lf 14228676692) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 9297978755151535980574) (lf 4362543129) (lf 4362543129)) (node (lf 15101321375) (lf 1130537656016338952) (lf 15101321375) (lf 15101321375)) (node (lf 3522863) (lf 78068547059726) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 1062939679260966944) (lf 4764852231)) (node (lf 3691372583) (lf 1080969473349779520) (lf 3691372583) (lf 3691372583)) (node (lf 141300197728441) (lf 131952938975276) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507057823917) (lf 17181138976) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7527046286980775231620) (lf 864780749122306076) (lf 7231952429390097743908) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 105563317338136) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679505) (lf 9298023804341949300790) (lf 1679505) (lf 1679505)) (node (lf 139104664576213) (lf 891820488761327684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822122132367603810436) (lf 1135002774548742190) (lf 140753461166128) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 7896125283639350624284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 16107044942) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 1153011673687425032) (lf 3482023) (lf 3482023))) (node (node (lf 101165338624136) (lf 16913031292) (lf 101165338624136) (lf 101165338624136)) (node (lf 1007679) (lf 954849988058923038) (lf 1007679) (lf 1007679)) (node (lf 1892547) (lf 1130533258238197772) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 675621310113693716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188963496369373188) (lf 116561319952468) (lf 129749620228128) (lf 1188963496369373188)) (node (lf 7046832167) (lf 1135039057157390448) (lf 7046832167) (lf 7046832167)) (node (lf 11953868503918561476612) (lf 112161863598126) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856700463) (lf 1098968479434702884) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6420178585566483398790) (lf 878296495940796446) (lf 1153051257985663012) (lf 6420178585566483398790)) (node (lf 3288719405) (lf 9298167903037351002136) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 8265060184905422045248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 1130537660177088582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834835) (lf 918839888039215168) (lf 9076870042139403075640) (lf 100615582834835)) (node (lf 105015777091735) (lf 8855446047466539712540) (lf 105015777091735) (lf 105015777091735)) (node (lf 1663131) (lf 131956428636256) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 8560117987306438590472) (lf 3195157) (lf 3195157))) (node (node (lf 846763051944411276) (lf 810733704497758236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 131951999451166) (lf 2056363) (lf 2056363)) (node (lf 16443580645) (lf 738675560972320788) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 1071938082557001748) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 9002839851673342902292) (lf 90119)) (node (lf 1302559) (lf 1134992877669023772) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 1044920335634071572) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907717) (lf 138549405024380) (lf 882806686598234144) (lf 9731907717)) (node (lf 3288637449) (lf 6420169582758764707864) (lf 3288637449) (lf 3288637449)) (node (lf 14295801989) (lf 8265096203806836424750) (lf 14295801989) (lf 14295801989)) (node (lf 1080995317913796782) (lf 91269867372582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206178758790) (lf 918823944785068062) (lf 1062940778772693030) (lf 783713206178758790)) (node (lf 62126769446959) (lf 6420178592157042720796) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 963875879145553984) (lf 7852433477) (lf 7852433477)) (node (lf 974953) (lf 1071984265065775208) (lf 974953) (lf 974953))) (node (node (lf 100615582834823) (lf 1135012670153392192) (lf 9002902928456405270596) (lf 100615582834823)) (node (lf 135801968418983) (lf 138548935098396) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 1130480481410842632) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 8781695088973470040072) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 140747554947094) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 918828891647868972) (lf 53330676293663) (lf 53330676293663)) (node (lf 12684992669) (lf 7527136367765052981292) (lf 12684992669) (lf 12684992669)) (node (lf 16040911047) (lf 882790749182656534) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888517) (lf 819744752580083736) (lf 1108013059601661984) (lf 24740957888517)) (node (lf 11611234443) (lf 7527046284777389129752) (lf 11611234443) (lf 11611234443)) (node (lf 15637979273) (lf 9298023803242437673012) (lf 15637979273) (lf 15637979273)) (node (lf 16175194349) (lf 138001057775664) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 819749701120606252) (lf 9076861025044543668262) (lf 1220629)) (node (lf 1482805) (lf 9297933718055750565916) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 9298239982621621616704) (lf 5839151175) (lf 5839151175)) (node (lf 141304224719085) (lf 140754334679156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 123158389325902) (lf 9076870070726705397868) (lf 1253401)) (node (lf 4362543159) (lf 95668115193886) (lf 4362543159) (lf 4362543159)) (node (lf 14832738461) (lf 882790748243132424) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 828739301008605196) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 1153022669743390742) (lf 13221601413)) (node (lf 29140078338053) (lf 918833289694380084) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 9224444023324234301610) (lf 138001057775648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 10939990040) (lf 9076545771971115532324) (lf 95118293082253)) (node (lf 130303739125901) (lf 8264952076524132401176) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758931085) (lf 9298167918430513791028) (lf 13758931085) (lf 13758931085)) (node (lf 16577880243) (lf 17180262427) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 11544059948) (lf 140750776483888) (lf 86321931657349)) (node (lf 103916265447589) (lf 9297978754052024352796) (lf 103916265447589) (lf 103916265447589)) (node (lf 794711) (lf 9298167931624653324364) (lf 794711) (lf 794711)) (node (lf 1157563658807279808) (lf 1071931485487104008) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 3825475609) (lf 14362894422) (lf 3825475609) (lf 3825475609)) (node (lf 106115288703129) (lf 7896071241543333707806) (lf 106115288703129) (lf 106115288703129)) (node (lf 17248821471) (lf 698136016963354636) (lf 17248821471) (lf 17248821471)) (node (lf 3506485) (lf 1071934784022118414) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 89620802043934) (lf 828753594659684384) (lf 10134560903)) (node (lf 819750800901554310) (lf 1135019265948090444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441922744) (lf 8264961095818015064110) (lf 140750441922744) (lf 140750441922744)) (node (lf 139104127590573) (lf 137999715532836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750407) (lf 954870333855924252) (lf 9002839860469435924516) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 963853888912998424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843345) (lf 12214452278) (lf 1843345) (lf 1843345)) (node (lf 1135041812513980596) (lf 1071964473856475204) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 954862087988478004) (lf 9002902921859335503928) (lf 1237015)) (node (lf 31339772698647) (lf 954848888547295260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 9298167936022699835476) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 8707610875103090622472) (lf 3227913) (lf 3227913))) (node (node (lf 1286299) (lf 810731505474502680) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 7896161313535881281566) (lf 1548459) (lf 1548459)) (node (lf 1990851) (lf 747682759824424974) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 1107966880112705556) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 9076843000750429503508) (lf 1204357)) (node (lf 86441664369572614550798350) (lf 810734804009386014) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 9003074085041038983332) (lf 1071941933398343700) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 1597584) (lf 1071957873766367264) (lf 1006739467)) (node (lf 7046733833) (lf 8264843990133075312664) (lf 7046733833) (lf 7046733833)) (node (lf 12027736546106338197510) (lf 9298167915131978907694) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 1130511269750145062) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 954870333990141982) (lf 140748628820006) (lf 9731940489)) (node (lf 7583834161) (lf 7822131141761518780444) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726246480931749908) (lf 12885540928) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 860217) (lf 1130538761970434152) (lf 860217) (lf 860217))) (node (node (lf 118208171532435) (lf 112155421147171) (lf 8707908146763358076998) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 7527046288075924013086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 698140414741495816) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 9076861008551869251592) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 9002749780780306956310) (lf 4630585349)) (node (lf 53330676293657) (lf 1080958478233501740) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 1062934734277804054) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474035109892) (lf 918841536568459288) (lf 1108016358136594464) (lf 9887797112474035109892)) (node (lf 15771984011) (lf 8855211858086892765208) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 8855355988668131672116) (lf 13758980235) (lf 13758980235)) (node (lf 141303419347177) (lf 138001997414448) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801155093) (lf 918841537910636588) (lf 1153052357631524902) (lf 46732801155093)) (node (lf 64325255864341) (lf 8264925057125391384604) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1008918473160114252) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 666607514862911496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18143619768329) (lf 963886881576763476) (lf 1153056760375722092) (lf 18143619768329)) (node (lf 35737953542169) (lf 7822230222052832739358) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338135) (lf 1044920334828765192) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 1107962482066325516) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 9076870023447705403414) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 864791193677463606) (lf 125906229502117) (lf 125906229502117)) (node (lf 96716463925156082222497824) (lf 8855401020266358947884) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68727060930637) (lf 138004279394336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093893) (lf 878288799225069596) (lf 891802890870849572) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 8264961083723387158552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 138550545711156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566579) (lf 1130512370469748792) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108257235077) (lf 864786796906020910) (lf 1108013059601662000) (lf 117108257235077)) (node (lf 134702591025317) (lf 7822284264148849655836) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510256153) (lf 138552156323916) (lf 6510256153) (lf 6510256153)) (node (lf 3219847) (lf 738665108900970504) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 15033172035) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717040857240) (lf 105563719991326) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892581) (lf 85221546786828) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 9076626824669780443150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 107213927612460) (lf 1098969576328445984) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 138548129792078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 8855504637150434525356) (lf 1130512369127571492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365067) (lf 1080971123422527516) (lf 8707908128071660404772) (lf 87420906365067)) (node (lf 131403384938639) (lf 8265096191712208519192) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 117659958689846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 140750642962500) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 12080930868) (lf 9003056044246666379320) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 10469621788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 138552693194836) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 1153012773199069192) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 954846693550620696) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 8855401012569777553438) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 1044920335231418382) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 6789140490831622602772) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1153055654958497812) (lf 1204359)) (node (lf 999903581552459926) (lf 954849992085504030) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 7449927751) (lf 140747421474836) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 711652308504789016) (lf 1062957271447273504) (lf 11476770955)) (node (lf 7046897673) (lf 711652309242986520) (lf 7046897673) (lf 7046897673)) (node (lf 1035945575395639430) (lf 7896026217641687826484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695729) (lf 1130531060959739942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570224147) (lf 1080971123556745246) (lf 8707691956389057855526) (lf 5570224147)) (node (lf 3557187603) (lf 9297870667660967264284) (lf 3557187603) (lf 3557187603)) (node (lf 134704470204565) (lf 9298113881832055013440) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 1130534364192292972) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 1008918477656555596) (lf 9003074085033454960744) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 738675560167014408) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 738667307118886924) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 828744798566744086) (lf 4630683653)) (node (lf 352291) (lf 864786795630952494) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 16175145191) (lf 140754333909014) (lf 16175145191) (lf 16175145191))) (node (node (lf 86321394720907) (lf 954870333587488792) (lf 140753998102560) (lf 86321394720907)) (node (lf 26941055082509) (lf 7822203197156533583896) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1080962874132250676) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153054011731837160) (lf 138004547862576) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83418980840614172431630340) (lf 954870334929666092) (lf 1071957873766367280) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 8264952078723155656732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 8265096220299510841420) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224686273) (lf 6789077433839769534472) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 18143619751945) (lf 1135023667417153620) (lf 1153056760912593012) (lf 18143619751945)) (node (lf 3825639449) (lf 98966650126366) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 1071941932593037320) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 9076870017950147264524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 828752495148040224) (lf 2617319431)) (node (lf 1026915284114751620) (lf 105562780581952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806208975238511067168) (lf 9298167914032467279916) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 110016382146554406048989228) (lf 134150821412896) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7526974222789667537028) (lf 878297595318222876) (lf 1098968476816900132) (lf 7526974222789667537028)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 7896071254737473241142) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852564533) (lf 1071957876786708536) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136348821) (lf 1008901984982138926) (lf 140753326932016) (lf 117110136348821)) (node (lf 134702322458773) (lf 9298023790048298139676) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 14362001486) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 8707601867903835865096) (lf 3326211) (lf 3326211))) (node (node (lf 101165338640532) (lf 16107724912) (lf 101165338640532) (lf 101165338640532)) (node (lf 499755) (lf 8265060166213724373022) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1044920335097200652) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 9076870019049658892302) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 105564056191040) (lf 107756703318048) (lf 13356032135)) (node (lf 7046750245) (lf 14228258900) (lf 7046750245) (lf 7046750245)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 1130533259848810532) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 13087506460) (lf 8781713118765142343716) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 9298122867041077215256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 918839882334961728) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 1062958374113345606) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84023517438318590189256710) (lf 864791194952532022) (lf 9003074058645175894072) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 8855401011470265925660) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 131955757547606) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 1098953083654111240) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280076) (lf 711654512695427100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466523) (lf 9298167906335885885470) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 1098963530759962638) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 8781397857995132813332) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 891795194289324054) (lf 1335435)) (node (lf 35736342749213) (lf 10604380190) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980123837) (lf 8264961094718503436332) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 1130493676490096662) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 878296495538143256) (lf 1107994367903711264) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 8855148807692109463576) (lf 3154485291) (lf 3154485291)) (node (lf 1630345) (lf 864790089736650804) (lf 1630345) (lf 1630345)) (node (lf 1657386792662138928) (lf 1130537658029604902) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 13087522846) (lf 9076689888258703278118) (lf 12013723795)) (node (lf 16308936883) (lf 7527046286976412385308) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 117660629778496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675347516) (lf 1130538762238869612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026205551489900690) (lf 13691543628) (lf 1153052362060709992) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 7084333437505344225310) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832804045) (lf 85221278351368) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 1107962482066194444) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 1107967979624464406) (lf 11074084997)) (node (lf 1400995) (lf 1080959577745129518) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 963864884029276204) (lf 12953575599) (lf 12953575599)) (node (lf 15906726091) (lf 137999849668640) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 1008913529116033048) (lf 8560036937906308562980) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 95667712540696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 9298113875234985246772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 134150821412912) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 1080971124496269356) (lf 140750642249776) (lf 117108257235091)) (node (lf 134702591025331) (lf 7084369465202851627036) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553853078) (lf 8855401037858544992332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304157569216) (lf 747672307484590088) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1677893641) (lf 1135024762163740707) (lf 1677893641) (lf 1677893641)) (node (lf 466969) (lf 100066161770526) (lf 466969) (lf 466969)) (node (lf 14967038111) (lf 1107970729612066824) (lf 14967038111) (lf 14967038111)) (node (lf 3326257) (lf 1071934784021987342) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617434119) (lf 89620399390744) (lf 1098968476816801824) (lf 2617434119)) (node (lf 3154436103) (lf 1135012668878323776) (lf 3154436103) (lf 3154436103)) (node (lf 106115624304824) (lf 138550008840236) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104396091597) (lf 17181925408) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046286980976582788) (lf 878307490923020316) (lf 7305739405685070168100) (lf 7527046286980976582788)) (node (lf 61026184060943) (lf 7896125281440327368728) (lf 61026184060943) (lf 61026184060943)) (node (lf 16175079629) (lf 105565330604086) (lf 16175079629) (lf 16175079629)) (node (lf 134706483601589) (lf 1130512371275055172) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822230220957885309074) (lf 11678277678) (lf 140753863868464) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 8265060165114212745244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007711) (lf 16912449614) (lf 1007711) (lf 1007711)) (node (lf 3514795) (lf 747672308155727880) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 702645114417414168) (lf 1269787) (lf 1269787)) (node (lf 417835) (lf 963857187447881758) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 1071941932861472780) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 6789077440436839301140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432583) (lf 123154966773795) (lf 130849266073632) (lf 84122371432583)) (node (lf 3825524745) (lf 16107307120) (lf 3825524745) (lf 3825524745)) (node (lf 11953940561512599404548) (lf 954858784151945262) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808201775) (lf 1130537657895387172) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 711647915559436422) (lf 783715955963707422) (lf 9076870031144286797860) (lf 711647915559436422)) (node (lf 35737416622125) (lf 123155503644696) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 135805122822326) (lf 1130538759688732742) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118207768879251) (lf 954868685058244672) (lf 9076897063737167347768) (lf 118207768879251)) (node (lf 135802505339063) (lf 9298167905236374257692) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956932425629850) (lf 138553498501216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227925) (lf 8707691939896383438856) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 864776900026302492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056347) (lf 138549069316126) (lf 2056347) (lf 2056347)) (node (lf 15638241477) (lf 747682760227078164) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 1098959680723877908) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 1153022669609173012) (lf 77978150488493595035746308)) (node (lf 18144022421519) (lf 10470162460) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575901) (lf 8855220876281263800364) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 1130531059751780372) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 1179683) (lf 891813885987192864) (lf 10268778629)) (node (lf 7046832165) (lf 7084252369413516525592) (lf 7046832165) (lf 7046832165)) (node (lf 117111747289221) (lf 116559910174766) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317913796782) (lf 137999849750566) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724190736521) (lf 918841536971112478) (lf 1071947978161651750) (lf 79724190736521)) (node (lf 4362477613) (lf 7084261378811794538524) (lf 4362477613) (lf 4362477613)) (node (lf 5704818709) (lf 1008911876090347584) (lf 5704818709) (lf 5704818709)) (node (lf 974905) (lf 1099005862830047336) (lf 974905) (lf 974905))) (node (node (lf 118207768879239) (lf 12886237248) (lf 9003056050843736145988) (lf 118207768879239)) (node (lf 135801968418967) (lf 6420241643651337650206) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 698136016694919176) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 9003056017858387312648) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3514795) (lf 738672805482364950) (lf 1089541)) (node (lf 35736342732825) (lf 94567664304172) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 16040911015) (lf 891797948437413910) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 864780748853870616) (lf 140753058463776) (lf 42333143932933)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 1908873) (lf 105565196386356) (lf 1908873) (lf 1908873)) (node (lf 141303419363561) (lf 107762541953072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004465171) (lf 864785697394393132) (lf 1153051258119880742) (lf 29139004465171)) (node (lf 64324987412517) (lf 94568469331996) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667591) (lf 131954281152576) (lf 7986667591) (lf 7986667591)) (node (lf 141304224719037) (lf 140754334695542) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143619768341) (lf 1335374) (lf 1153052362329145452) (lf 18143619768341)) (node (lf 466999) (lf 7084360459103108497438) (lf 466999) (lf 466999)) (node (lf 16980353181) (lf 1130511267736879112) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 1044912086343614476) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 8560181045397803286550) (lf 11074183301)) (node (lf 55528894341157) (lf 954862086713409588) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144030826654) (lf 8855392013067104190508) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1941613) (lf 107762541953056) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 10201096216) (lf 1153012775078117412) (lf 112710479126669)) (node (lf 130303739076749) (lf 9297969744653746339864) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 123157382692916) (lf 15906480269) (lf 15906480269)) (node (lf 16309182643) (lf 17181138992) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339658901) (lf 11543273516) (lf 1062977062656868400) (lf 99516339658901)) (node (lf 103916265447573) (lf 100066027552796) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510272537) (lf 123158993305676) (lf 6510272537) (lf 6510272537)) (node (lf 3162371) (lf 1107960283042938888) (lf 3162371) (lf 3162371))) (node (node (lf 3825410057) (lf 1080987066810892384) (lf 3825410057) (lf 3825410057)) (node (lf 864792845495992472) (lf 8265006123018195828766) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17248821469) (lf 738675560435449868) (lf 17248821469) (lf 17248821469)) (node (lf 3359031) (lf 140747018207246) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 107212988088350) (lf 1044926379994693664) (lf 11208302727)) (node (lf 1035927981531652258) (lf 13691387980) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140750441906360) (lf 100067235512366) (lf 140750441906360) (lf 140750441906360)) (node (lf 139104127393965) (lf 828752501791981604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863667727) (lf 963877533110681628) (lf 1153022670682914852) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 1080947480969461784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1974417) (lf 8265096208204882935862) (lf 1974417) (lf 1974417)) (node (lf 1135041812513849524) (lf 1130534361507938372) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30238650343447) (lf 954870335466537012) (lf 9076689898154307928120) (lf 30238650343447)) (node (lf 65424767508519) (lf 963856087936253980) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 123159530176596) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 8781397851398063046664) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 819738704729260056) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 8855392005370522796062) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 85221681004558) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 140747420729364) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 9003074038853966594068) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 819742003264143390) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 7896017206044386557996) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 734172511369134104) (lf 1098979471933243424) (lf 5033271307)) (node (lf 3825606665) (lf 85772107743256) (lf 3825606665) (lf 3825606665)) (node (lf 12027736550504384708614) (lf 123156980039726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 891803996086911014) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 1008895937332641822) (lf 7231952430489609371686) (lf 79724123619464)) (node (lf 11216124835161333678124) (lf 7895918118056491204636) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693418338862825528) (lf 140753058881640) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782145171) (lf 954875282128011340) (lf 9003056051943247773766) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 774706002561171486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 1130485978969063432) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 1153051256106614792) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 9076536757075279380502) (lf 1409392645)) (node (lf 10625612834976808796184) (lf 1135001673762045996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592311) (lf 105564659515436) (lf 4362592311) (lf 4362592311)) (node (lf 9076870068535266164902) (lf 1071941933532561430) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121270128132100) (lf 107212584894488) (lf 140753461166112) (lf 9887797121270128132100)) (node (lf 8633859947400709554314) (lf 9297933715856727310360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 9298077846437966217268) (lf 15772246155) (lf 15772246155)) (node (lf 16175177961) (lf 127553751547952) (lf 16175177961) (lf 16175177961))) (node (node (lf 29139004465157) (lf 94568939372588) (lf 1153055656166457382) (lf 29139004465157)) (node (lf 64324987297813) (lf 8855220867485170778140) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1135019264605536332) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 6789068426640514777096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214797335) (lf 1008922877850550356) (lf 9076897093423981297774) (lf 2214797335)) (node (lf 4362543157) (lf 8264952079822667284510) (lf 4362543157) (lf 4362543157)) (node (lf 6510338127) (lf 1130531058946473992) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 8707691942095406694412) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1153052356557783062) (lf 1105927)) (node (lf 125905692565637) (lf 100065222443062) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 9298122878036193493036) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 68727060930605) (lf 138004547862560) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835717) (lf 774708756574732316) (lf 1044925280483147812) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 100065759117336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 7527136373262611120182) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679221) (lf 1044936279022436408) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136316053) (lf 918829986595848227) (lf 140753058463792) (lf 117110136316053)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 696345) (lf 963886874261880910) (lf 696345) (lf 696345)) (node (lf 3227907) (lf 6789140484234552836104) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 15033983072) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 918821190637289502) (lf 105565532897432) (lf 105565532897432)) (node (lf 1925349) (lf 137998104920076) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 8781695092272004923406) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 95668451541038) (lf 1107976775717404704) (lf 13355835527)) (node (lf 3288653861) (lf 1179726) (lf 3288653861) (lf 3288653861)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 9298240007368015970476) (lf 1044925283906158628) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96216999387275) (lf 1135014318951071772) (lf 8781695104366632828964) (lf 96216999387275)) (node (lf 855780147877691534) (lf 9298113859841822457880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 123157516910646) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 140750642700356) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650327047) (lf 12080144436) (lf 9076843020541638803512) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 7896161312436369653788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 9298167937122211463254) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 828737101985349640) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 1008889889079164952) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564827) (lf 9298122870339612098590) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 1071941932995690510) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 8560027921910960783380) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 738672804677025814) (lf 1335431)) (node (lf 999903581552459918) (lf 963857191340261406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 98967589650476) (lf 12953559221) (lf 12953559221)) (node (lf 7986798663) (lf 85222217744406) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 878288798956634136) (lf 1107993268392067104) (lf 13624254603)) (node (lf 10920940896786848202760) (lf 7822131139562495524888) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1630405) (lf 8264961099116549947444) (lf 1630405) (lf 1630405)) (node (lf 1657386792662171752) (lf 1062940781927301158) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 9002839861568947552294) (lf 10134659219)) (node (lf 7717953587) (lf 86871887822876) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653364932) (lf 116561118134336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 1099008061853302892) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145159) (lf 1008918479804039244) (lf 9076861061328427384936) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 8855211861385427648542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1130493675550572552) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 747674506507845644) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 891795194289455126) (lf 4630814725)) (node (lf 417827) (lf 95667175931950) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 8265060173910305767468) (lf 4228309023) (lf 4228309023)) (node (lf 131957033582820) (lf 90170355646496) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95117487743115) (lf 963853888912908312) (lf 747687701318516772) (lf 95117487743115)) (node (lf 59926672416805) (lf 8264925054926368129048) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285601153092) (lf 12080234548) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1990771) (lf 130852286480432) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371656237060) (lf 1008913530458210348) (lf 1107986671322202160) (lf 83418980840616371656237060)) (node (lf 93091568025198314593222676) (lf 8855247889082935050268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917328870719638) (lf 8855392030659290234956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224555201) (lf 8781325793804024987656) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31338296188949) (lf 14228414548) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543129) (lf 7084369466302363254814) (lf 4362543129) (lf 4362543129)) (node (lf 6375989279) (lf 1130534357481406472) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 1153052355886694412) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 891802890870751264) (lf 4764803079)) (node (lf 1026919682161262724) (lf 954868683783176256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806208974138999439392) (lf 123156845821996) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 132507057873069) (lf 138005084799008) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046280383705464964) (lf 810737553593761820) (lf 1107975676205858852) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 8265006119719660945432) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843405) (lf 8265006136212335362102) (lf 1843405) (lf 1843405)) (node (lf 7852433461) (lf 1130537659237564472) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283269) (lf 1080959575597105187) (lf 1099009158747635760) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 1135030259721961550) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 9002749773083725561864) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 16912769148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516147) (lf 9298077834343338311710) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 1130531059214909452) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 1153052356020912142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 107215269789760) (lf 108856349163552) (lf 7305658333200028598407)) (node (lf 3825606695) (lf 14362476630) (lf 3825606695) (lf 3825606695)) (node (lf 1728707) (lf 105564793733166) (lf 1728707) (lf 1728707)) (node (lf 62129856929871) (lf 1071946881670430756) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 9003074047650059616292) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 117657945423896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 1130533262130511942) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84023517546404981246148614) (lf 12215148598) (lf 9076861034940148318264) (lf 84023517546404981246148614)) (node (lf 135802102669491) (lf 9298122869240100470812) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 138552827412566) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 140746615554056) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 774704907478728732) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 123155906297886) (lf 2056371) (lf 2056371)) (node (lf 6778560549) (lf 698140415546802196) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 9002758786880050085908) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1044917583901622294) (lf 1597579)) (node (lf 53328528793629) (lf 783720902826508332) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058221) (lf 8855256905078282829868) (lf 12685058221) (lf 12685058221)) (node (lf 15638257863) (lf 747682760361295894) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 783715955561054232) (lf 140750776483872) (lf 1155085)) (node (lf 3154468875) (lf 9297870665461944008728) (lf 3154468875) (lf 3154468875)) (node (lf 15637995657) (lf 7822284277342989189172) (lf 15637995657) (lf 15637995657)) (node (lf 1657386792527921200) (lf 1130538757541249062) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 8707908129171172032550) (lf 14161207443)) (node (lf 12282388627) (lf 7895981168451274506268) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 8855446067257749012544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050675216444) (lf 1130537662861443182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026202252887867526) (lf 13690830915) (lf 9076897090125446414440) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 7527055295275178770462) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 137997836484616) (lf 16980353237) (lf 16980353237)) (node (lf 3211553) (lf 140746883858444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 140747555078166) (lf 13221568645)) (node (lf 1466531) (lf 11678122030) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1008900880974069804) (lf 12953575583) (lf 12953575583)) (node (lf 15906726059) (lf 10402267168) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720901) (lf 1080971123154092056) (lf 8707610890496253411364) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 6715425574329711493144) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980237) (lf 116560312827956) (lf 13758980237) (lf 13758980237)) (node (lf 16443662547) (lf 138005084799024) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 1135001672419213347) (lf 1044943972181000240) (lf 99516339626131)) (node (lf 99517816152213) (lf 7527091322972686172188) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 9298122895628379537484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 74770012176392) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 3825410069) (lf 1135024766928781398) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 7527136360068471586846) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 1130538755527983112) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 1107963581577822222) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 107212585435160) (lf 1107975676205760544) (lf 4764917767)) (node (lf 6912598055) (lf 12886081600) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231151800) (lf 98967723868206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091565) (lf 747687708499165220) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 918841536836894748) (lf 8560118002699601379364) (lf 1171471)) (node (lf 25841409253391) (lf 9298077831044803428376) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101173905) (lf 7896125297933001785398) (lf 15101173905) (lf 15101173905)) (node (lf 139104664461525) (lf 1044942876092203076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230218758660702340) (lf 13087653934) (lf 140753998102576) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 8855355975473992138780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 614427) (lf 9298122900026426048596) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 6789149491433807593480) (lf 3547567) (lf 3547567))) (node (node (lf 237595) (lf 711652313672171544) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 1008893184392675358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990891) (lf 140747891376140) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 81367081943060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907719) (lf 123156242235488) (lf 134148203610144) (lf 9731907719)) (node (lf 7046897703) (lf 16912613500) (lf 7046897703) (lf 7046897703)) (node (lf 11953940565910645915652) (lf 963865983540903982) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507192090799) (lf 1107975678689460260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783705509597364358) (lf 810737553727979550) (lf 1153055656032239652) (lf 783705509597364358)) (node (lf 62125695688749) (lf 131951596797976) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933445) (lf 9298077853035035983936) (lf 5704933445) (lf 5704933445)) (node (lf 1112522164304265398) (lf 140754334302278) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301511) (lf 963875879145439267) (lf 1153055657374416952) (lf 87421443301511)) (node (lf 101717107859607) (lf 123155772080156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 138554572243056) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 8781478916191355863048) (lf 3277077) (lf 3277077))) (node (node (lf 990895282651873428) (lf 954848892573876252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 7084333445201925619756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241445) (lf 85222083657748) (lf 15638241445) (lf 15638241445)) (node (lf 3490125) (lf 140747420860436) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p32353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af439286e2a6031e243ca52af85560ffa3f1d2af0fc54bfe016853ca5fb1af437a47698c424a1a048c76901214bee23586170a4e123a97cc623242e177c34252f78bbe1b8a29ec4690bea141423f453b8a7615b429e484389de14e21b0c50708fd05d6235848f02ea0d843f943958c2e14b4247439387260fac1ca477790861dda3c2c00d001206621b0c8370f090d761b083e306b9490e03a9242a5eb060c2de8538a5e705242d0851a834310242018405182906760d0801503394bc697892f320b20a2484452f3851a0a5482a52f19e863d041458f3aa5df08e402182508dd70ef41dc8ac08dcf045c0ac46738dd61744373466f8ce6173c33752ed85824bae42a87af907e1eba974c6d30dae3452973c85923da1ece3ef87b2a5cb0a7417252e38c160962970c50f0af94b7e31d8684a5bb1af4372437786fa0ddc1ff52db88820e3296cc11703354b5e2e685cf0d094b5608b815ea5a7024c06b46fd8e261cfa37cc6f90bb21bf2968c6670e751e8e1ef87a3109947e60f391f90af94b1e0a092c684db18ac13652cf887a4962966c3ed05954b2e23885950b2e12223e5c8470f954b263778ace89f311c42e884f9091216840a0851aa58f168422a52c58dee1bd41c585368403079410052c381260352960c1eb03ca035295fc4f10d914af604980fca5170bbc0815289a5124a2a95dc23d054a009295cc43d08b91236235848ca2fb1c24386917ca56f11ac030848ea56b0c641ff52b38476189c2f452b1a56229243688a46a5631b4c36b8a72a55f212c3b147ed8fda21243b052ad802a006c07e52ab85460bba407c853108e203a8e9c71123a54aa630d86368f47216c3e6424984621e8c12452a78862113a422c40708a11d663ac8844a54b161438d447d88d211f2951c8490fd94a8695092a320ce09bc82c52a3850e09ec82852a1a0a641e413a90628e3b1c4438e41c1836a06b40e08fdc8e371c4438d529f8e22103c38e46bf8e2a1afa94ece590e0a392a576c1b90a0e2bb235fc6bf0af94a6e370872c81bb0854222810281b3036400580dc8d17110c345529983c210dc0b3820aa52f078421c80e7041949e62189278a52b1b7c36d85e8a527104c3298720a523170c229928f904a209c3ed421583ce08523a6c58f0c9a474a397c5a30e5d058e389872d0e5e1af430085e882bb0574006816288cf08e401e8609069a095a232c46707c211923a5c0070e9a1d2a946c097097e035a24ac07308e614cc3148494a51744c4383914ca5131c343829136a50f08ec1bf826aa50b0e4429c831909de0582941c62104d54a062fd8636a4ff0e0c37d527d86420ffa93dc319071d49e62048452a4ef11c411c804b004949d6277857c9be70a8c164477b90961dea6f7cdf31bde15f23f4c81d0fd11e0608c83fe8eaf1d5c3c0409d83d60272409c837102549ce04c80fca4e3189431682f08ebf1e742e1875f105149be2c9858718a949762d885b7187d1e4e92e87928eb71d6c3cc526d80360662935c63b0d0549a6924884ca4cf18ac1355265847609b2931c11d0331498608b81988f1f166c3c7525f884a07fa401c5af0b0e134c2e1880324bb216c40f525b82a60504012414d827a0534012525985460bd20ffc5a103fd495e2ce8518a4ab11cc24a5241a482170a929c4730c5a125291fc1e5247d494611d862d04d9493e20d8462a49b1f943b7c8430edd492e20e8462a47b079491e524990b6200a3bfc8370efd491e389872ea48b212c3f152438c5a09aa403c78910411d6e3ad88068f5721443d55241909e2082918c1e5246148fe2d2923d883608023d1c7e9103a1e8a91dc5a3099948e620c9208a46f1f8c4258810a38316948e052358f86211c3c552318b4e48c2919c1e703d603f2918c429040148be369840f0e3d48b63198243219d48ae31d866aa4531f0c4238852a44f0a8c17852258b9a1bda911c7090e164222851d08f0e1a428a910c5d90bbe1a0a90fc5cd0b9e1a0a90ec75d10ad486e04f92198c8e482290bc6230ded485634d883d8eb620f28f5c41123d5484e4279200a423106422e5201881a4802907c3c5238d48361f982f8a41708f411f83fea4130a8c1675207895a15f2902c713084e199c39852038c661a728ecc71123b1480638885930da61c7a8ffd1e108a147f63ea878990a21e228fdd1e1089d47e608f8214a3ef1f543e0c8510f8147d623a84770af947ce1898334a3e30ce48f351d1a3a21a7a8f7c1250d96146a8f6c64f058147ae2c9864f0e4147a618c91e78546107c1ff51e583be164c0f951e38e220ebc369844f0e3a478642787d4a3bf10840a38454a3bb08040fe842102bd476e1898370a3b3164c38f482b829e076a345c1e703020852344c67b20f9040e34485d70d150406080801302051f763af87dc8f771d7c3dd47498e9220ac2e547b7907e1eda3dac85b0f69475e08b8024842f079c10b51d589de146a8e9c69b0e42474641d884f90a2213a8e7c7d3239b216c3c9479b904e1e6a8e5c09f059d47261f1838ea38f105c22e51c5883e0b2a8e1c3d9058147060f280d10f1f1094100475d8eba1e3a8dfc5af0b85115e2ef85cf0852169c22a81ff0e62051c37441ff83ca05240ff445583ca07fa1e9c45707a611528dec1df0b0e101c11581f2a37707842d88433041546e61d1842f08a946de32283f90af9) (ReplayFast.packedGroup 6 0x3f46023904a9f1b16f410b41779fa2465c8c991a91f1a454c0bb9393050a43e29c9c5ff25514e460048256a71f17ec95446c18d820c8a9c6c26923d209aa943c071250d4e2e023860906aa095a995c60b009612228d6c43b241d464e0bb86ab235945de3ea8450a24b177c2e786e8a09717fc808c34b04ad3c7618c839082ef3c747e89197004e00248d48f8d22a609e41478285224a45dc87c86210ed2011c135904b20220d8c02981a9022201ec3b0878302ee126c29491929fa346a47e88f8ca34b18b41344fd18526454a78ed1a91f1a3c7487c828522a53c768d48f8d1fa245dc78e912504f2454a7e8d1a91f1a0a3c8a94f1da34a454c8d48f8d1e3a3c6c14991970bfe4df43b48257009e01d4036904b0696464c7e89011005606a499593898fda01ea3b5c7470ed602ba9c3c60904ad4e1628b93838ac614e29c0c5cd04a91e8620f92088eeb053c8ea40e982fa048a055c5ff04a900c6103808d056a00c402c81ef01561dac3b887750f4203a4180822ea6ff141c23f51a9894e465c8a98291050e46a29bec6210bfe09ac134825723d209529bdc60b04ad4de617e89e0a6ef106422e937587da0b3a9b9c60b04a91d2e088808d005e1d2a9b8c065039a022a3a5c46b0e964d0a9b7c03d04a14db60a384210b4a11528d4d0f922ee119c38491a885a7045c16992d8908f0bb4423502f8a5240ba9a1c05f26854dae1e1845ca6d30b1431f90eaa6cf10ec22f47f180b64cac16e87f0a6cb0c641ab53638c5609a29b0c2ab0bd14d7e3938672a6bb1454244535b8bae19a29acc34908b60f42875c095055d40a68759028a6af10fc23153558e124352926c5f3011a00cc15c80af249a11f298ad21f25514b1630d85f925371a8431b52938bf218da917c3e50401488e1a78516a3db165428c474f8e9e03aa8f5c41b08a9477621f8210a0af00d429e502f8a4e40ba80bd01720ad46de18d81229093212486f90b904f643223a7c7770e9d43ae294852b21d543762dd8212a02f14a480b50a3a1d21c3486e4a9b895a0272546ce6b1cda15f242dc0b5004921462dd82169097166c0fe48499092433c13b90bc909309fc14890b6908f189c13440078efe001a41fcad715360874546483783564c5235fd1f50d7d20be31592c482eb017c0ba474d8e221d32416c1e523b913e600684f8904f1c5c8db44578e2e115a412c41323d9207691190a28cab1a4432a439588d60e5240dc71125252066389929a83e7077c0f9420983c20822106c1e104191c8e388872283eb077c0fa41f783be07da0f8c1df03e111ee234847a890311a4240420f83c2083a105c1e10415123e235848e902f1c448f547df8e2248ba38fc7110e3d1c8638887208f3b1f7c3ce47918fbe1e423e7c8270f9d202641388248fff209c40447d1904e1ffa3aac7d10ea91ef63e887bc8ecf1f443b34753903a1d4a3fac81d0fe91dce40e87728ffb20fc3fe47a7907e1e9a3e1c8470f851e9642387a48ea321443a843df90a20f7a048c85101211fee42887fa901b216c40647c790b61f1a3d0c8370f411db6425876c8e8f21243a345cb905e172a40ac82d0b95158640d8560901b20542b047cf903215823a8c8170ac113b640684ec87bf1f3c1ef40078ea2001a3a7c74f000d1d1e3a380068ea71d4c00347558eaa001a990c1e526414cae02d932aa5c708e497152bf8e2a4afa397c7130e5d4a5e2db9296a42310f4908478f83ca1e3a091c1e902451b2638a86c8855f08f41574269847609a2133c23b04cd12c623a84b0a37708948dd41fb83ca07ea0fec1e503f9080e0f2820284b308e412c42578472095a129c23904a5095611c825484cb08ec132448988e21222322c7170c891cb6389872c8e571c4c3954323847e0c8a27dc47709f5094611c82508427079c109421983ce0862108c1e704211cc63898730a3b310548ec526780e2499a3b4c0710ed1494603a9250a40b168c902535389de14d29a8c17900490b4e0768024859b0b341f282d286c300d41b0534f8c7619a28f4c44123d14c4622d9310a69b019c983534b8aca14d21b9c37307fd188e31186f4a4cf08ec1c592668e971d2c3f7534984760e043158266a60f08ec983436188d217c41b0534388d64d0a35fc6bf0afa047c27d52e180ea494a289c51325c111fe234847ea68f108c1ff534587061be2136c07104760e2c13653038c024c0a9a0c23b26814d0e294848ea48708ec1c09242a6830dfc921533f812e15f299ec06f24a94c2635e860726114c1e3159306a67718ac37a53398c7a15f299bc111035605da99ac59d0a351dd642487748cab0ae42f984b50ca91f3642d87cd07bd4cce08881ab0a0e00d409a5331883e0d7a997c4cf0fe24caa996c5f90c761a84336532b8c2a133c24653298d7a1bda941c23b2485148611d92828a3b14742b28520a64f106416453258bf64c8e35392a88fe303ac3bb87f0a64316840fe531f8bf64c7630e8636a63715d42b78534a63318dc2f482ab0cfe0bd298bc43b071a0f8c22e5315806a141c088847f02ee1f843c1c8490f054c4e1c1819ea6230d1c1e8433b868e0cec1ff46558c721952264c5db0bba0092260c4c9098215f2987c05725f54c36392873ca6170e141c483fe84d708ec13547e38fc601ea984c515069e1ba2983c38104d54c16350861b0d0d4bde97b8668a607)) (q (ReplayFast.packedGroup 6 0x3adc73194d305761334238802504760bc4742892105c204146f3492f87ce0fe4167857b03d215ac0f5892f1d663734a638e6329a6534426654d39cc60aec0f481eb125612d475394d188e2009411d8e85094653361398d9ca98f0f9c1fc82cf1dd937166e58dc51b8e0b6415b89209ddb07a40f594d0925f531c1f383f9059e07a40f5892f056e0ae4a688dc6925f531c1f383f9059e3bb42bd81e90ad607aca6684cd125e5324a6794d184aa08e42e980249bd710cc228492b83d207ac495892d004924be1fc81e907de07ac0f382ef124224c4012892f11ee37ac495493183ce24c449688fb1bd7039c6f584b51b8953361f383f9059e3bb40f481eb24ee5332a67d4cf04de0a146cc54cf9cbe09e46ca54cd8942532ea65828704f6397aa65ce6f04de3a4aa64c10b2465531e1f383f9059e3bb40f481eb1d2e531c01282392991531e1f383f9059e3bb474b94c7299309bc73954c78ba60952991c10b01f53bb60f481eb047600942e98eed264609547395323850e3c0414284a71b613bb62b5857b08e21334a6382b7125a3bb499182871ba94c8e2b5857b08e2133415b892d1dda174c9918dde9ddb174c23884b529923b7c9918eeca9930adc2388695127a1aac77654c78ba611c4a6382b9125a12d412a8e68a98b0f9c1fc82cf1b9a07a40f594c50476009414385d3298f09546e354c59b9a09ec6e5492183d207ac490891f0049530e15b8dc69033167c2118818a9830d3412954bf815207d2a5ec47708e614daa5dc6030c02145aa5cc58523fe1c82a5bc7170c8215f2a5ac23d04760bbaa59c5a10132024c2be83e9040152c62c393c6a95f48c40209476a95b08ac11689dca95706340c98024a95313bc28c54a785520bd2a52c583284d528e22185bd032a0852a50c5d90b9a1ba2a4fc44303020842a4ec5bd0306084aa4dc5bd03060852a4cc44303220842a4bc8070b8552562d88bcca92727f410f8a10a92317642ed85dd0dd24b1c012548f8c7a12c2a46c4290e5950be2c7939f285d50b62d3942ca8ef169ca3b5425875e5092a44c40505fa5222a3dc74123550bde2d3947a85e70bdc1f682f2a9170524990545588425152a44c29d0581521e184941aa90b037c10754838292146227fc4ff101952060c381d8a8ff13a439e547d8b36477aa3dc14728ed51e60639230a8ef10a422a5475885248c4263872ea87f1b4c209864f0e3a214c42a87c30f5e50faa39c0c703f951c639e85c88f7f1f1c3df544f8b32513aa37c43d05e151b63158266a8d716143ef546989ee048aa33c41d0e6e475aa32c41d248d518e0368264a8c30bfc14e865101520b027fcc633061248b412892ef008e3e9e7d381ef1ff1517e3198309229d517639d8464a8b71a3439d54598e7646aaa2bc40b04860ecc19b5455828e07eaa29c0e727530b949d484d4a7bf04949ef5451887a483a8a9c60122a619b2a27c737248d51362c78720a8970d3c372522d861248b2a24c2610799511e1bf807124c1511604f82c28f371e6c172544380e209923dcc60504a51e6e3cd87b8a45348a419954418b2a4ecaa1fc30904860afca1ec3dd066550ee09281faa8730c4c1cf8332a86f094ca1ac6090c0a1cc291fc0c7247d50ce14e82ff058150c61218332a85f194c2c78722a85b10a4923481b8b1e206aa15c42903fd509636b87ad880a50943ea844f07b20f5c16083350f861eb2a12c7ab0f825092a14c3d70665509e25584baa84b0b041ee8334a847098496d54218cb6195e32b85e8a6d710ec9b5541f90b24efaa0ec6d32805506e319869ea8330c4c1cf93e8a82f109406281fb0272051403e92bb27e14f5621393d4a8270304a09541587560c342275413816e00928fdd1fb0e3d5046326940f889e50368f08720a8174e9425b5409895612daa02c59b2809501e0b281d2a80b1e3c22a8041017604e4012540386264fa620793e8a80310dc2da81730dde083c1b893ff8f961e5a9eac59927a94ff62cd8454a7f701b417a53f3884a4fca9fcc4f302454fde1399102a7eb098407982eea7ab1ccc9ea53f38b364e729f8c0c503f60b3c164814527d54fbe2db80e7041d4fb616493eb8c0a095a9f4c3350f86214c38f53e7882a164c3238720a7cb10649dc53e389de14da9f0c0c524614f7e365835aa7bb03140fd47c58b261f129edc4ab09a94f660a7835aa7af18cc387436f80da009216bc2d706dd4f5632f9246a7a719849e8c0c9059d4f3e2c587de835b36ec0d68e32a79b16ec34553cb8c9e205c97582bea79310749dc53af888a4eba3e2c313081e1b6409883350f8a1f0c3ae885303ee1c8c04f8647059d4f1e09481f2a78b0fcc16553c3813e07da9e0c58b0da21c7a9dfc6d123b14ef60aa8454a777194c5c053b9887a118a9dbc43d05e94ed62cd91eaa76716e42e453b1826207da9d7c0f510a14eb607a82f4a757188413353a98f76202a9d3c7fd0f194e963e88856a747182412953a1896215f29cfc8550ffa12ea9cec0c504014e6e1538668a733180437285df0cd1471e21d83bf238d4e5e0238250a72b17fc12953938b3648f29a3c59b0401475e21d83c308c11fb63f6848e8d7f00f412a45118aca144435f41f9808205840f281f90af946a603591d6a32f1ba43718319268d464e08c8322908f01b442351538bbe1ba287cc41b08b91ea63e687a90581) (ReplayFast.packedGroup 6 0x4c1c4134027815a3abc0f481e7004e06641c18826804f07a40f58e21004e22d42388835004a08ec74248b583d215ac2bc81eb1d4e23ec6ff85190a0e06ac45a88b1004923ee0f481e50ad615e40ad922302b120d60568eaf03d207ac93b883384ea398a013c0ad1d5e009c742883184ea0a04731803d1b39209e3828ec0804f009c755862d0ae615e498387e58a72495202fc28d1cc5009e0138e211d5e18449a1805f0fde1fdc92287670fca36740d8807a8fcb00fc01d8ea706c237fa1cad38907291ef612582c880ab015c02a80531d563a149a08e208ee70a541468ea32022398a32ac6af0c6d1326487821d130111f60f481eb099102b60028dcd094e367435785f9015a18da0eec2e11d0902b61fc83ef0c36188430f8eb71d0a0bc4755805529a2379c04682e1265d023e31b86ad1d8d00161f383f9059e23ec0478eb31b9a0014753803f1b3a01246ff81bd0096398c15d81e50ae615e4146828904e612147578ea31d0a4c1c3b486211d8214e4710826b0a562c7c5548c4302620f046074005811e373475988fb0be612d432a82bb1cc6011c6ff803d1b3a009c23e87e50fd61dbc3b3877300f600140ee80ac8ee7011c6ff803d1b3a06d471f46558ad615ec23c84cd011e373475984b511f60f9c1fc82cf0ee6011c6ff84790ad615e432a47738ad615ec23c84cd011e373475984b511f6009c1f383f9059e398c3b98d9d009a1ef46ce8e6305123a8a3dec4b50be61ef40d281cb1c42014c3f1847c8f7b12d40f38aa504e63a14a2381b11c411dce0f28b1d007637fc0eec1ef1c7d023e47d808f03ba36c401e8e73094e0a1c7804031834e00c20eec08f07ce0fe416788fb001e00440ee82931e0107761428e730bfe15ec1fc83ef04f20a3c74b8ed30c4209a418785e90c8a211c98c408f91f60f9c1fc82cf0af615ac047877303ba00fc26680850f7a371425382871dbd1ef615c84b51449077647d808f0ee615ec2b581dd08f212d426687bc83bb37140ee8da48f7b23ec04783e707f20b3c3b982b90f7a043c51247bd83ce2e340f28b1d03d603f46c884e5043e30da3b9cd83007a371c14384a71ba9195628c85071865023e32a808f0f7a0a4c6ea861b1baa23ec007801107ce0fe416783ef04f20a141478dcb1b8e1dcc13485ff104d1ef60f581e7020a0bb413c8dca8cab023c47d87bd0caa0a4c6f694d105da09e474946558526195476f804b0fd30a1473747bd850a1ef403c94cf057223ec1f383f9059e15ec0f4856b0af207ac93b80470bfe133414787e92982147c13c8e8b1bfa3a6c25a850b18651fa613c8e888f7b0a3c047861b11f6003c00883e707f20b3c1f7884704d21fa42ff87bd104f177c98c47e99cce4c1c73f86a9271e1c0c73d47bd908e00440f481eb24ee17fc959830f1bd23b2c32ac4b524990c3e1fa8579260e1ef2047c8fb001e00441f383f9059e15ec2b983ef0ad60fd42bc8827126e0bc4047828505260a3c3b9830f1cee3c1432a8ed48ee70fd42bc8dc71baa374432ac5ff0c424c1c3f4430f8ad615ec47d85730af2209c1fc83ef126e0bc4047828505260a3c18784cd004e003c00883e7059e0ae432a8773106212d424d8eda906315cc2bc892f1d963b6c9a093070a72494a3b9c1e51cde3b7c02384b51c0a2c740f78e4a8cab19544988ede8cab185423582b90c7218843b98e671d9617fc2f98655096a17a441889290d6e1d223b9c62107ea15e43b493070ee617fc3f4c5e90f7b530436447738ae6122c2bc853f1cd2386c73f84b50a5a30d2187c04b094239ba047c8fb1c1a023c23c8dc503bb0a1c2508dac811f38346c182b91b020f9c1fc82cf11f60fbc49b82f51bba1a44013857b03ba07942b581e7099a36942f98655096a20cc41a8b1d171a1dcc3f487bd0902163406f82d5015e0c3c618808f0866101c10e85b7041a1e543c487510a0607ca706c8fb010a07ac0f383f907de24dc07e82f49bbb15ec0f2856b1bba36d415c803f007613347728e0d096a3c4a6e2cdc5009600fc6ca4dc59b4a00f47344937926e37149918d95299e0a4c13486211cdd4c8e6e28937299e0a1414382690c4236b26e2c9371b8a371c143826f1baa377c6e54dd983d6079c9914dc58ad615ec47d803f099a0f9c1fc82cf126e376401f94c31b8a39a2a61c03f050e09bc61d84b51dbe377c7454f13963a07bc7284ddf8c4209a249bc56b0af607ac0f49277099a23ec01e83e707f20b3c49b8d8304f2372c13486210526375249bc2b9126e371625a8c3a926f369413c8e8b04d218841498ede926312d4497c5f31257195441987e908f923ee1f383f9059e3bb449783e707f20b3c0f483ef03d6531c6e28dd9125624c417a82f10476009478988fb1bba1a4449e94c51baa1acc6ef48fb83ca23440f388fb08e212d443694c309d2391c10f89369e273764739886d02160a146d849319bb207a40f5892112623c4c16d8e97047600942ed8268926324840f581e7020a07a40f58def047600942388930a98711c449e86911dc93766a6994c31bb13716a63892f07ce0fe4167857b03d20fbc2b581eb099a11c4012823b05e253446f7892129a637146ec54d3856a0ae47394def9bde0b7416c8e989bdf15ec2b9856b0af2379416d8deea9a307ac0f38104a98f24bc1f383f9059e15ec0f483ef0ad607ac0f38eb31b9a))) (q (q (ReplayFast.packedGroup 6 0x3c043f58da50af215ac28c85ff07ce095c1a68ed30e0e3c6c30e86bd0c6e1b8c35992468fd7366478084a71b62126c77a80571b4a3b8c0168f1725fe1fac3b38da11c1206f403d4da19e2e3f443858ed29b3336646d08db108ce36526d2c4a31b6212847808da185263aca6ccc7091e2d36563868ed29b2328840548a449b1b0fe41f381e503d6035406c8043059524de0f481eb126d3626038837f04c9361e0f281e71b0e2d2c58582211511361e6c38bc104362b426c3c227043a2a526c1c0090209318e10f8bbe9803286410d8a0095db164c20a8720942f3b1c13c8ea094073adc13c8e9891bb473c22848d580ea4692468c5930e41220e3d787d890ef37b413d8de4906338fc725827b1c751ac63588e8505263a4a358c27905023aba187c28f1d1100fe01380091b3a00fc6c3806d10ee0f9c1fc86b1059e0c3a358c877004e00fc6c3806f00da01ac2fc8d991b3a0fe41f792c51b6a0bc416d86b10c3a20c431b4877804e00fc6c3806d104f36646ce827b1b591ac66c68d991b5215cc1f783f50af236f41cb853f0a5a0dac6314007800e04d2187c0ab299d00fe013803f1b5201cc6c68d9d00ea366416c83ef01be0fe417780df03ce043c6c88207141500fe06f8d831b3a009c00483f903ca0fbc0878d91007e01c46cc82ef05b227e4a67827b04ee07bc6d68da12096362201fc48b0ae615e40f38d8d0a6e081c2948a16804f0c3c2518026806307940f3886310ce087443b40279b2a009c441830f007e00ec01e8031004e0a1c6e38dfb1c6e0f9c1fc830f007a0b240f78085004e00141f381e507de280c4fb86b1060e118c4fe403f80623654187802703d207ac0128291050e09ec01f808b0ba623440f3886703ca218c2e9821d11ba21da01fc031004e07ac0f480250522174c187800507f20f9c1f781e7021600fc27384e501120b2412b88d512a22bb4721845d104e086c1138229178d2bb62b5857908ce0d2c28b8c0115da1c2472a4aed83ce2bb4283821f121930063848e1092a3374c7658e4703de0d2c70048dd88fa0f9c1f7920f26d6095c13594ca91a311f471b8e3b1c86095c1e0826a807f17842e984e709b619b2018c30f11a200fc01848d19b2a009c441c2390476532a018cd951baa0c3c013800507f207a41f381e503d6254435294c91bda392c44188d5059239bc01882b51c0a234401d802491ab0fe40f481e507de07ac302803d04ae11f401288ed06060c3446a88dd05de471c1354031a99639bc313828300623b3c9438e2894070c3c01383f903d20f9c0f281eb1406218c184802513ee00f416448838d4a07a41f383ef03d607bc702803b004a174c600888301160c340e7845d10ed300601d86a50c7607a40f2856b0af202240ad815909b6145c370866892a336541878027000a25446d28d951e0a009c1fc83ef05ea37b416e8c009b4b53241874c019b2a3c146ea830f004e0fe41f38dd9234a09a46f68ef108fa133c01e82c91cde0ad460049519e0a3b7c1fc81e907de15ac2bc81eb1d260bc416d94cb04ee181401e82571d9e0094233834b1e0e147c702850b12a13656253830e9b0300f47764c338d5a18da488ce370506390a475c63b260900fe0f481eb08e200fc01248bd917a23ac10d8910926f08e401e8024925307940f388f7119e086c44c48318d5a3702187c92910620c3c6d680270ae615e413c828f126e3a4c767862d26821f92494c831061e36b401381e903d612a493b87e88f070a3c767430f861e009c00283f907ce17e43578783059224a431b8db503d607a493b83f907de188430f861d08fa3664178804705b636246de8da91b4a15cc2b585790a6a14642838527190524a60138929061e3604310861f18653606013892907f20c3c1f782f5093609a4619c2791b963a6474787f11bc924a600286af0bf20c3c0f583f907de079c082876105e11e0e187878312512a961f383ef08b91e0e26d8783186528f651e8aa514460bfc52d4aa585fa0c145164a3d943e2a9451e4c33804e0fe41f782f5147e377c6f74aa5861628d2494c0050d5e23962fc866d0bae18da3c1c4db24651d863108636861f24a400287611062009c6d6863b04f20a141478e931cde3b3c11d86270c0a3bb418780110bd11d86418802707f207a41f381eb059249dc47289291baa3b7c0148279051e24dc7498ecf1e16189c423826b250e37b41b18e2900a206c4295807b0ec61d8492287830a7a4cdc783938b1c0924de13c828f1d264c1c76749318d4a49aa494d2c500092396418800507ce0fe41648dad0c36181494d48b58152287a41ac5df0ce11fc604684cf0fe120c601381e903d620c441a8da524ee22a61438d94906b0a4c0134831804e001423c870d0e121c14149856b0af236846dc8dc11b7a180498186bd0e4a512c28c40ad8c764aca013c0ad1d5e009c3868ea2904f07940f38891112e087445447ed8a0e2392013c0ad1d5e37340f481e503d6009c41388311d821fb471089291c7e22d49a681cf1d0a37fc0f78835004a11cc47385291d5522d6056882703d207ac45a892f88e211cc25449299b9a02b47578027104e20c476087ed03d215cc0f594bd116b00940568eaf04763a1441ac23910651fb60d281e903ce07341c18d9d034600a429185331d56184402b87ed00f520c63828eae904f02b475788311d0a) (ReplayFast.packedGroup 6 0x4f1a276c03526fd078e23784ec8123078c0484dc5882236023f4c4150fd137060e594469b7b10949ce4db98b424ef26dac5ff04ad36c621f88509b5b10248f14da98e0a45f2360c41b03fd0d0e1a186c08ee7181c3b94da580964dca6d0c41d289d36762d3948c9b33012c9714d95887e526a6c3c5830b850af6a1e82bc9b031644a5f4c7f8b76172263ec59108a247f4a5f4c33840252bc06b4a8d88aa0804049925a946f10542c98789109e07cc9ef91d8942f108c0a786e106b5280e212940493cb0314a2a4951818e522a49bc41f03ca03148f48569040524c61d083d2922310840ff4007811a00bc00348fb860a4a9a454c735249521de94785c290670604221838c86df0bc417a809306dd20c620f93c506b11fae20493c08fd3164c0fa47838b4a08023bbc6670e5d1b0608c86c08ee701249ae476580ca045c0e4819e811f07a40f5808e8d4b180497b46578436088c500457380d6068a267c21d19f5131e02284a8891b032433443f582ce385a1cbc66101a90c3e11582251501077610f8a8681d703ac4f2812b13f503ae098812d13b9023e11c80430049017e004923280ab49043904031800a00a604780310d62017c163802700ea023c018805f058e009c0ee86b100da01c41fc857307de15e402a82931de238a46f680eb0052131c17a8f050a7e3c2c16e895081d73bc426780eb1e09015604780310d62017c163802700da01c47558de700aa133c75b80eb8c4e24c202fc0eb00be3aba075c2930fd100c60478031007e36746d682c7115100a631d808f07ea15e4358862703ba4a1c02a8293050a3bc46f68e291cde015c30282c7004e375400c800900520234959825706960d3470286c903524d2416a80eb0eee1d9403d4055811e07747108eab1d5e015414686111cc6123430282c70fee009c6e68767001200a403d8773035237fa0eec1dd052a0a4c75141dd8f063aba047c08f0bf21abc98e408f861e00c404782c7007e009c038807300d64b14501839703ba3aac13c8e8e872f379c13c8de483bb009c03583ef00e20fe417784cf072e37bc0ee4397821e28da187c031011e0b1c01f830f1c4209e470f86210cad0c3e32b83f507de18841cb8573011e17e416380270012095c018803f061e0d347e883990af2187c29f85d7015615ac28d86a50d5a20cc1e28831240a4cac6ca82791d561fac6ff483383a60f3a418c73b09ae19a2352c08f00620b1c01f86570c42285a187c6a5061e3a12352c27904fa3a8a32bc08f058e009c00480ab0bf2095c00c8031007e0fbc1fa865707221a9431b86ad142d1a961fc83ef00da099c96282f48caf08e42fc83f50af20d3436486570c6d0b1e02182c6811f00c423e8621011e19546e0408f806211f404786211d0619562fc8c32811f18842fc8285011d131e1fc83ef26924fec983447da99e3a14a668e62840f06240ea41758392022a018c8fb02ea0fe41f781e7098e00c4031806705de11f403e86551c463a8c6f48e89040e0b645054655806211f403e817507ea0fbc2638067071a018c47d83e708ba20c441981e7040e28441d08a0e88fb00c4034806700c623ec1f7817507ce11743528d87094e21dc23e8655099e3a6413f8f0488fb3b3c23e8ea29067379413b8de68d4b1a941f7803100c60fe4033928a858f181416382548063009c01c8db1004e00e46c081e903d600c4012823b094e20ca018c8fb07de05d41f3845d011200c2263c1e903d6019401380391b02129c419823b24ce00944888089098d2446239806503d215cc2bc81e70a6a066a47dc8fb1c76019c0ba8e3f004e360448848fb82ea390c13b8e3e9063387c13b8e208cab3a3c13b8eaa88fb0a4413d8e8882eb23ec63e81750caa08ec98381e903d60224043847d004a09ac1e180312539131e26392c08cab17e4309c6210ca905d60ba849f18fa05d42398937106505d663e94c918fa23ec0ba8089010e11f42fc81e503d631fc013417598fa23ec0e681cf034a20c425181751b02009a0bac57b0ae615ac2bc8d991c36378c7378a8d1bf6397c08882070a52184c0ba4d998af215ac28c85730a6e36a46cc8e931c3e3a3c6fe86110222081c29481749b33079c6d28d9904ea36847148507040e14a45f24c7d810223ee1fc83ef0ad615e447d8db500c6019c034806505de387c7108de11c4e09ec13782d91c52386c9628fd108ce38bc2528df71c62147c2678e250a1631f26dac027007236c6086808a9b030b1c6c048fb91f6002401c80269b5337b413a8de498ff18dc960866101a525462968c7e9067532c75788331d0921de43b8de691f723ec086807f004d1fae29481e503561fac4a88a8a91f7128c0b285730ad615e404584a7093a013c03180670a6e23ec28c8d951b52181412a82c71b623b7c70287eb1de136c6119861304f6379c6e68eab0e9637fa6d4c5790ad614642b981650a6e36646d087eb1b4b3bc413a8e6a9b4339a413a8ede9b33381413a8dfa9b2b15e42b585190ae6059429b8e8f1d1637f43f5c5290a0e06ac57540058fd636c424e8ef5094e3c0430881e903ce00143f092a326861c147168f1b0e1a01947698383039a0662002c7eb1b62129c7808da51dc6001473985f7006e07a40f2847f26fe13f4704803b02b6073c6ca47eb800a39cc1428eb2800b1fac004804300091fae3f5938b1b32)) (q (ReplayFast.packedGroup 6 0xb9e120833285c70b9c1ec82e2aa771e4442c87deaa7317ec31b85d90dc954de2ff82ccaa47548c90051e58f12213c8f2832d23b154d63108e6eaa6710342c6813103e554c62178450a43710542c98789109e486aa97c03b02b137fe21b8dfeaa5b1734372521b8fd2486c390552b82f20c8a9bdc11d0645012e025937aaa531e2c3e18330a7ff05cc2da837127fe082aa93c5fb0dc9549603180fea46b48d419a552390ae1d746e35521801a0054045551f8b264fa2a8ec2cf0596546e0219386aa33127429b54d9a9b21d0aa26d44d2111545e23b84710a2d5456021804106ad544e67795118dde35c2a87c43d115154360d181d285831014160550b8012056a744c4231d121cc2a84c2f505e201b495e55078026002406b550588461b842cf87308aeb167426685750a3d540ea6f803d06ad54062ec86369d5f54047578cd6aa03348c1d18afca9ff105c95c54fd8cde42a2a7dc27f1ed9350e3298d42a9f310bc22654f789de53d62419256a9e708f411d82f0a9e34bac38e4fa5a266432415d8fa4a96b03f4a5a54df86ae537c12a54efa5d60b0a957c717255d21063d98840a9db13bc2ce84830a2d53ae2eb866a832306440c58024a9d3539c03882ee9cc71c5473154e785ea0bbc313826aa4eb167493a54e5801203faa71ccef04b6323aa5ed4bd1b3945f68be8996a9c31af491286e2932f10142294995932a265c01254df86ae18241ad54dd88260b0497587229c1b0c64706479b853a1e6aa6dc58f0c9a1c8a744c3590c0a3a223d4c03b02b5157e16087a90f62157c3e884baa9b3168c32e8730a9af194439885a31a8d53563c682c0a9a706549de54d18b7a0862a67d1e108a553368f091d8a0a304ac82854cb8b7a065410c54c98c521bdaa63c43519dd1e6e33d879aa98b10fc90754c38516440a997d32f072153067af8f4b05163d8aa5fc5770ad2146298ed31d1e8241941409088a97b0d3ca3b54b98e862062a59d1fd08a152c63a19246a89f1634a27541f8b4e51dc1a78730a7ef507c86793f71ee1507ea0f8281051a42daa46c5090e1d52262c68407289f04ac0f9544d84ea4192991c2412645508e0c2942286830fcc1a082caa8970ee41de8ad688bf4b3422f54478e26107c71482cb0ad60d34398543f9eee443413990d8a83f3d3413a8f5ca82f176c2f08682959b0e9c1de8acca80b004c13253fb874e41ca98cc61d26321bda9efc28f052609e488953cb882a47929e3d2871cde08429e2cf6d1eee09ec7c44ef5882a3bd29dec31907193c0620a85931e010e5e1cb82c8a73b08540358216a71f107c0a880cb03f54e260459373007607ea9bfd0631f760b8483e53738072022a9b1cea51b460a446d74ea59b3e3a9414a8eb0a6c31b8c1ac535d80ca06629a8c25b074e440299bc3f30591495692a8f6ca65f18ac0368268a64704941ab5051882a47943c8941e8f0b1e14032808a9e773cec144827d20a13cee79e82711e754c7698e827f04fa3d0a98ed067052a3cf298cc5d10c6d4c1e33d8d58a60b0cfc1ff53038f8e1e1a97bd1191eda0a2486352e385164142969c065033d20c61268830a583019c9b1529d80ce09aa6f1c65b1bc54a6e0b383709c4f1684713528b8012099293bd46d24a20994038853aa4ab3d6c13a8f88a4a710bc1d18450a49b1d14841524b88121c7a919c6fd1cb9488e15184230cbe1cc41a682caa3e31d0c84151e7880e101459051e38782081a8d2c647058145f64419488a0970ee48394163a3ea058a78dc6e11bdd3c5e9d591308e5f19743974f138aca14da785c0450a3104de031806b03a504ce0c384930a75000e09b800302653c1e11f8e7e9e0b037c17a4f018e4248743f44ef5909e1e242c987e90e42027c32387a09de305fc9a84eed8c9e0a7415f4ee582f24fe2771d1cf04153b560f4831b23cd3a4e2c984151daa07ca07cc0f91d253b7e12d91069db709041ab4ed5a43a47623c6c7af0f193b4e12592c29d9f120ca544e4b842e024c7254ecb80e209a2760c7dd24f13ade09f815100493ace371835c9d5f0eec1d28acc9d5747f42294ea786ba369428e4ea3a39e0832750c43108662e8a74cd4ab04293a5e1f983e507f239ca749c0f700493a3e09d80249d17424c38690a69d130d641ad89c9808e09524e3c9c7139217a2742c64f186d3a0e2c7859316b939fe18d80249cf7107c8f3920b063a17a23cdd29708721e6a73bc2f11cde0bd2735c4551cd60802739d20b26c20ffa632c43118c939be036826a9cd7010406b4e698402115402092d29ccf47f41e94c65885e3192731c31d07fd1bee2e885cd0df538a620f8e289cab237494c4e4b842a085c03580fe9c8701142444e378d8617a2718c06704c938be151841f006247c41644e2d9cb647a2714c2cb06730ce41ff4e2782aa080a712c34b05992a362d08a8c89e313c428b4e238fba1142710d1d9024a1b2c28e4e1f8866083270dc42501a20b3a70bc7dd08a5383622183fe9c131ebca444e0582ca0752700c3bb08a136e62108db89bff05cc6fec5b5041537ee326944c9bef0a8c8e24def890614726f6c3b707a537a625d8de78fa21ec26f2c42108a9378e20f824d1bc30a8c1654ddf8cfe1a042f445118aea14426eec415279537664f294169bab0794a594dd3881252e26e8c4ef2905373611494b09b970ecca1f4dc7881a) (q (ReplayFast.packedGroup 6 0x36ab1ac54b161958cea5981f481d304ec07456318b6216b45f8562f8b622872b16d21d1035472e51b87e907e6472a422c433108958ae22383feac53004c00480d28f271e4c2e14e438c5a17a2265c4cb1c8519169338534855b0ab43225627880e4a42b12c4230e61588e1838a30ac430fac1f08358ac3f4a3c1e9561d8036003406b561b8236056ab05c2392c153b4e20f82cb1da60b3ab0cc5a70e614d8e1408e869d4b4d8c752561787e60c6473b5615882a30b2713c4211c4d195e2df865690c708a443156139e7e41e41409062a57f0c7495f4e0d83ce3832b08c65f2a094d8e9b1828f05263b427bdc4770bca176c37b85349d6f3adc22a4f719ef63dc2b07c4770bca176c37b853eac1b101c0fa560b847a0b2ab04c5850b0226d2074c4f701d1581e0c493bcac0b169c91880931865580e2fd85ff06b15806211941eabff473c4cb55fd946228fc17e8a5eabf710ec21e92508caf195c4ef822913e9195e32b821f13b957e62a28be58a962f92afbca1d2beb088c4f94341883e0d0263ec41118f94f7e2a2854b1ac13dee9ef8f7b04f60a447af4f7ba7be3d8c13b8f7a906b174441a55f3a98237aaaf8c26d0a6957be50489f51b8a284a18dc86f05fa21a2061c0c3004903a618d80e8abdb10cc22955eb8b0a161c2c18b60abd328241838a10a57f1b7495f55e78b0a160c532544da89a4152af2c903043e236a465c2250456232a747c4070812318e2a28b76969301047474a938f123712187c30f18c62d22187c22504562c220eec30f03ba0c3c5498229160d0c3e116830e83bb088c0ee55e3976e374a721c6031c85571e1cc8450976f0ee45db4b87970e571aa60c407080a10245924aeb8aa22baa3c9c79304153a8e2198ea295d715141a2c54b15d50ce61a28338a1bf437caf295e304ea0a34a6055e5a1be0a5413f94c0abc73d3c14090b8a1bf437caf1827105125302af1d11304e63dea86fd0df217a09f47a954ada95a27f411489e8ab87570c50855e187e60f941af4f719ee2440488182951eb93dc6af08f7104fe3dbaaf0c28104fa44c2aefc5452bbb152c68755db830614daaecc06b00da4ef2a49d493045608944fa55d78b0a160c5eb55d5a39a4a62ae9c42103ca39fe9058e7f07fd574616e82d920d5573e2d8880cab9b17642e686e2a6c308e411f9360952f15442a58a96a99f1024a67924aab97282c1808a108f07031c3c153618bce17549b055c98446229aa6ec29d0da2194ca6e55c7973a0bec5c555c58fd610248ff55c394120bf450555c18b6210ccadfc5c30f260832569c55115a52ede1d38bb6ab7716142c185811a7156e6add95b8ab7b159409155bb844608b45084ad38a962b4aadcc9df044a27a25c3c301060e2e1a50fc301060e287aadbc405081228baa17c653082650baadac5a11b7956ce00a800902c1082621c81e1041156c66e291fd132d56be2f285d30dd156b62198bf68f1b02a4328878c8f7f1efc19a55ab859e011c9f5514daa224532ad4c3c308c955be5ca821b1555234620a8789109e1fa4468809f2add55d636b9574ab4f2bf4a8fcbf704362dfa16fc6d32a3d08268e687c70f9a082416f836cab4b19cc6b2915cab1b4bbc9cb81fa8f2f10dc3cb522b8bf248aaabdc6090dc93596abd8d65198955ee369958c9ba316846e845738b42080207dc0fb0ae50e1e065814503f504761c3811c8dab1b54abd8ca0a9cb002ca7255a38016002407e55a184ae00542e8832281f7006c00a80fa9c6f47d471b857cab3f04ac65c559d86460ffa08ec11d0d8b1b1419153ff886e4ffa9d8c40d0b1a4ec2acdc1df03c22c42066c5a5028a0332accc40907364f3cacbd1e1254d3a662de8e98ab2b0a048864b7182522dc2ac9c5bd108556461218c52ab1f4e8c3dc92ef1b324e5c2ba558d8da232e2ac5c24320a51c76327871c85c30b84886557b889255eaac4c4030669561e3278daca537011c16440cd819a07f23e5c4090e411e5e3cb87cb2535561621b8ceeab070a7420583deab03163c3ef557f88364d5a38ec6d30e394a6e189839d25351c8e2078722aafb51dca57815e9d0b213c6fd43278f560f7c19382be9af3487c9a74d439a86351462a86511af1350e6a1864d1d09350e6a18c528eef109c3bb4e67875a399c6e3557b8daa0eec56254b5803a005ca5a5579884e0ffa909c40d242555de1d783d285af0b5c3e65575881a5544a995573803a005c07d55718036005407f404d890e01321b8c39d06e1173e2e786e49acb1b5c6b2556f8c8e0b32a94c40d025254a46e3556d80820562ab5d21b0fa955a636384f70645559e21386672a3a4812ab2c441244d558e22285dd0bc61a0ca7955618bba178c341555f8036003406a555d80360352aadc6d90b1604b49f455598e764f925b8c12d16e1555e2078dfaaaab54cc90e93ceaaa70eb4a598dc68eab1d5471154cba996323aaa8c1312469553e01c80d4aa9b0c7c1c8554b887e552620c8462aa47164ca915547885e33ba36ac3af076a2b5a367c41d0e59172e36786d50b95551630f85e8a9974c1c6bd42e78d960b9a6c0c44329951e36a19878d1b01550e21f88a8a427484c3ea932f875e11428f2c39b19dd1d5620a91e4825f0f9422e4127824e04bc3aa4833a93e06049978832aa830984177553f863e0ffaa9ec2a324120cce16580431b69) (ReplayFast.packedGroup 6 0x3c92284c3251c0e3c246d78dd70a1200ac3b8461188f61284308969d1da1184623d84a12d3e5a6a307cdbf0a4e36aa304c41523fe2bb22f6cef70a4e05da276cead0a4e3b0a23dc47b0bda13b430786091de5183eaa284a71b5513b62f684ed08f6184476e8ef308d217cc2ff87011fa25a3c7018efb20ae1f843078eff0d6618da307c60f0c3618743108ef91dfa3a4431c86b904661d22380c47b1d9a11ec1478eac8c2317b4aa28eb100f23a9413c87011d2917b62f686110efd05d603281748eff11ec3bf96850e2e1f923bfc7170efe1f9624e8db70c4a1a0c3558dc28eff5a3c23d96968c23184403c863109511846308870105264d8a308c63100f23a922f6c6310bda1844b498ea48c2311ec24e8eac8bdb184424e85ed0526369a380c5710aee18b4941807526820e043f245ed8c2213b42f6892b0efe0a4c6c2951b1b761c046df827b2486366a3bfc6311d49184623d829104f60a4c7668e911c1e36aa276c47b09da3bdc75686111de61dfc6d5829104f63b347488e0fa69a119cb4a477f8c223bcc1498eac8c233ab430287170e2a08e44f784a71b5609e474886210bd2136c44644ed847255142768f030c0a390c7588e9504f2182624e8dae89db08e42768e430c0a127430444ed89da3a1c140849d1b3d13b613d8293093a366a23dc47b091613b425446099b660a4c75a44ed8c1211ec2b485770a2e18447708f0909da1c2c76844ed8a0a17d424585710e2615dc7078e0709da1f843f392a30efe38cc29b8e2b0a524ccc3698d5e9c6700f41fd83e90ae20fc42b48e9f039a4dc474a810b021a4adc272821704025a847268523033a0efc41f46118aee15a428b803d07f60fc430896830e123ba475493431c665a7c74f8e8d1d393aa63f7924509da384c707870d1dad383e29e834b1c1e1814a5693969d3f019c9b8837f0216539c7184e8d84f63afa707c03d0696073c52cd52102bd18263048a5898031c4c39d453d808e404223dc5ff08f6139c31b84e50e261cec30e8f270bfe296423d84e70c6e1394389873b09b627bc30e8e0f18024aa429e8571091615dc29a8ee70d223b2223dce8d0e06300474686ed0bfe2964383930f0fde49147748ed708f63f442838e1288f700b4b36847b1c1e12cc4f74e8d98023a7c24587150ae215dc7548eeb105e09e47464e9f8aee15a42ff8a590a2e300424587170e2a15c411c8e9f0c3a20bc2f48f1f1d3a09e475f4f1f8a0a21ea74fc5ff18023b0c74f86370d663c9a74fc62104f23a7a773c5271ae9383e78c870302ed14f67738f151e4600b42f9930f0fde491429e84ed1e3e4e2c7074c01894e3002a56c3fb07d25a8a600c5ff2d1a30046dd86370c3a1c0c6df4c018bfe296638a8713271652fc37149ef8e2e1c4c35786688ee339340f781b50166000c3bf87708caf195c60089ee940352b44f78a59044e2802b51c10d059d5a861fd83e904a2095c30282ceaa8b08e42ff9544ad3f1c34b4ec7091dad390e38b871508e6390ab4dc70b1e111bfe3838f0c87171c54315838b0dfd4cee38a933aad331c54a6456978e123beab4acefb0e023bf2b47c7150e265a3ab49c7150e261c24b478ebead2301bc07f568f869a55eab46c6b31b85551638b871508e65512b45c3f10e26117439e4b518a6e1be241fc1dd107e2c46588822104362d42588cbc7044e2c42b44c5cd0de95a1e38687051db15a163868eccad0717c42f78ee8ad03135c9955659883a5962b2dc5952cb559fe2be8013096129ee326805494c759fc53d865314c559fe328864f14c959f620d81fa867f0cfc8c9567b8866100c189844d04121f4a172c431060a114c1ea82e4acf310cc2d892908f37039c3cd56778826193c02a56758b621614adf5673874a54c2b38c5bb087e0852b37c3d1072159b601685f308fd09262fb8248aa370d34a8d4f31838e06fc79852f7a5ee09f41388f5aacd709c488652b78c324ada495c4b5006624aab34c6150e9156460d78f34a0cb415483282731e81436e872850521b53e068de822b1d55330eac88cc29ef33de42828f80accf165428b566584860ec48645663883615ca69bcc470ca634dab30c5b927c5462e8c591aa9ecb59847aa8f7d04e23d92b30d661051209f485f5661a1c209cc88a565f851e0a2486844818b3a145a124c2490901542e00a950a88bf106422f565d81920b328c5c5052315118620b962108c1596e28b856d0b913a6621f8e98acb31cdc39656578b2a475299cd4bb0cd21c5c99c5301a7964c041055655883a1cdc23156538616265ab28c3c528b94f6618c83c127b1593e20c936aac9b1024185864f281a265ab25c30b089d59262c38a068e5f107439a872eac8f0e6c22756458b7e1d0a331c6630dbe1cc2b21c403265d59062df87430eed58fe20681f2a723099c13285cd272158ce1288253001217341354f1b829e3c6aa41c5a12905579620395e49dcb04f47724e838b0a3a0aa79c59518fd52462fd87609b9b10346e653f187f200c432383e7059d1d2e2e6949086df53cc1b742bd88160af2169c42527e1016e02d874a80d701ac169483788d220da02ac58500a9225e2039632912322444668229112d224610f8223112120c62fd8830ac7b10c42178c66ac77104c38f5639845a224aae4c2252b91585620881f4abcb1044b0a48cb91965792b1bc0130012))))) (q (q (q (ReplayFast.packedGroup 6 0x219e33d89aa85c33f1c170915a90c710f4913485f919a039c47047edaba24dfa124c0c50591035e3f689c7139e4a3c06b824910be218c4338587110220843c48dcd10e621b420881f3289e049474f887a9103271c4e7928f01ae0924431899290cf092406b928f138e273c433886390c6217a433c0d713b5092627380d711ea09244e389cf04524a3c46442499292271c4e787ed0b0e09249478867110220843c4841103e604946e14881938e264c4e74867896a154446147ed81ae23d2124c4db04910956208944e8493035c94789c7139e2204008801f01b617842e9866d0046056c238824904aa3f8c3f6909484ab17842e9866d04923f8c7cd88ad015224d2124c2490a9a24d432889b08493227432888be81af17842ed85d30032106c95580d71866169c889866d0e6256bc1249477069e48c495c810d238e499431b8f708493106c06b85a722263baa06bc0d709ce092206bd2ab251e271c4e78249083611cc0118011003e136406b8e6b2cfa158c0af91c71ef622e2124c9c70bc2174c33592ab0836176c00c801110ce48fc496873b27720924754915524ca449c12a826f21f5219e4e392cd10da271c4e792ab2c124a3c433890d1042213c2ed85d312ce1cec31b8942921b170c2a585b11219259e3b88413278226c2124c5d30bca1b8c2f0866b225e004412c89672362457487f824923553d567be90d121c20a3c7aa4f7da5a63df41429132a5a7597c1418f72a59b1cecabf52ab8b4236e42e992ab0bca1b94a8b52aba226168420d801f1cd616842e98c330bb648f40868f24a3c34954139828d2245444e91f888c909321248f08283050e09bc88951e1a3c209c4a6149ad8a9626b2947c88d09ce174c2ed80891e4948ee21f912f0bb603d417a91dd05e60f94943845ca43b232411488f4a40708a4a2751ff88364daa495c5f312553e361fd8f8ca3f7110c10a4f63850a09bc1438f62a173271c4e74f4fa172432413c8f4ea3c3440413a9130a32b0f0c908512fa82e4216273888c9d53105c7545073919208b44c55065a1b243cc13d90c6a03b4b34aa4451f88e211dc0a4851ea02308ac47a469781ea1a5a4e8c3e506fe0bba4b5c4332ca5259e4b3896a92872744a2f89429f1b11ec1654f3ba92e3712793c411057207d2792c637125d1e36208878c93b7276c25a88f49e4711ec1fd83e905953c7e0b287929e0710246fd4eff8b0e101cb3c4efd8b0a1024b3c486790ce088c42f4e859d0a1f5248ac31929bd23b648a821f11d9208e3fe88229df74a3c2284a9395262082484c5af0b62242277cd0ff22ba09bc89748b98aa2151445c4c338e6a50b432f872f0b4e10a400f84e718653bde255939e9de711cc2de81832946583a395c4270cbe1caa775c01f18650b5e18982d69dd30ebc36984090fbe4fa442c83d71c453b9e0118011084a0314ada815f03f5389e0638e269dc3167c39a865f28c93b76319916a9bc3197c6f04ddd853a0bfc6ee4ed7a3c237aa761c4290dc9080e2d280c704053ab621482029d530efc9b3451f8b42147a752c5a528e53a7e23884770dc2167c28f4e9d8da2391a748c313073e1bbc9ff4e8da1aa430c13c8f5688eb11d42388667019248ea724c3c508c9391e20491fa9c5716f4aed4e038112076a6e1c47108ee167c28c49678da2259a4c8c40924a522b6456812b01522272456c991025622b24b3c6d312cd36fe79d90649b57141c84249998b7214d249ed1750e1a4652496c9db125a2664329893c925b1934327892c938f139444649b58b7214da4d7c43f1f19269621e92aa9347593c93249958b76166c2e448bd888a526a448c8911179092615b8691127900de01b824892d726d436b896a920f0d5416647938b6210dc3c94881932215344564697888a085a2d4ce032795142eb168dc48a0720f434b44b5896a241c28589af110236ac20a859303da077c38c87110bc2176c2e98023003200442f2801f09b6139c4ca85a9134a271c33484ab1bf619344268857000a393c3ae91f5279616ac281880c920f1394483850b10f5241e6df8daa8a17370c2854575888a0852285c9cf096b164c4c984b5120e36ac23888210f12213c28593cb0fd247645768125013e1b2c323857509b621ea25acdab134620843c4884f0fd212d457649a38b26264e2e185ab0b6216b42d7847308ee24244d185511325381e2a888be920f164c4838dab08e220842858e07132136ae71587191b562234721c4e70e7538ce18192029327576c45749078b8616ac23984770b8615142a885b1132622b4aed89069c5736ac23885c50b8e392472391f49c43105c23149ad8a8a26b2707c54b1375381e3c4884f1c424f2a701d21d15d9142e3c4884f2796142c8ec4dc388e211dc2ca8dc30a32375e36581251d25370e23884772ccd36fe28285071d2536ae238909886f307bc0db800286e70de41b9463b8c7618fc17a4da78b9a175c3364d858d524aa21cac1cd25a5014e02983948fcb106c9dc477f8dc24f623b8c4130c9e161439047498e924074295909c8e9314a429390228e03119422e841d0e75186e30d9079051641ca30dc28705064222308c03708fd14262cc965888f711ec25084a3009614241a68ea48c1720848df450988f6012c6d282b10c22182c29e85690aee146cb4084a309424cac25984c509b2142438987090e76) (ReplayFast.packedGroup 6 0x4b446b4efba05e40a2779c875043a2182778c40d044e554a775ceeb073a0e6c4534eeb91420e8c4b14ee7856e3e62761c1e50e2610a49054ebb8da6275a75bc9230da6250275ac8a10da6230274fc923113204a44674e998b6216dc6ac4e979d2a416c15a907a9d2b0aec15c90529cff25a436b89b2906f1b444b2405d8476418c11c905304764a84007801704e63cfc9b8808b093e129480c81cf20ee41d402e85291fbe17dc41b437186260dc23bac6e10ee9298e383870322e928b65318a25145a19345174e7b85ea02b41774e7988f60fec7c682c90d460dba73acc5d18962c9c8288ab09ce7004c00480d49c7305cc1cf86ef086e476a46ec8dd0415386e3338e1a9c4b1c442c587509c3b424438290889c1f10c417e95b090a311144284e07888a03d41084ddf822e11526edc583044a10cc6ecc6531991373e2228b509b93473c94b4dc385fa4a9a6cdc41b0b364d1c6cd84549b6f085c9ce89789b3759c45488db099931024a068452899f0a8c2674caf85464964267c2ef2412133c1644c33824a1e249e54c07a39a46ea411c823096d2d462dd8851002208525a4c789109e4f2c8f7871e9643473494b4369880e0eeca59920286cb0da41b2910a86cf40f41b390309607021c04080249523024c0208010951b085c541c3e1040118462fb85070c21280e204830d2bd9001e9e580070fd1276e2dc935293ab05ec0c280c28997011426584890c0e1cc24e7c63d012e12c2008c0112351271e0088e98938b004475b49bf80223c1a4ddc0111cfd26c600895d2935b00445a44191802206424d5c0111de103e600880f89347004473d4993802239ca4c5c0111d2d25e60088a8c86df00441b740ad802202b24b8c0111405259e008942092bf00446ef4949802252aa0a6c0110299250e008925a926b0044a09493180223762035c01100d524be00892ba925b0044959491d80224a522f4c0110bd10096008802480a711acb34402d805a014a486c47b1c710e2e23d85230a4e14a4740838b1c39242638a85710aee20bcb4348f58ae215dcb4c8b5091df1c542b487130aee1b9433986070a3123b647688ef1816193460948ef8ca6193c65648ed995e30543288cc891cf17e446f48af88f622bc7328dcf05763ad2470c6212539237e356866a88ef11dcab78b20919b11ec143827b1cc1232623d82870526365a461c47b1cc922feac187d491730a1c1378e94915f11ec45c88af1ce922e615b82b51bb522be15c8dc8915b11ec6cd8d971b6e36cc16d8691056e301a44ec26f050a366a448c47b1d0e39941398d9e803311ec00c8e78911b3554644867b1ae9220638a861d0de921b608d91f907c2115242dc4ef0a2d1796008844105460c648f48ed503d64fc4a8a80252bb25502061c0110172030a0e0c011017e216a0d3c1a720363d040d48fe0834f070479781a71e69133e00886050159023e008808f004d0dd60ed837503a50c3e1878bd5099e2d7228fd6130a3e3d0c13c90668a3f0a4c13d8f3c88ef11dc5818229152111de10f8223150511ce1d5830707a511c6186893081af100ca0a4011938e273c2f2801108e211dc06b89db2906383a06bc473123a271c4e789090bca035c008847108ee147c2cf94830a3223d40a78587080e25c423ac3af08e9147e4e38e0f139d12d61d78efa88e742e425a851f002211cc23b85451c56239a28fc51f10d912d643681e70bca12d42a288810e26167c8fa85bd13892206008847308ee38ac4df487b880e59ca436c9c7139e004477989ac90cf110c0c083c11e3917964e380d7139e089448e80111de627142f2851f0a8226ea2f2d0b92022035a2e9c0f5293d147e6dc80110ba617940ff8ec30a3d178640c96110e850046008888c8bb703d4222925888eb21dc6f54395888a4eb2011c5bd0d2d00462728011003e139c4e7912f0bb6174c31b8023215e429c70386932105035e008898a80470044839401f89ce1d0a00ccebb050a36da008c01108ea223406b89c7225e4b3c43180f510da0e544484011938e273c2f0801108ea421443d88ed12be008c8978019003e041443383031f8921ee2f080d7083242144e389cf0bb6174c21f954b1b2a117439d8637135a370c0e7892e90bf19ec9ed45e188ea271c4e7921d072b035c44690850bc2174c062923f27c259f4334887b26ed008e23a89c7139e257c0118205043e088c07388af10be0046446908501ae17842e980108047008c48e8475138e273c440921c8047037c48e80d708324dac84285db0ba6008c21f89af23ba11741ca8f248023031491f93e10cd2004223ac47501ae271c4e7912f113a24242e1881f239a22b44368863123a22e44af87ed81be1fb245cc20d0872257a008c0d70ba600449bb82cd078a095a456c0d7111a421420c85e10ba622e4062923f246219a49ba88ac917323d444e891d08ea271c4e7889d1212170c4108789103e473446492991b9a25e48e3897088eb223406b89c7139e15fc2c285870b0636f446f847511dd22b606b888d210a17842e980c5247e43e4773967d0cd23892440c0d7111a42142f085d3247e4f84440489da10a275444685db0ba618dc91d895f0c660c0c83c48818cd210fc06b888d083211742e980c52cfa21ee29e82cc90e70efc93d486d81ae44bc2ed886d087a0a8c8ca8e7690db035c2ed80191345)) (q (ReplayFast.packedGroup 6 0x1bdc29c8565122f1724489c4e30e792416478821d136e112474d84e9122e16e42f185d5001e179c39e89132882172426f890b0dc64b2c33489050c9a462a75ec41f1cf9224e113821d112520de41b812d1d253aee09690049d5b08fc11c93309d37087443240298052582a0ccc23b047a066474ad56105e130ce36587d518660d724cdc59313a659344cd8e7c863752d418d4e7d847e08e41ac8dd706ad27062c98407047a08fc11c841f06b20d5c36581250e3e215c3ae93c30591266e20f89449283250463e899a936f23c44e089b69ccb08fc11c8e649383179c2ee86f513ae39f44e08227043a23149e689189cfb08ec11f823907320eec1d7838f118a39f44b649c18b2608f411c899d128a27043c4884f0fd22bb43ef809f0c8e3a544b649c1880e1f546f58451123210c44ae93af111126762038889133a1f546f58451123210c49d7895c933b1e246e284d7133926de2f385dd0dea23c4203823f047226dc4eb89c112ee3a6c2c9842f0dde21ec44b8609124a1f5436586d30f1225b49e5812506be107c4a282bb20bd3a6e1d28976936f23c410e8449138224644448543136e51fca794879910a4efc43c4e97a8fe510274ac41f05a13a1e1378287224139f61f08e6586ae053c9b04e358b0a0894467c409075e3b5c3ef48999132089c467488f9e7a223c11588ba9beb3a5c7cd8e951dce3e524bac85d045a21fa4b0c3132ab524ee2c2924a92530bf42264925a99a1142491c40729665222490c40708a21f543c488c5291226da48fc5b90a7124062d8858710ee114247bc433085e2402473d3cb11c70494b2b48cd847608f422283289173227c6e688d28f471614a67412d825a3cbc458412d825a238c4b243678b4e3ab21b2ceeb12c225d41d688a485f7104c53d41998332247c4a6830b12b106660cc8927060a24ea0ccc2fd05fe260a069c8b90f46034c21e843b087e0f842ee85d5002e00842f3823f04721bdc4a2891912ba0bec1b28199078a0d5c0a7928908ca4d8439a863686cb08ec1b283c5118a096c0b3903086cb23341b2836720690d961b583652201233689b8365207922e645c80d2919708ec11c90d92cd644e245cc43b12ed1e8e069843d087625b44a2897712ba08ec11c82fb04b6090c85b42dd8cea0b8416e82db1f851a9e14e87a281a7034c38989d701a61a9c2ea85e70e261b944a283e908c622e4369896c91731c4c2f182391cfa3afc15b8f1911ce0a1c78446a781a60fa422e88b9078a0efc06988c512ee25142ee85d50c6e08ec11e80170042232c17d888912ba0bbc17880f50d4e066448c81671c69232e2ee85d50c6e08ec49088909173034c1fac23b047206dc7588e6504ea3a1a0dbc23b0472233445c8e7081a7034c761800f003a005c11e823f083a0ffc01380db09b63d0a069c5d50bce06dc4658ebb07ea23dc20b841b0dca003c11c801d124a248c08680d2924b3cfc73f84a30a392486007801709ce022a47bc8cb047a005c11f83ff004e04347a143f59d7608f400b8021047e24841e291c7082e226449283ff03ce24a447b819907e9248675d88cb0baa08ec007823d002e179c11f8f6507fe009c7a186e5020e0bbc4908eb71d7a3a6c16c8df49ecb17542f3845b0dca3adc77c4f3f801e00840e781589df308ec11c8ef89d7708ec11c884908ca1acc75ac23904762124746c5dd0baa18da491c92305760ae486a49239f460adc7d548cb836e232c7468417124608ec11c8eb7287e0adc74fcf5b04f2431a746c463119708f411f88cb07fe08e411d847c9197116c20b823b0bce08e44249527047208ec19688490bba175431b84e7119539fe73f88378da620da0dbc031241606dc74648df8bc6175411d82391092237c7b24e8d882e25b475d89238baa179c372823b04720cb67468f3f221209cc7ba432981ea0bba0dbc4a70062482c20b841b124606dc22d8329065a3ad44a085d50476003c01085e70dca1b4c04481591d3e3df67fb8ffd04f6402a75ac0890baa179c372823b001e008411c81591efa3ad4121832b21a93df612181b9047608e47f58fe904f63fba450c23b04724192438c23b047243b488f826f228d0cb620b896c86530ca4434432ba1e209ec861432990e217542f382390dca090c46590fe836f06dc43883b306510ad68709133056a3eba0dbc1b7065311942f185d5047608e442488df21c244541379132836f08ec11c884908ca178c2ea85e711be549c044800f004205641958239036e2284194832d21ed0cae11c832b038a2282491c41712453dee7a7894b9ede09cc88049238bba175411d823d04724a8431b8f7b12463df482d90530d420bec178894a9efb248c11c823b2542003c11e80211efa09bc15a82fb20d23e5c4a586a106dd3df611c823b2542178c83d88e721053dee11c823b254217742ea823d0bce1b9431b8f7b0da63adc121905b20a61a8417d82f112b53dee11d823920da41fc137905c8657400c807832b1fe13d0e0078017003a0794069802691d308f411f84192c1600a41ff48cb910a1b4c43844c9919613244744f3f850a09bc7b44f2f9e5e228279ecf3d045a08a446d4f3d91d2089c4c04f2f8262223a792c1b9038606bc79443978832003c11e8239003a0e5cb0548e38252238a78ec24321f53c1e2f185d523821094334960a91af10cc48c412d8256) (ReplayFast.packedGroup 6 0x41c7b642dd8832235c246888881a3251411e823f11a222e420c960b0c8e00c4068865f05b71a144cd42d985ba3f5c16c912c81a31064b05823d04720b2447880c501a2178c2ea866912ba08ec16d843f2ae623f435187ed126523f683882d91f8123c620c960b0c8e08f411c82c9013e275c78088f0917323444a2823d047222e4b0582cd238a109c212809f12da23f44b4898491fb25b404f830111e225944ad48b991a225144c388b907c2241411e82390592027c323865f131e08f411c824911e23c04180895a9173191c018823d047e08e44cd898f049223c4096830112b625547808aed013e215c164875d083e25b445c8e350a8a23f4a4d895293371c4cabc4905860224124c7c30110dd25061cc8e2285b7191c018920b047638f472e82db0d463942468c8d11282261a4b4c8db12cb164ca9d87e89283251411d886311323c8c4a0956111323c8c11d8863072e1a8c3f249418e2610644a0848c92b308ec43183972ac125063518e5c91a32514444823d04720924468840711e123464668919047208f4124830d047225044e988f11bd6227c3ea88d113ad09262128248928308ec11c83a104ee0a0c1d589771cc2397c8f4896c891b178c2ea823d04720b24246960a910b1fb444249339f7a0b6c7dc49258b22225a490c305121719ec8ad48a78c6e228611d88a1114e443413a914e914f09bc14391228d0b0f8446b88890bc617542f38eb50d0a169c9f087830cda1cc4a0f86e903fe0f42342ce8d0d0a229c11d823911ff4fdc0448888914f3ad446b85dd0baa08ec11c8637079e4a842218892911f223c79e88a68d0b3ad446b88890bba175431b8921119a110c34283cf121623fa490c239047617742ea86372542248475a88d7124a0f04449c987112623c2492c8d70bba175431b888904720f3c492827904de09ec0448f52924b08e411d890b217a0a4c0448f4a921708ec48549219d6a235c44485dd0baa08ec31b83c907a2110434288ff121702247b146858bc61774342823904de09ec877898705b62416186895891ff178c2ee8685047608e486090bd130e1a4c180895891ef08ec11c88e79e9e09bc1428f5e91af17742ea823b0472235c31b88e711d3116442448e78e26238e47480d291af107423189d32792178c2ee8685087608ec4ae897704b644b433d89a691830e6c18995889163197cb0548a58b5e4a4244fc4271bc1226621e88e8910b3ee47de82db1f7520de2038f8089830d3c1e5442b877231f21bec86510fe089443a4365874a587c6c3431b880e16440f94199ac1619541fa4195882a08ac1d08450825b13044db88f106fa275c442812d085622640ca899d128906560ca83bb074a22920cac449047608e41b288931cfa0f849de819518660c6c0cc442b8baa003c01085e70472056c75943658886534a096c88513ae0df426089b711e211242ea800f0042179c3728159085620dcb2b83651cfe04b47088e131d26482c2218892910b275c26089b711e211242ea800f0042179c442889f0dca05641b296571cfe04b474994a31125227e4eb837d098226dc478841f26c23af444cc449044e3a5c42e488593ae0df426089b711e2270441bc5d5001e00842f386e502b2595c73f8eba86fb0e6426089b711e211242ea800f0042179c1be82271126528c46088a510ba164c2178023113e3a5c1e5815b0dc622c475686d111320bf4723437d93ae13044db88f10baa003c01085e7106e23c44db84c113ae22141be85b911c613bc29c8195885e235c0ca897691c70e6426088f10baa003c01085e702b61b8c756899d1ce922161cc840708a224943ea86cb0f124f2c0929657124121e636588e286fb13044db88f10bba179c1be889329461bda1bec4e313ae13044db88f10baa003c01085e706fa20de37281592cae20da1bec399089217742f3873d0dee0df42ee85d50c6e003c11e8017003a274c4ce8633128a3c44787841f137513064db88f10bba179c48284c111ce0f0443c859509de053c28c86f7092e276a43cc9b7098223c448288e7078223dc1cc84070baa179c37188851366164c22887d50f12213c0f981251d5a24cc285898f09be21e2442c5d50bce1b8c4db84c111e2241447383c111ee0e64203858d08a21f543c481f3024a3ab447f894109be221247fc8f1136e241426088e707320f04ae288f7885a526c47b48e7873217542f386e511ce39fc20388ff1366249421684332936242a47fc40711fe25a4a9995750f120f5c8bb48ff880e2494aaa842d0866526c47f48e78b72165442d96570396182624b93e2898317542f3899b0dca24144db88f11ca6239c4eb860909823a4c092965712ca55544b64965875e2592260c8f1136e24144cd88e713ae17542f386e50b72003c11c801d1cfe1654277885b2cae04949e5879110b22bb432383071d6e0b34b0583e707d2130427280d48c13164c203823908a2249430488970faa0ae44688eb691cf275c4738e53885a10cca4d891891cf164c2ea85e70dca101c22994cf0faa39fc3c488e69337275c4cd823b136e39941f09607293623dc48288f1047230ca4cdc99b136e39941f0949b083e0c6e274831a9867164c20384531866533a4cdc8f1120a39941f0823b136e581ca4d88f71336275a728c23d047e394472983fe920b26dc2dc84490bba179c48293cd0306))) (q (q (ReplayFast.packedGroup 6 0x26c495087830402110404f88c5129908fe0688199004208fc342873c847f0fd4068802903320df41e88359047a08fc70682390476034a11fc0d1005206641e8837b0bc61754210841f084604b4335892713062614327823e86fb08e411d802907ea03440cc83d125420d6406881990052003c11e8017003a223c45d844313610dee068819906f50d66068819900520f3a11fc23b047221c486882752209034e44992a081a308ec11c8347109100a601483b91112034404487e2805308ec11c80d1109200842f185d5072e21d411f80d31302582c06480290d5a19a211fc86f10ea08ec11c80d1109200842ee85d50bce08fc1ab8359029e1b8c1be863690eb0e5c11d823901a2212401085dd0baa0f841f488e310ea107c21189270c6e022446f84d912f521d61f083e911c621be4b1839701a202241d987e2872f0e5c43a823b04720344424802101a610644a286ad2c150e5e11d823901a221242ee85d510de21d41cb863690df034c43a40d181a20d1e1a38020894b2614368897c81a308ec11c84a501a223fa252c987033300842ee80d30832066425246f5847608e486a910904ea452a252c02108b2238a1bec735130d0d1e3598e8c85c307ec0fe83e10ac60852010c0210bba1754453402185c20df406989870dea0b841be800f002e008404583471196073c25240218dea0b841be80d3001e008404480d1119612941e88819069e36740ad40d1860e034237ac23b047250fc11d86f504de21a61428f6c8deb08ec11c8e9e891b09e47ad434781a621d4183886885c30d1c06984192c160ac44c0823b001e005c11c80d11142232ca1f84a5039e022c246810710de1a84170449f84ee0a0c7a54347868e0dee0688307130d0d1e11d823d0472129437a88cb11b60f441e783471d8e3b24450943f06ee0cec24f837b0a751bd625285dd0bce232c46d83d1069e3be437a870322bd236e252823b0472073ca1f46718a4e4512308c5e30baa003c00e867101b6236c493897b1f5112967ff823b047250fc46588a1221a436400b8021094a127c89e91450c22018430c87e125464d0c24792fb207e148c8af81cd262521963a2915490bb21d442e822110c923164628221123122ee45d89028d0b1a1476149bf8dde01424dbc73d29e5260611e8239264e034a19bc243066d243e0738fc09177260445d890e92f72614329897a9177240cae48221117526ce2108782934f193c4d342db8cf6039c16d8860934f16148e9499d84424a624c7c3ab18f92606ae496389207240cae489809317146c2444977a5ee446487382731f05236e49388db015225ea4a6c94d124e26144bd829d0826194c976881a92eb478492a90c7050243ca4a5c3b91d3924ae1d78e4691ef16146644847888a266a3f1c23b04723d3c47b894a8ec73694023851c8e9f420c7a4827920e1191694186448d4b168c3984467849626fa046c059011a1d3a028c051214a4204149828705223d1c82f909108ce42c402887092149184e39286a48377177c336405192ea01448378279210101460dd84a71e8e25dc84b898b1fca00d484086131f7e01443f184a7133a3d1a309c1bb094e3d1c4bb909713163f9401a8e5900da211c24d90ad213a015c03d8763248a415c858861302ee0a14495905f1f3a010c49946138bf6184a0ddc4a71e8e262c7f281bb035242443b490229317263c7e8905f131625d24cec99d0d6642d24cec977212e524497f90b0931f129c7a39091051e42024c5c285210125de840897709463d1a4bbc4a1052642924bac4a71e8d25b6214961892d30f0c37c4965842608442b18a8292bb0d349c3419f801a00240cf495b83d224d49f8465b88820a8c17792590e2a1c5c791892d0cb6487a4acc44105460bbc1308713084e256449a81e92a7d2566213871308820a8c9f8927d195d255640f85c292a7101c11287d30faa47343c491bb035607ca45cc2fd11710b4e4f282d2928b00a4783479b85fe1e6a2aac2ff0aa914462b68510926711ec9be49058d4248aa0bac03b02e923f6113948890e710ec439485b8b2a216a3bfc4230efd23c62fc89ee8cc7168c33144c987da1322261c4c3139d23a623d8e6091af11ec73648d388f6365a468c47b1ce1233623d8e80864f102c19341638e26058a45cc43122f922c621089c490ff0facb0b4861844a570238ec40b0e3920c61138e668d930c2cac3455588263bb2288c5790a2113ce2fc8830867311ec19c44c987f6262a190c3210d910b76279851885b710c42aa855709aa4ea440583d51c2d06de590881e81ab109c33393d081a32514068802986fa00a2068c1b701a2251416e80d50832109416d84c910ea2184096822b10fd22664ba887481ab035411e82390592031444440d5ac16198411e82390592003c00e80d510de0b6c264c8cd05b21322437c00f004225749dc843d1cf2226216ec1b701a2251478388b1091a0b744378f0712b10b7616e82da91633c1c11d823d07c2106474a82da85bb558c16e42db91a62534115812d12a900a6213802905b506de18081b712890df621388b0836f06dc4c342dd86fa3bcc096890285b708f411f82da85b304b44c341b78832582c323803105ba0b64356823b047a08fc11c81b711d20ffa16cc239047a1064b0582c905ba2224231843b12ee08ec11c825b1142431c350828505b2) (ReplayFast.packedGroup 6 0x3e2462c6d90b165062455d3a529491d6e2db867b01ce4a5c3ad93da8f2f1e5c94c46cf8b0a1b3a445c30508624a4216dc30505b514363c4884f0a19200e21c80e72ce91dae3e9884d08a21d8e385893a8d9f490440d451588660bf4aff88aa8a1b0f6c20a8593279607d46fd8111005e1daa128c25127461d8a25cc5930f0e21347938aec88df0a8c70d446dab1a414a235c7390fc911a65498d8687b70f6c48e84b9130e11ac2368551118e15144e189a91006037ca4e43db92360f6c4c385b1123a12e42c381df13b21c4446288210b850f6e4c2888b1032167c47c89870b62247425c896f07b60494767899f08d251949238989084e0ebc4a3843318f911a648e89870c8e14321edc4b9103225bc206859f123a261c2c381df08d211bc23681f30f0e1e2440687d507b63bbc70a932f0a2a1b3c4c4488b91f226144d689870b621544277859f123a12e44c38587118e170c410878903ea07cc04f81251d9e146c28c899f0e4a12146e2888b128e380c4ae82cc935b167c4c384b9081a1544463877512dd26164d6898691f323e44c34935883a4daa48ec4b9130e08ac4c4891d0972261c114843f118e526c47c491d8972261c10f891a91e70494b1f48b7877e53fa459c407043a05cc2da88dc9157087494b48a38c7a491a44dcde72865225609483b523e512e649a84b9139921ae21f85bd150626ba10cc5bd01a60862411d1f7118112e625c88f2901f100cb3947f98c3a17062b08636897312e44d645618bf617e44b6450d88d211b42c188231b0d12f60ff83e1293512e625c84bc82830504a3b44bd897a50ac4ec44bd8aa2231a25cc46908da161425c850d0b4236e42a888a30ac215143ef932108aa22dc42a809f084a3b3c3fe889b097a22aa2b0c50d1b721614388846f08da228c2a287df116e21340a0889503c2573a286c551116512e62b084b9123a26b225cc5c10b0a1c44234846f08da2614286880d0ff212e2286c98503c221ac4d644b98972027ca459455137225bc4a38425287611a423786d9279e203c28645618ac226b62a589b88ac31b044c481ff080205242c2871108de11b44d681e10b6210cc2b0880d02ca1f4cae381d4935b07fc1f088f92936246a47cc545138521ae92f81ff291621ac4d688f8960707fca4589ad87c60f8405f80b5138d031e75280c70b4a033409c89ac85c3051c07494550382061c03e81d282a70b84a4e8145027227120a0c5bd09de05040a98ad11baa034c00b849312312b462de84ef0b4207941098217151a034c1f8933e930b194c4c248b38a9622ca560c42527b90b860c1949b293a0b841f583e101e21154ade81c093af16f44e2821313ae2a32548c5bd135e10fc91894771507175410a49ef8b4e13bc37081550a35275e05a80d293ab206c17e959693a713dc0c6813f236d273e0bd81850381271e77289c5047208424b2c9c512c926b610083e1138a0844546817f135a08e24e2c0f101da005a4e0c44501f20842450c9bf088616841088217031615bc0e088a1136126fe0789498897b194c25e49b180d64c824d6c56f11410dee20d843f06f526ae21485a709960d9c02487730912180c4b64987926a27324c2c46908da163ca05881a9307166439b85c890f3213c3c493cb10f247624c0c5b91085121e0688017090e14624bec6e124090e5e212878f0176115406583968e67166439985c892f70c1420489798cf61d324b8c3a31247089c4914967890a52a24b1c6f9137d257e1d295c48ac30784237846d0ac21e74105495b881237aa4acc3bb2b8925462c7864d1991253636894ce929302240e94945824a076a4a1c08903ad24d6272888a924f1934576491d91e6267c4a8888a923316f49f14903882e4ad247fc0f90431238e2a88ad091bf0c341e948dba2e23e2413e912291970c1477f43719b8e4c0c1b848c588da11bc3a848bb882a0152458c425018a48221d4c3a507520e7c56048a78b321cc2450c1c1245e027244cc1390381056e020955d02b5224e202964a911f152c5f548898302527c0e880ed01e2034243aceab03e921b60f2886d0af921c6330923890df10a4b02485d86163bfa424cf7704fa44323f1c279050a431237ac52b0a4e4102342c1c31efd15ce00b815902be02ec2b9466b808e36d2308c425040117a61f5920c8bcf03d417945038a0621522f2d0410a4e410a2f1c10726e5003e00789588bbb003c4ad45d5801e2a42252c00f16050fd600789d4872f003c6e7437d801e2d421bdc00f1b6d0d660078d9a868f003c2f241c1801e0702061c00f01850046007801085b3003c4e3423f801e22c211ec00f1c6d08ee00789ac8323003c0c84239801e26aa07cc00f01f1058e00781628333003c4bc414d801e259a096c00f12bd034e007894881a3003c0a6406b801e250a02ec00f126900a60078970804b003c0354021801e247200ec00f0bd1005e012800f803a08e400b823d001e08ec010802901a206641ac836306f6034c04593f711223a341e8805d10ba22642218733136204b406840d3868e034a096c19905b1034e1bd80d1033200a4010837d07a208fc39980d326b21084988841f0dea04b43088def0949034e068802903320f4411c823b07ea0d6411e8e0d01a60fd4068802903320df41e88359047a3834010823f0e66005c007823906f608ec00e82490b36)) (q (ReplayFast.packedGroup 6 0x24ca030c1d70b7e243cb22400380c2000c0eb84999cea0da60a794f680c3000c0eb85bf00b6018439f96111de501860eb80032c8a016e259832501fe0ac4779854b29da120c76b94f680073cf4b2481d7064a03fc2918369034a3b0424c8e7509fa13bc0a78fe723c658f4a36907104663d7c84f8e2b0c324adc03081010fde1fdc7e0877b0ece000c1dc9093112e00bc02d807b204a07347a4449981fe3b041b48f3d2c92075c73a84ef029e206497a8a4d1e1e14ec0e9849929512936b17816503122932760c9e903ae16fc487c90f1ce929362e18a4d1052286c50595cb1d81243eb08873e86d303fc1b48f192946040450e8a6f121e28fa78cc3cf21260edc78c436983ae0da44f496111f290da679e80ff140e27cc53a8a3f08620da27cac5bf0e7d3e2638290a69ebf18a499484970a393b5e1aa9099006e41826e6c55115c12d962178bbc94ab16fc9264a43869a0b32508cd3b02562b824f4c5bf09d5134e2a58b6483af3cf407f964903ae290c4fe8a55081a152c52b84ef237e207c41091cd0f121fec427963f1b9a07d409289e9013e53dc52984ab24022974213859f0a3652a423c84b70c8e491c2698a1124123d7a269c59f084e16fc0f381830e863aec76b41d781fe292c20181d709a620a43ee83af1bd62872269cf3d2c923ebc53741d7949629bc73a84ef1e7a03fc2df81e70b7a3e8c2698713084e167c2be8f971f52208441487890fba46f46e6880f1f1204947ca80990a3652a40c18e2b25ea12c436d84990c520a9c37b837703ad3ea62d796491f55134e7d18a4b14de39d42778f3d2c9203fc7d7881f104220a492487890fba46f46e6880f1f1204947ca80df29ee38ac24584d31f522992269c5af0956134a7d7c5af1f5703fc2e14fa99bae299a7d1cf3d140d228e2a589fe82c7228c0b14f9d8b0a2e127cdc54b16e53e5e3bb84d90e85375ea768dd729ed3e56a5189e69f1336045284f818b0a161c5aa48478546211a7bfc04325853dd61e583a921253d96204840717092a6e53a8a071496555453f4a4d8b62170c3c9881f180e2932523c407111502f654d80bd002d03ae07589ff13da04a45234f05909e3c127afca35252e29527adc2a7059d3d3e21996429e9716bc9ed4f47859e0b34023892e9e8716c4adf46598cb22b2e892896c957f026425843a9957e0ea45654c938a9631b255fc3a9157d063e0cb818f002d2afe1dd83af157d2b2e56583b519253cfe9748ca50da2327a79ece75084a15440ff89f29e5f0ee418083d293bf15444ef4f27864617641354f198742279a788c5af14dd3c3e2b293829e0f297c53f87eb14e93c1650a8a110fd6286a780c54b14293bfe2e6861d091212a277cc55113d93bce4f9854d14e92a6e54d80169ddf16142c08a729ddb012c2544a839506236a775c47b260923fe22288fe9dcf41140d88f8299cb339465b4ee580964e1c28b4ed78e2616f4277959312321b6c2be86290dee00846c084af2d212a6e4978a9a9d9f159c04e4ec980760d9a00dc01b09ee4e82763c54b1a753b0e05d8e9a9d7f20a43ee96429d37061c74d42478176091a75ec54b1a053aee32f92089d6f15445744eb58a96154457844b5880612d42e14ae38aa2152c5714eb3863e266a756c4250aca13dc30884550196057a755c4b10bbe175c37b4e7d9b3a25b432f874299cb33946a889611ab903e62de8445042e08540c680f89787152c5e140ff81fe087c73e8a069d3f4be489a44ff895613fc25b4e61a32a514421e838705460794a3b9231133604e473040ff81fe287274dc17d002d39f607f95f71cfa1b0473a4e97925e0ffa749c017094a520273ec0ff14be089450e4e67892614da07fc5bd1cce109407f84450546085c10a80f701a6032c94d81fa95270b2416685f9273503fe7338e7d0b7a10fc10a818d135e365407f8e93152503fe21f939d084a03fc725800b0ae659f274ac67b15d13a4e2de843f042a06349ce81e7271e24bc725923d2cfa15a419d4e7d9cfa3a3652f822d13e53a06189839b27d125861ce89609cff01bc00b4d158a96345273ece67097a39d62a58a749ccf399c738ca5f1cdb08ac503486990d2431a733cd951ccb281c11489f283770d0c8c9896d0ba206ea730c36f1cbf48848c94e59802a00240af41a98352401a52cc03b14b139565758d70926724cc1794c438a96310a43ac40710e9394e2c085831a65091e0658016848b091412387529ca31e6c6824e37a97619b2711c6c3023e13ea70dc3a3112d385e41487dd2aed385633286590039384691083229bdf0c4c1cf95749bcf3c141064de1887a373e39d924e99d754446754db7881a07d26cdc0650345365e73992bc99934e64a8e4caf87c2392a619c3a511f52d4666086d91ac10e1e2128386904b205c97588248ea71d4c40a4b218f12472a549c43f21f12a0e14a94fa93b319343278c34939b0514065967c9173194445c49c3885e33b24dcc71524f926b6023825687b7048c00b43978b360e5a046c3db0119001e1ed80068b970f6c2e5412787b6049a3a3c3db0e8d20561ed88148ea70f6c3a949a9a39a4a5c69549a78942145a4cfc5931b8d26262188c88930f1be44c2d51100a125be20989a692bb103c53d49478b5e3552495c58716ed24761d18e5492371b4c49548f9a8c6099403891dc918f1114428821502f2) (q (ReplayFast.packedGroup 6 0x194c47b415182a209ec0f187570aa22ba421885830b5e2c0420487e88d9b2a1455d8927157114e61cc8b2083c737343668539147e1b3429c81e304f6054475b85830b5e170c41487dd1462203621889328a7316fc29c46cd84f605443668c7b101a2d8c69884070b0e10c42d7929105fa30ea406cb6315c210c42c38ef11d6e101c2c385af0b86222c4108789237a32c46a5961114211b3613d81510d9a160c4068c810b5e170c410878916623714604480d901a2db47078c40901b10c42c185af0b8620a43ee880d10da2c9c499c2fd132d21b6218886c901b2ac47078a8e8d9b3adc2c1827b02a216bc2e188210f121b344068abd0cbe2cc421387130b7a079cb0688fd013e0b3c15282a709623d5c643480d8b0616bc2a8880c90db101c700480d88622a3c20387e986024a42366c6cd0eaf154455e46cd8b0616bc2a88a8f148e2bfa340c4072a61078e9f080028227194434040a78e22077c25585af0b06152c2e1881f104220343c4884f0fd24f2c3ef91d9014e044c09a86cd0eae078a3a6d269279d1bf62028dc282a309ec112822d154209ec11686fd0b7e528c3a6893301a60ea41e5873f02a2274c43641518b7a13bc0a88dd501e204244d849d38ce645fc36986d1158524ce07f89e313ce27844f589f110e30e942d0486d8ce616fc5638aef0dae45fc27387448e9b16fc4f985398a72130a37ec27b0d3708b41158a8e8b4310244ea42ad88260bfc3a641518b4216f456880bf1519034e2de89d302a202fc05a89c501a6084a0a8c5bd13a605444b280d3138a0ab20a8c42102a207ea340c2ff0d35130e2de8713285a169c91894af098621b44eb45398b7a079439f86fd0b4e10a49189477295e275c09f92c710da006c2618aca89d7316c3268c5c855b085c1f68ecf1519096625782ac829b0964023804306cd00e601c8ec881ff000c7b093e500063d842758f6901fe365443882a3087a1aaca8440ff80063d847b4945109d61cd421e82a3083203fc7608681078606248ff89b912660534791853905960ffc4d2957b070a012c54d84ef27091a0600184eb1ec23b047b48d9528a210f415184190d024ab4ad18e7907fe0c8c341c5d10bb20a8c7988e768d03000c7b084eb1ed23b04a28843d0546106496786810d461a0c91c82cb00861986ad094e689d7000c7b084eb232a13ac7b080030b7e3cf40018f6109d651446ca85bf0e76398433095a31b2e1e02330c43d08324b3c4d2921f244202b42678d8d1efd13ae0018f610b7e13aca7f83bf1dae19844f444eb9ec20a8c2df873b2ace13aa7bfc43d0546106491c8f232abe5672760c0311d824fc276bc0031ec210f420c8ed713d13d860018f691cea03fc6ca962f0d8259247b085c29ef328fc50e8f6d81ce29ba590c84f16410866a3182189d2f473474b8a3e90931b4453a427784ee44e488c82791f0509de424828f04ed3da62a889f29ddb23549a4837f0a7525d677689749ec328fc40f91cd1d2f29bc94b8a1c96434f9c59042199b02501410c46c58d8a3a5a7afd2512be13d6e33d8f4a85270a4c13c91228d431a846cf41a9835241127abc4ef0b3e15f2487c90f0a75378e6f186369ea310ec4dc4f478832407279ed4510546559c39d4f3184ae1a8c16546618cc248e4151843d2a12033c20c82cb0e76487ca2382569267098c4994f19801a3c9a29cc2a3083214e2341c43d0546106495783ff0d061a8c7914ed78546079c07c80cf1c560f32330c66125a13b063238d8c9d5b1b5c5f44e5d81a2076a715c339059138462fc95369bc7124430e853a87e70fcc091892e9a2715942b185368d0f4b7c3434a83887e3654a518a4d879a11724d1c5d1244908666c0928b043124ce3798392921f13d437b48db8c524ca2464c2a5013921fe2cf84ef2952145c08b87251e8d1a1e7ad86868de31544550432189ea0c82334c2cf0c0a19a2190c6f1064114e691c8f7f05950cce19982ce89030ffc24086c50a711fc60ed877309511fbe3f787f110fe09c47b085051ed121fe7ab85051ea11fc6144827d2186141485d47efa1b61fbc1398f788fdf445c282910e8f4351343d0827f25c51e8682c827120cd0a0646d8a831f060a0488c46b59e621ad47c14781854610649f692388eeb17349ad45798af2120236ec1e90f011ad60de90068d4323246d7467f887a106496789a50cfe488490f92af125919fe21e82a329ce4b3c00a8e1084ef09dc7b64605859e1814164463589de3ab2240c5772ad20ffa1adc017048e027218ed2290e450bae240835524ad09ee2a88ada8007000c52f41d78a96344a0dbc0e71e8504b62a58d1680c306dc8df405b8b3e1dd2001c00303ae1264030800300b6075a001c1d7000603fc0308e5d1cb647a479e89e9025a3c6413d8e73117a365c179938d0c5618d47c4805084f739d40eb80ff0006018472e8e5b23d227a479e841f1e32053c09686b50cbe191cb248df31f3e092c07c827b08660bac0a6887f0dba0d6c1cc8dd314fd0bae85790830922427c3f8886084f7286c5b295e2825b018407f800313d2420c0eb8de31cba396c33f868113460bac838812d0d4209ec853412d93d2000c07f80611cba19fc0eb8e5b1bc61a044d1842d025a0c7479e841f23d259243d0809f1e3239d40a786dd06b60e6444b8a068d6b0a8c20f87a105963b4c35a8e730496) (ReplayFast.packedGroup 6 0x2a46184958a935f090c15f47cb8006373219bd25900ba109c91084ce849f194418587ca8327587c8df400380063da2053c3b508160cda001c0030b7a1a5c053418d8c4e53440c68193084e4884127483b80ba2ab23e5c4052b620f6454f40038de2000cafb89af0f96154469893e12462027c5588aff0ca220ec3fd8a9090772bfc9f08ab11076521a6f6cda70ca934c66f68002935f000c1128551135e2b6a4f4d29d021d26be053843d0f96000c2a885bf1b9e34c243fc309048643423e5c0032bee000c112855115b6029c00185511a6221fc75a4003800627a44d780030b6215442c180a715b62bfc6c38861104220a406f884f0fba1f2c4b58b011562003c2388ace935f000c2a889f30b622bfc6c388210f121fec4d78ab10d9e37143288b01151e48c404f8a91a94a2ba24d7c0a70b622bfc6c38821109e1e2440f92490b0616fc4d78a8f124e2c045488acf086e3d0c06f92cf2442269496786270546106421e84cf1c2a027c6db8ac9288e53fa548c7130546106421e800f01be03cc57485dd095613541ff8f510cea0c7c5488862800738a42d885511c5e2b6c6c380031c5620a2717ce290b62154456d8d87160220a42048e2b8fba0ee46f54e299ed2029c2a8950f0b62361c5808821109e206c55884191152486c5474e0188824ad26e1c5830d9933962d78be08c0b109415180c50c090926151824898134cb433682ab05e12af607780f3002d24de22081e5084a0a8c06288b11372181473d4351926e0d441244ab9818a2ab2548c263049d254e2038a9112a637ac3c381b3180d2a468de840712a606fc6f546eb87a2424c1d886ea93bb10f487c89ef079926be21e8955a49e4f8439d48a9854627740628a8c90ff10f487c924f083636e4b3192c70382512407986ab05e51d3676a94470c8e19940188e2f1cc601740798e7a86f7160c4aa42ad8a9628a2114c3032835054605484ab0da650ba053c2ad014e0544570822904462d8c5ec8a671522034c2de94a31a9a32c41bd8ce312c234ea156c0a702a20ab455e822904462cc45d28a3f1522034c2de94a31922317c1bd8c6712c2321a280d4090a024a92156c8a902a221fc55c82ad135e037c57f89f30b7a0dec5788a911602034c5748ac90cf61d347a542ad91522ae457f8aa10b62029cafb887f055a4f845588ae915770bfc14e8439095619eca2942ad91522ae457f8b0115762ac474a82ac95772ae458088a915fe2a8405395f710fe56d45788ae90c9a16c42c180e7181220143fd884f281214149524ab982a2029c454887f157616f41bd8ef3135e10fc2de8215031a0deca51939d1522034c0e089c502063394b3e923d007615946e1867b038615347af8f6704b633a2481d4770e26106c0f2843b12061b74abe487f9152029c0a88551157237b457f89f315d219ec2d789af01be4f6c9248839087e16f410a818d138a4e7420e81131562552c02e8eb5090a21fa6f6c5511a612ae62a88d31135e037c5808a8f15fe249c42692491eb62ba2455c73b2a9522a60a888ab2a862ae40a888ab0e6a029c23288a91a61375639a841d0e56197c167951b05952ae6053815111561cd42328ab9115352f445448ab9156139c4f948ab82a222ac55d85bd06f6139c7794abb814e088c37848ab957615445748ab116022a3c40d8653015222aa698caa116c3087c5474abb89ce03fa55cc22304522c5a55ac65127752ace3298d7e954f16bc6204a9f9b8a02a4a6a4a9582ca4c024eec41b018a0924ad5967c9153493c21d83cd08c920561f688a88feb1fd440a40a79b9a05445b080a713b9277e2a8854b154d277654a8a7f0a161b3c2d585b11de6277c1bd855113b92a5607f8a30950329fc40d8a308d9b241c2e140a789ce2d840a885bf014e4b3436686f0814f1b342738b6102a234c4291855115022a7c0538a948d9b37542c185b10b86208442784e716c2154455d86cd1566152c6dc8ab495672ae44ae8ab29bab160c2d885c3103e473494b8eb6952b154454a4d8d9b1a12c2153d637021d093e02e8e15059e0b34153892f049e00726e1caff0a9a35aa45ac8b513f1365e50380a914612d860a88d97083a4d5c5b04d979b2e2d862a88b609b2f054439a8d31935e037c2a88d309b1b190c1ff49678b3e259a698c5831a62207c2e185af15d134c69248ae90b5e2bfc604d3db0cf62af25b0cb6115d2207c5b2c5af1b0d2d868e68abd15d24a5c550435b925e0d6a577c0091e31145610e851485b7089416d48b3886e22ca465c21d1195254e2c3895295a33bb493b4895881a22521a8c3511dd52b1e2d79676920710ec48148df8772237a561c43316c92ab62138eba953703fc53b45e380c6178a288c5770a212a3690882a3087a4fc420c8e2a920308ac4804a85873659ea46ec43311b9291e112967894233c8c7144195885e06521a3c41f068d27ae1128efc93cf10c42198b9e93c710c42198ba480071014201840715622b240018a8e93c310242038b608d030e8c34047cb8c9a1f2a1b3c30d1bd9000e2df8003018a39f432f836682a305443ab49078b5e2f8a0a8c55102a10d9e483836682a305442c18ae082a32b6c0a88aa110c2039c57441e38862078a4ebc30511ef193447b49d5880a222a4e9c2a5054e12c2499ccdb10363062436c2fd155905460a88dcc84f70bf445241e385fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc6478b7f1a8e0acc6ac455f85fe0a74a638eb9198e33bc5bf8d4708160c4c2c880a90ca2157a2d3cbf718ae0cc66478d591576351a159c651053e164405487b10fa2509a14fc41128c10956184829e8433315c0c882b3087e095419880230432040c15d94e320d50aee9838c8e84ab09548e3819084ab0acc12a81911b2a10749b583308567315c5fb85a705760acca2881908b4f331c184863315224e5483c44578dae04c431f9532855f0abc9b4845688db44c49ca90c88577315c15d8bf686e30e9c55142bb83220acc15d85a715fa33bc1b8854f1ace1b84a76898686e3351c236843d0fca43e4b008da7061218cc32a90788577169c0c882b315fa33bc6638371247e2dfc74c92990f2e1e5438182ba86e3351c6638afd19de059cac28e911ae21aec5bf8dc50b220dc235dcafd13ba1a262a78d6686e31e2c1b887c30e06225233bc3b5192d169e0c8825515fa0efc18c854f1206359a236c5a716fd09560c8846d16fe2bf466385a71a8e107412a8d670cc6094c54842558252095436b863f8f161f0ca2b45a79d663562236c191083a11b466341918322348a193c5491ca90aee3e0889483e310bc110891c832335ec62b819123ce0aec19381f116fe089caa396530faa1e2447e84490b4d07c6aa3830b16fe089cb2987d503be331c1d6812903e20c4c67745598dc253b2193c2bb0ab20c9c07a8d810c7715246b8432783220aec193822716fd169ea5c8d668ab30aec0c8844916220c2c22491f08987108ca5844c19b321ee426643318df2261467743278616323c08186891ab10aee22484db02290ace2608c8e83e31f043c481f303e20cc419a855905760acc193419188521e0c0c844c18f3635620c8cd471af6315c22484b3022a06445bf83df844e093a0c8c4490e8612cc08a819107be50b46ce8da72652367422481a51d5e2fdc2619477098246042a48cea8323315c6bd865108921d0c1ef84b3022a0eec31d822716fe0c2c38981e5085250b46ce947724621b2c3008125013e19b42d387ad0bbe18fc0c88ba31c022eba31dc4b307be093c5bf84490e861c4c0f2942d1b3a180433685df0c7e2fdc0c8c4430322465a2d3c40511050f7e6bd84490966045411083df18ae10ccb2987d31d3247344ce8cee87bf35ec62b8449096604541ef8e990e8610cc110824f2ca61f4c8e6820d16fe037c220942d1b3a180431d866c87bf088433b840507760f7a0a6c4290b4e50d40a646798b223bc21efcc8f040a35646e4870e85cf1f041ef829b05cd0f56273811486b71f043ea86fc85c70a8c1694115822a351a160c2a31eb50a8606289c512ca05fc1ad429f8486434a12fc7430cf109762c88874822b0b046914033860619ec255864d0b1e1c440f085b708724f6c9d4880510160f5414f82a10ff6213c3a8879d0f76509ca0494db041e0b8c01985f50d76045412e825f0ea520e641c8e329bf710349d886d72aa1242ea509280858327cc160890b1afa35ec7ab82a31bf62fdc7adc5d3088a07f26fdc2a3081237ec42c87dd05a6280c10e8b7e9eaf35f46bd8c8f12f63562485c2c10cde350c6bd874118ae0c2c8aa433780fa005a160cd7b13e60b0448587431eae2fdc703844501ea05e40bf83369eaf4f845bf821d061a420a485cc8f060a1d0c6ac810312150b9e21382e69ea316dc44dc0e710bd0b066bd89f31ab2226c7a882c118ad2a8e319948c85831644255830b0ca202a475984bb043a20043ee87b305820f645fb85d3154633ba7a8cc570ca22dfc2d3923128ee477ca158f509bd30ebc449489b8956323c62b84050ca237a45bf85910152226c25d4de98ca248c4a15809f1ace50cc2c48de89ea3027c0928cc71ace0c2ca1248fb875e23ea7a5c13b0296005a602c30b0ca2509234ec5a723be50ac33cd42d22a636722e5c6330d3a172c11b4677987e1d6c60245cb8cf219dc2e54f3da3ca331a798c55d04153c661d28c7c9dfb1b2c11b4eed874a22ca387cdeb08a210c45d142378a561c3a11ac235046e1f32775c24b002d3826329881b1c12215276bc43112352b6637c91588e374e9438d4aa3874a224a441c883286521b6551886d15b12a8e18282ff1545220e44186fc9d9f0ecca184abb8b6e2aea764c5950a353aeeab5895a969310545a449b1a59e5424ad18780917f163c4d8419988620e6c18988bf03313ace2c88651015237149d394269d2b109c39895052a390d061a0951c9d13109c33285fb0e6139f615184411d6539ee8fe831a93e727cc57e4dd99562142c54749f389ca27ca565c111000d26c617e84311bb124a6123878e9207167c3708e88847f169c91893e1032226fc0c580b512064da4875823f159522861548016833310142188928832326fc45080ed033226c403583e3017e07040c893f89cf30c2c52342e785960b9c39849d78862275a615cc2d14f630aa0b4c16b02d2283a706c2a91c0124be3678d768c230314212938f0c2207ec4df8569027e24bc7064e619012361a717c71323d20d1c2b592229c571b740af496394ee258c528418b81ea062a4aac43b12a938a621f82a303f920b61098765021d062e22182170422158c0c541fd81ea53a4703418b937e22840c581c1105a043c01d81fc9b9b52bc96a9476928f16b44a344b98fa612e44cb4d3188662f6254fc6dd02b111b6121830908d9) (ReplayFast.packedGroup 6 0x158cb12401f82d6010c082801f2a86471c0ab88f92996040ca718ff5037241aa0abc14d084e007c0b5843f08ba010c8e381052a864f840f3871306760d2c15281912a0a050c0ab82c5138a0b64087876523b90646a658103034a542c132819129c643041428f6700760b641934191a996040ca719106803f010c00f8819020a0694a25814d02d64f8415d83cf03220c9c88c85bd24a251b41328e3100e214fc0048f832c3606a215dc043003e20640b581050413528c1934191834a512c104825b032108266388b2d190a3194491419199ae3194104416b80860534213871302d6064415194ff087a1d320c8c043032220643448104832305340b593e1020a1cd40c8424b861a35ea0b5c105034a05ac56683cf003e1c3c41f909284132d0c4918ce682d7010c0a6819f238e05aa0cfc713001e47a407985dc831b08241868301191505ae0218105034a053400f88190e1e063432f872b2896069441f9093069e0d345bf8fe7059a05ac095809f033e34420c6c105034a007c387883f00862064a258b7f21060824ad689230319082663883031a3d067ead68924831b0c346b1416b99f6279c1254043829a010c0b5950f031a0a8c0f3839501ea211c7039221001e4dea0c6ccc7029a4f84082951f033e05349f08b7f020a0e74021816b087a053415193e11a8e33bc2a48591062606346b8419f998e04140a6804327c205ac21e82a3001e03cc2ee899b0622109c73e805d059209040d28b7f1a8e569c1da85912a5105ae02182cf02d6331c0a68ee1020a06949f0954316fe569c2af416b998e0414167839d02d6053402193e1084e323c5bf8d4719de531c2c88a8306262dfc20681a52b4e2fdc6e381670f0e4734798820882d70414167814d27c2040c37c81a51af62dfc6778d71057604a4a88816b202641340cf86e6859f0534021843b059e1cd4aa44327834a0c9a167c105059e528c31d42cf829a4f840828191aa3e0fcc5fb418d820a371c3c587c3025210340d2814d084e1c4ca949575066a09046b386cb0592167c0608a9f23a9010e691814d059e0a8c08281a5031a197c55c83d50daa0f2c021883f022a0642021caad113e010c1ea82a303ce03d42228661108d063638782cf020a069436a86df0796551c3a186eb031a20fc7ba418d829a0a8c1ca80f5088a488490b82ef23020634a8846eb992e2d0c33c8ce08dbf053408281a5001e03d43a1883f0dd519964e9857c89ab199436f896c87e7323c6bd8d590eb6351a167cd231a8e323c6638431020a1c3c33c8b7e8497248c69a4191834a05740c88fe12b3e2cd2108c2cd059e092c1f682a504720854108856d01e23d2c1f943d5801e03cc41d85dd1cf90b9e37c93290c52246212ac5cd243e39da11fc07103b104562cf8e94820b0f5408281150e5e348a08ac105029a0324333842724120f5457e8d7b1a46323c08182bb26d659743ce939129c60c0c883410587aa041408a95431a4504564f98105029a0b043a981151b2a33bc6bd8c8f2a220c0c11f410587aa05340828d230e6a119440a8dd4820b1d4c4f981151af60414a288254820b05345fb84d5016e027c9f08b7f1a8e1644ac28d7b19de566c2138cc7081a0c4c1cf8dfb1ace167c3d887311ab23a643dd8c8f0576040c073885f100a1e2417381f71be2049409b81048f770a8ca8e47b1829a4f845bf8cc7013e103406080b71a8e16443238d59284e1fec40087c90f2238e40fb8d71024a1eb674d894889ab05346bd84d50f3b2a3412ac3c5191e0c0c12a44d5829a4fc426a82a3087a1e044cd800d15de0c8c910886289ab323c6a38d7b1ab23a6415d84ab01ce13543cbd24910711d4e0a689f307aa109c9b58d228ea3527407489c4847708e42b28563042a084c1f580f1138a08ec09143d587aa13840a6877708921d0a1eac44907a91c3e9f0814c8d771cd4724414d89ce0532352d50303a11906320892c81b758dc06d80d11e1519de07794a68c7f0c7c09e93f88abf33bc6f78d66856710bc4b8421985fa323a0c8c15d16e23f820a6cd7b18ae0c240c8814d083a0864a288cc7048618cc2af82b3272a434432884db1a8d0ace15991472746535a2afc7b9245a136c472446da5de4dbc087414d98ae323c0c88219029a0f148d682ff04ab33bc3199351074e3c5a0a6cc57029a323a11fcd9502060aec56c414d998e064410c823f0786107408182bb04aa05349d187b90d4a157a198c633076611b211fcc57198e090c31983b302060aec8b5939521c508660c8841d047e086419892b90046381c8e383bf0df2315c67783090c6645321dfd3150ed2179a198c191043210fc20e810305760cc422e8c5729c60c243199107229218849e34331832208fc20e83bf0b4e0aec081863f15f9086610c95a703220cc411f91c7083a4ae491f9477027e580457e834b1b4e170462b8bf719de059c184863320724d746e093f68663315c10c83312b4d195674f91368663064491f83308c7f0ef476e433186622fda2d3c3bf0632580c31b87610c3a21ca11fc4db047d0e761ce8676847f315c0c8823f083a4ae41e6823f0b4e1a5c2b18e070322107495c837f286e179c90f92a90565169e10c8afd2a3e064411f843d029a331c6a382b30612090c32885610ec2302486842b3a45a331a11fcc570322169c11f81910b4e10fc20e8a4c847f)) (q (ReplayFast.packedGroup 6 0x1f44405855115ba2aa4579858313a9202e17b8e2715d51f466138e511a311536170883308721f2c71387d1102a4a5c8e687d310162034436854d188d20ce17087cb1c4e2b4a40ac55115cd202e3e9899713bd1f4616d8ae28ecb1d945f68bc50fa22e4c4f287c88fa320343ea884f0ee22fbc17b87c98aa22a623b2c7bb14aa1d944f28db9179a0c142188a9d17ce25645fc47b193ca1ec23ddc2f70f6326cc3e547658eca0c1417e8b968ecb2f2417f8b8a8eaf08442df8a7701fe28f43ab876529260bdc9b6866f0e8a28b48aa476594ee03fc51e85bf23e11d5e53b80ff147a16fcadc91f08dd7001c62f465f9c0602240928a9503b1001e3ab865f000e28fc2738719040716fcb2840078eae08440038203044a08ac58289110427152c5d04203973a087c5948db91925001e10887570cbe080c5d282130a8a1bac27387570b6210242a584330ed647348dd820d190e053c0d28a9b14ee478c1b48a1f000e036445a8f988dd724442a2854b19060b8451c42138eae197c10185451926084c1b48c690dd62ca42858bff0ec7139c54d46eb85c228d2101c2110eae197c5d285b10b0a069410186eb12ae31cc597843308121dac2a591cd237608343af87890f221f5442c876312b51d7e02c8acb03e51bae10887570cbe080c3758ba50b6216142a58765086610243af820b041a29ec0b28c87029e1ec41e089428f63069426d800780b210245958c61129e59cc0b687d50f12001a3b2cc9304262ca420a8dd714f631a2101c6eb174a1c642df87450b0a10840a3891104062794649866f086642a42a58d372c9a300a375c7190b7e151454d8a3d2499197e3ab8c910dd6016c32f42138a8a31ba108c21104261d9462f94c518ed1e8e39d8e208ecb084c3ab474d8bb254b2363c3031dbd084e36382130f4636543b246c784261d32191c6c706451e8e1098211194d168e0558dbe8427084410987a3298a0f6c66e85bf1a1a121c37c8d1d0dde139c3a18d270206168a3d1c2130422531452f479d8dde29423c5c05b16991d464998cce8d1319ec68645679b722baa11cc7cb0b4a47ac43582008427084c2a88eb50a8a1b8457b94ed0f95084e75b8f690422154456d84e7160216fc57f873b0606552c11c8ab08423084c1088c5e8427084410987510d12159c3b2c54519811a2665b83010d111d4e2a58cbe8ea308443a6c55115911cd62d784070456161c445456782a62cea150cac11b7a0e1c09c856705411a262d7858708621a22108c21304221cd43ab823b16611cd6115875707b6121c395c6f900a2319c3778c888dd71514644465f8a96321a108c2110425197678d8442899f15442a28a8a84f757aca60843116d609ec592439d987a078c6954211889216fc1ce823b07b608443a184cf17062d1c2438b790df21bbc0818b6d0b4719ec8d944cf873a0f6c2c3822b090e1514676887b0fb620248df8d5484230e741ed823b09c20844243854516f1110e2a2854b16dd0846218822b090e1be402884431c1e130420f84cf0cbe084404f830104b9133e11584490b7e1cfc1809082898331443778c22888735043778ce287b7110c18c83c110650e761ce84cf09820f6c9f085a287b70e7426783da89830e7422485bf099e1d0c3bb84c08b5b1f2c57544cf8e1e0e7432e839d2a0a3ad21cec72b073a154437581ed0b450e7639585ad23820e7439584ce8b5b16b44d9839d099f08ac2a884ce8e571384387c5510f96151457b45ad8aa216b4375ca8f1b72152c57845ad83da08ac2d68dd915c11b7e2a88af68dab16bc5b646898456589a330d1bf16d516b656f8e0f155d168e21885510f962b8457b8a8f15fe160c2d6822b080e0c1494843db87b613042a887cb151e130e57b8db90a822bc2260c3db089216fc2d1947909862a3c5938b830c8e08b417e880d16da1f6433d921487b7101c1158587086211242df83db099e0bf4a5c84c08c771544580455f880e161c94844cf880e161c2188aff15d20c1445244c1880e161c22988370fb604ac40491bf1aa108ee8ef9455017e02d411d44878ea2052c3a881830817020c0e943db954e222c62d4213947e292c1098f690a8a152c53b805b14e90f562a28a76876b108c37094d91031084e21883b508420f547b4936d03fe084caf3839914fe0c044248e4687ab0f6c9b691df0ac61a2c1ea8a7e87e70bf451443db87b60fcc1168db90a9627b21f9c43107e615449bc43f38b0a25346dc8ef887b715444f843d5946229444388a66876b39b41da83cf8a8a2a6a1dac4492bfa29fc20484490862114c3d187d50d96213c2a28a771ed23c1c540814f09de4cd4533439d8aa22a3a11cc67b12dd084e0a394551bca032c05d85630472084ca9281d0869b1b9c020803b021d0d2e10d899e868319bc868433b88724fba19ac59d090d0646205943d0321030e1fa863f01850c9e32980a929de206a16cc41b2b190b3e04181cf07b50b16110844c857f4bbc26042bb82f6553213fc433043a06a62c9964c81c7038c02c850c832353c415f416b801a00240d1415782ae05ac1458271223d05ae876827f217d055e8b490e104ea44520a6cfdb03623caa082c00b1b050216042807f002d010e6b2917e803f136c0a684270e26010c0b581e7003e0a8c1ca80f5088a211c73184cf05de3b54060805d0c4e01c470a88ff0682) (ReplayFast.packedGroup 6 0xc1e2821103c61264447430f81c203a42598003078a160c3758211099e0c3c21c80610b6212cc001837b0a9647346a8820b029e38120eec1dd10350d9653f8a810e220776209865303b90c3e2598003078a105c28a8365017e483c1f58bfd17c60c3c5b243658a2a03fc1b284b300061b04780451589661aec00144cf8dd6133c07080e90b0612cc001841726d610e47a180df020649dc44244cf81c203a437582110966000c1e2841726d62fec5de830327f50e7610f8f9a81d303841ce83c501d2136c7638499829e380a074c39d0932299a05fc0e9028e515405a80bf03823a6c03e81d0873b0e740708515099e087c11187cb247e2a3a267c39d0dd6133c4018eb68abf25f475a44cf899e18ea28ac0e10dd6084428a95f50f961cbc7798a7f29ee375c0aa8a068a2b57d426785bf02021cec7b68fc0899f1f2c2ac8eb4873b08441ce433781060cda1ceca1d09b62f62187c821146e2c5a161cbe30cf62fea13dc54b17cd078e1088a1c83bb213442a87cd0f5e0c4476d82c281c3077453b830f00661bac108851501c21dbc0f182250b06018413d839d044a160c03085b108622d9c180855e873b27941ce8d5284f708942c1806104f65844267427b85ee08942c1806116ce383c61e41e394ee078c1158b0f13ca0bdca2a8b9304f62fba0f1c43114ee1df45f781e317262794587886b16ca2f723bec2f7161e383c5c996112bf11dbe2c18551153208940308ae481c308440ee878b178a1dbc10f80e08edf0774375851504222f142c1880a8a2b077418780330dd608445e98cf9087208943be8b5b080e145469f89a90ed5145628a8c352c221dba28ac77d16b61454695477d8ec624443b7c54b1a651d8e2a88adc86cb2ff45cd850b162d09ee04f8e0883bb07743b786eb061e1f2c019877d0fd20d943b182250b06018462088bf1c1e09ea1b2c05b044a160c03083648fd31f2c48882250b0601843e582e10a9629a23bec1dd0ede0c3c019877d0fd21d8c3e58ec709fa57ac4f082250dd610e42d881a50fd6473410691bb252e27846978b59131a30c43af91fd10191fae3e9880d0ed630e23f4c7cb00b63b1a3bec7cb12221f2c170854b14c11dbe0ee812d0efa36e43b7477d861e1f2c09680330efa340402d84e70f6303fc4fe8a5d0a16288a3bec9110f9510862a58a5683bb1ec418786eb042207742108db90459108611588330efa575cb1a87cb0842051c0fd87e90fd6031407f47eb8842051c0fd809f086203a43f581c100fa061c0e883990b422e1c74e8b908fd7570c50a94dd14111fa6210814703f603a45e88a130fd627940e08859171a01f40c387dd03a20e6437e41dd84221bac18787b110661df4aeb81dd1076212420484310fd2370c435c41f08122084414894116411fa621887e9161521260f18b9a90770c3c1088bd883bb1f2c48887cb10661df417080ff2b86077493c48338efa2ff23f4c5af0fd11df63e5805b111d1dbe10f8b568ecb087c1128b568eaf053c8f1465d8a9631222a6c54b18950d962a58d50861f1364019422d84562c5a0eecf050fa903962c2892a815f020c00b40338dd608443ab80af006608b4112822b01ca2a64587891117c90396019822b044a07740728b1283bb00cc11582250b7e0d9407281dd162a152c5868369061e25ec585436580661eec11581b7844a2c5a019c0331792346410f80e516a500ce0198bc50446087c56a80e1969e2444aee40338b7e038407281dd036e087c5aa88d90a962d341b4830f1696039c01941b783ba16fc5e58bc3160e10541b4830f17820c0c4bc40e588421e0c17087ca81c31eec0ee805b1786087c2a58b4c815f06dc6ba86eb0eae08442a68765036e20cc21c85b105b60c141b28e8f08a61f4c3ea87db239a1e243d58809041a46ec6c380e101ca2d9c2c38953106e5834088802f0a9604d43bc877d0e8e1dbc11889bd0aaa02ba1b2c6eb0eae08442a68765036e20cc18282db087216c41b2858712a6101c41b84530fa61f548e68789041a46ecb0680e101ca044401784cf09fa04d43bc89a10e8d133e2a58d4e86cb110c267865d0efe2d6c1b28b4090672d3c2c3880b80c234123c5c55115a906de375876504221d5c2a6878b036e202c4198d5b0b0e039c4304839a9ee3522419c439170210243b591cd252e2da2405c8cb060a0b6c4f58b6a836f1bac21c880b1a4a16140db8d08901716c4375880b0b0e018468584150a9629ec6818dd719e9202e5aa880316951e2e3b282110dd61d5c2a6878b1016152c4198d6b00b61f2a419c54b0ab235aa405c6eb05b6232c269805b0aa22a223c5c6eb0eca08443ab854d0f151f460308d0c8f171e2c2c3806111c6016c75e478b8aa2152c3c58a868ecb084437587570a9a1d945878bed178a1cd45ee476584221bac3ab854d0eca2f345fd8431060a1f444058735179e23dc5f047d1860a10c43e884ef106620dc09294f490672c2c58a85af0b0a1024445480b961223dc58a476584221bac3ab854d0f622fec3b2805b0fa3152c586873517b51ec61088bcc8ecb1f2c2ac8a968a9b1d942d8854d0f6226cc4f2855115ba2b546c388290fba3cba2a6c7650b7e15343e887451016159ca2a936d013e19bc85488331ae631340f18d3c9067276462788b91a7d20562a88af2901715442a58ad51222343a3e8c5b105ee))) (q (q (ReplayFast.packedGroup 6 0x3e042e1455fa9ee30922acc5b1103e20848e6884f2376082c21b8cd919b62cf440b8c18899310dc66e4281850213222a3cb450ee233ca29cd64510310b8617095f889d70c1c6ed44cf89d630ea1b4c0bf06d24f7c170800c8993349c3b88d28898f1514621436986d21532256c8210f1237145ec442195862ef478c8bd886d300f41b4888e87a700f405f945117990da67cd841106d210cc1dc890086d3152c05f94511a2d0ab6a288d2883bb2fb45638bdc83a32b0c229400d817e00340e887130846077473a805b12c5077618c83c103b907460e88db90559074601e80bf2c920ab40a783d30a8a29dc1b485b103a22814a7b8f3b14c9074605f82ad029e07442a28a7708420f1475386cb007a0f4c1b485b12c924904b1d44218f6253dc5294369817e286c4fa850b06d2284a1e9c0bf055a053cb2481d1145e288c4fb8415078a15147538a770d960da438f8a25144e215c4048b64877f16142c38b24855b0a040e8812c852b00f45cd4281a8a202fa0eec3452a0507460e88db9007a2874adb82ad1dde0c1c52341d183a25924a609623148d0746224803d017e57a41ea8f01029e13bc8f18bb703b904ee3658ea6801b02fc00683c514be0a042d880bf07aa04ec02d82f7001a0e6421982ad080a07442284281807a287209dc0bf001a0f041e28399007a0a040a391df1b72074c2bf81651e020a543c9813a852b16c446e8409080a1972140c3d5017e00341e28399050216c414a814f03a605941ae87b106d2294a1aed4c111b90a5614080bf001a0f141cc84210b625304af981d191ba1f540b2878903a604940e8428187aa02fc00683c5007a3c041408bcb17162c1c2858369177d0a0605f803d001a0e641e28f01029e0f5427795e903bb0f4c3ea8789109e286c49d86cb266a57ba09dc54b19a5003601e80bf0b7e07640ed813b029607741a8871308460d1400681870a7209ac2e6862113924bc20eec0bf03b6052c0ec8f4921260a041ae829503b90d760c483d486a353fc39f4311a5060c4413543458632508c0cf8f4a801b068c00680710b45098e2d8890683bb133c85341d1a37a228a0cfc1eb1c190036978931d00e2068c135800d270103de21b8750807b02fc01e80f70247381c0bf81790ba603d42228083068903de01e80bf1c0e03dc2e98445293605fc0bc84e701ff381c07a8445021e0d141df81e3098d03de05f803d1c0e05fc0bc85d301ea11140ed814b068900f622280bf01fe0c640c088670782508c96d826329361a2ca4f856d01ee3d2c0e88123138200f497e835c81ff111405f949b12c503962a58cf6817f02fc19280e101fe16fc072819f116e1cfc0ee42fb88820a8c0f2835083bb22dc9198e2c81cb03fc05f841f064a0384151855927a61f2c2b380ff017e0c94070855903ba0a8c20f93d30f9658c425682fb0aa22a8456d8b0101ca154456740e5883e039454583a11d7512b605f832501c203fc2a882a301aa12b217dc0bf064a038407f8551083e0a8c2af93d3095903fe19280e1017e16fc07f84c9116e48cc76091e881ff02fc07f832501c216fc17d9233099247a472d85471c5e1cfa2a3c0bf0b7e1d144be8aea899302fc2a38a9a85f702fc54d8551064a038445b84c8817f1c3c26c80be85d716bc5c740bf83ba0bac05f85450aa21f2c3e48add102a2aa457a85b105f502fe17587cb017e157e8e3855985d61544256c7cb09922bda05cc2a901de12b405c809c8aab2ddc6ff8b4489074a0c94e83118c5614ea175c4db1de60c442a28a7709de53b424194f705d60d3c83090930506420a188cef30b7e0c4439d91c70ab229dc2a3c547099114e62d1931c8a431934a134515a4e24cf2149d3c5052656548a744cf80e21482264c5230df24b2402843459142539a033c06701150c461da873e85030a04055897683bb15140ee42f38ce2457a0f1d2e103c60bca187c90f0a6d080e1848a3083bb3da40ee86de83c70bbc910921f0c4a13220eec32500460382074c2a3083e1ef2072c41f081237fc0b98a8f0f2a14e446e40e18a8a000a05fc5bf0e8602fa001c0e10006139c53b40e180060384375821117e20394111821f14ee03a40f189e516f103a65f88223043e29dc074820317e2088c10f8a7701d20bdc5bc40e995522bcc545923f15ba2aec57240e58dd60844070800317e216fc07280e9078a119439d8a9b241e0fb406a8d751a821d6c6aa40e997e216c407481dd0aa22bcc57a864d1176078e5458db9068907760f1876281d32fc4074855115e61d6c57240e98abe1d8a072c6eb042203840018bf10872078420b80e509661b7c1e280e90cde0c3c6268d73053a1c442858b75028e515404f81dc861f314432882ff20f503a617b85b116f211a462840e584221bac070800317e2133c6a083c5087216c4188851514ee03945ba865f1ae5039628a831101ca018461e851514ee0c4407283c5082e03a4187854b011220ac6af45159e364f7a267c0030dbd0c4691f8a76861f104414e843903c21c4440b884d10aa215c3e687af0eba0c442aa932303e5078e26d8a7681d32dd458f879b16cd02fe40c8aea8007038437580e9061e078c2598003099e0f1405f821f0a9612645b944cf882e12cc00183c5043e03fc2678365887207845038a31028e515414e809f06c9133e10f84b300060bdc50341e38966) (ReplayFast.packedGroup 6 0x340178325000e084434b85710ac615b407a812304761114a4d81e7007a04441158443029e20ac28d833d06920ffc15480db021d044619282110d2e15c42b1856d02461114a4d81e72bbe053c41585190a360cf4242834907fe0aa44e34007800e00bc0888db905c104460068007007a03de1168bcc814b052c04381da805f0c940178211088a526c1ea40a1a6821da4254403d814a139c192803d01c202948e3843d014207f415580230d2e158c2b68417277216fc39d8aeb2a0a136c71b40bf89b60a9a052c0a5014200f420b82390acd0296006803d1cc9028601e80070de100f6a628007078a00bc19294510006148c24c95f8805f2874003c02f001a001c6dc8225025900be01e8007805e02940068db9040a001cafb923f0b59001e2df800709ce5942003c3250b7e0284003936d078a105c006821f06ca299a052c00d0446087c5478417005e003410285bf078a0284907936b07d6152c05283250006148c0a786a502d6537a052c21f16e502861e2835108c900be017800d044a088c05082f715b50286017803d8eca0032017c00d005e00f46dc80a10f762baa050c00d005e57d201ec22316c100be2df83c50d7600bc00682f7073900be50b83eb0e01003619280e1005e02fc1b4803d12222c5c05f8369001a02943ab80a101ee00bc01e813b0222142c0b9413b817e0da40528757014203dc017803d027504462a28bee814b028407b80a5001a00bc01e8111027606545dd850b09c22ee20cac42f074a31f40b9c54509c22f4a09dc54503ba2fba088c36909de028407b80a50b0e00bc01e8bbd085e21ec1d28c7d0faa2ff45a4859d17b103de01e802f014a02fc1b4877f00b603dc22485bf076a108207bc5451725029601783d281430a54017c0a101ee00bc05f83c1060e412a017c0bf06d22444052811102e6318c05080f7086600bc2a28b4109b204ea0b9c0bf06d2053ca7b80a1086603dc05f8369122202940888b85027613ac59f413b874a374c3298b628223028407b8405005e02fc1b485b1029e108c37088192a0a1a8c2198ea70a3a0e646d28deb2bc20d7c3e983eb239a379a07bc0a5017e0da44888b26814b029407b80a0814b029405084070b0e10cc19280bf06d224442d884fd034a04441df83a1073257cc1ae87d308561d8a088c0a1080e10cc05f8369029e1b8475383991201029605080bf06d21d5c05280f78b0e10cc2d888770501029619280bf06d2016c05084070b0e10cc48884fd034a02948dd80f7085614e207bc0bf06d2016c62e40a5880e47343e9863a814302fc1b4891128a202843ab8173017e0da4488945101421dfc7c085b1014a170c05f83690efe5144af289111f020f040a78821109e04ec38f40a5817e51443bf8d28814302fc1b4891128a22d5c19280bf28a216c41b481a50b0e03dc2e186df0822161c2d884fd103e20848e6878903ea07cc05280a1022210dc2a28cd481ef161c19280bf28a216c41b4814f09fa0694277805b2bca03dc0ca850b09920ab438f86cb266a3402156c84d10ae47343ae876e832b02fc02d82ac81ef579427785870b6213f40d28c19185a10dca7b8c2506f6361c41080f70f121d8a09ac5451a3503de40f8821239a213c5a4820b0b3a03da017c0bf06d20034488814f032a04d4219802f0efe0f0425c82810fa647348dd8165128512e62ac83bf877e530421985b1064a02fc0a784fd034a3a9c36583a10e3e10ac2d1884c87431514627402f826a10cc0ca8325017e0da448884fd034a0e84a60802f05021f4c3ea91cd0f12213c25c85550a8e1614b268dff16e912e642e84b919e23bb46b9402f826a0c9405f836912220e84a608433032a13f416a81a5077e00bc32f91bb085614e42acc545163d14e621985b10ec61daa1d0c0bf06d2514429c4281860e265a09ac0bf06d22444a2885b1026a1dfc7c085c306d202fca2881350efe30bc410884f050104d60ca80bf06d22444a2885b10dbe05cc2c381350ab105ce2a28b4e826b02fca288369032a1b7c48885b10b86207c8e68135167a37fc5a7413590421e2440f91cd0b6213f419280bf034a10446e281f503e602940508111086e3c6c6674111841a082c02c8111026a1de43a3897302e625fa0cac325017e0da4488814f09fa0b540d2805b0eae157c21994c1032a0e842c2964d085612e41838ddb29ee2d7a25cc585086616c425c85a38ec6301a215c0bf029e1e243c887d510b257cc49d839902750e8621986710fb620241d094f72bd50e8621983a1170210ac41c43a190ba19820cad4c1086616c427e83bf0cbe46ec106802f0742168c5918c1f12721d7c8fe81948b4716c421984ef09fa29ec8df8a030fa61f54427878912761d8c365933516b10e86219881f104220a43c487dd0ec6280c591402f8b6210cc32f820d23760efc61085af164a316449f83a102da1f6c1868897101220dc01791bf0119157e05f83691222514402d8f8109de16c40a7855f0e5e1d4442b8809017e51442d1476f84161d8e8e6871103c2083411a875e8ea358ec40d87710d964cd467e472f96aa11a4a7b8cfe8abf16c458d8c2d082a30ac2af4671aca619c22acc5c3103e20842ac91cd109e1cbc3b88cd91bfe3462397cd1b02e6336a36fc545184d19c65c0887b19e1197e8e687d3298218ee3b585af964a21ec61045a38b62)) (q (ReplayFast.packedGroup 6 0x7742d88225052a160c0c88007149621dc21982252c8507760068a1d03230a540ee8083000e08b40c882810b06101411285b108e90a0611285b10d9e08942d88405050201f42a58cbc850305940c488dd074a32620c8c29501b6064414042a789ce19bca3d41919036214c3e18653075e1b4c183824303210a0606d822d01060a540ee8199001a001c2df82a7050201f60a484ef03fe4c840ea81d307c602d403e82ce854f003411680db01060a540ee8199000e16fc0be81870382522c140cbe90ce61b5c2738280853f51dc918889900fa50ac4d5813309ce124c3fc84a8852b06640068007052a2f6414f8a651c6a291214fc1dd01060114003800d03320a545ec829f0a9638d469c429f8a9632a2022c1491ba24c8402280b50f590a560cc8a67045b020c0cc942b0459088e4118222850319bc5fc87450ca246aa129d1c31bd1088e217964683bb0f5400696310332020c0ee8223285615144978d408473193c6a6422383ba00342028199000e16fcafc82231ca608e439f867321662d4473c84e71ae508b6003822c844700340cc81dd2bf216fc11c873f09ce088ca7e4239800e0664041822d8b7e139c12f4223ab7610141118e791565088e2a08d3a83bb020c0cc800d044a07740a4942b2642027c5fe8bd91036194c42a87fd294a2f8a0eec225001a57e20ccc08303320524a7b84db07a9066626d8e7482f734a468b9555194d03de21c8c76818705ec31f4083801a030c0cc8a07292603dc2d88083146103de483858701ee28220ccc4d90186297c0618a07030228c4006949310ba29f20c0c00d1439058e0308c748227090c59d40ff82c62c5cb0687890faa208407f8dc31a62590a07fcba916ca2eaa07bc4ad0b8503c60b288dc81af101c48040c389ce03c407b80d70186136c61785b108d2340207bc0d7043e03c60618b5681af030c0068bcc818703c406180d709b603dc62d80ff0866060207fc007195a03fc0894181931e352a07bc4db01ae030c0038b23166e2d7c07b8b6516d105ce2038433075e240206bc0f10186136c06b885d080e161c2d8814b103e208441491cd0f121f748dd91bd1bd605940b9414b9b0e46fc61840d78b62001c0a58b1d1632035c6c3414b8b6225ac3ed88091b0e2d8a078c00d17f6030c078815101b6161c006814b17c505ce1cc81251285058e2c385831611035e21988290fba035a0a8c00d173504ee37580611939048e003875282272d9465a40ff8866001c41487dd132e0c1c1868c1281ef20a43ee847281b7003406d40f1801a2c5a061c00d018503b6006888e81b7001c5da40c3844a03da057c09f1b6d008e0c0952a801b151400680db146229dc6ca84bd140e008c78880828047036c006854514ee12f45038d9514be001c5258a3114de0ebc01184d914f9020e2c38a671ce23cea017cd9714cd008e2c3822b02e500362a2802f001a036c0638b03000e2de40118c511a8205446aa402f81b6031c0178545010633b40578d1c8107003406d8b03018e15140178083000e337c64a8c1b1682270c1d7822b18f902bea4f89bf03020f0c076863f015e2222041d49f137e0604076863f01a2102c00b402f8a8a0d8c00680db018e030c0178d7718a2350468e9543010622346ba81fd0226210414f40c7a93a03c407680d1018d00be2a28363001a036c0038023018608ac01787d50fb61e2440491bd024a031c4a38d871a81031e0c1894881872c0c0f38b79170a16f4a4d818309de5274389859f10860f842be80ed05ce523c39840839c0e05e40bf8123083a550c07f92b8804708440118cc0805f08ac407400d81b6001c063813b0422013401781630a8a3224207871116f233b4628946b03be0032026c59d0d16527c4df81810ade03b4061863f057e005c0688083009900be06d802f0a8a35dc0b1c5bd030613bc29b92f511b653b2017c19909c2001c06d813b042216fc0ee85450276040c0b18d95083a22346768c510cc623e4129802e82c71d0c0b18d1c83bb036c09d8103018e16fc22487430a8a058c4468b79045642ba0b1c7130b3a079c0b1419989b2036c09d85bf033215140ee87130b3a079c637874302c507f663b81dd9b2a32220ccc7130b3a031c0f385bf08921d0c0cc8c8902c716f4a4d818309de14dc97a927507c218a40b141998a461cac1158b3083272e146bf87351ab9054e5bc8d550e6a35d209dc6971c0e02e42b6817f02f20cd206dc15314ea054c06d813b0331036e0c9815301b6150453b949d117a528c4378211089229fc51f95fd2b3229420c9c153032604ec9ef419381b6054c2d285810332526c45e94a307c2084422a8201024a027c0c98a7f14a21b647404193946228fc0c98a508333054c0cac54314ed054e06d815327bd064e14e82fd08060e6c1ad86fd11821f5436587ab234a25b20b9c30b0325052e1858e17237d04ee6ca8a5e81b7036c73a411187664f5a06dc0db29464f7a06dcf9b0276152c088814b1b2a036c6b0414b9a2e08440ef8c87189633a417e8e41033104ee2a58111000e22f409180f5128e2dcc2c38cbf021e027c2e188071b6d04462a58f9b0456036c68b8d951ac1036e29193de807b1bbc5a3402f8486096c860400d886a0c4c3534007807a00bc0038e8d001900be26d80070f961544261803d000e1f2c006869b0a8a1e2a003c02f09b6) (q (ReplayFast.packedGroup 6 0x279417193e124be47042bf8055016a075c2d8813b01ca25740b18d0a816b2e9c5e48bcb177e52544ae4055808a001c0628dbd0afe015443080df045901560228007018a10940fd81251b7a15fc9f089e5054201cc02a8bb11dd22fe202ac0071b7a15fc8e093e105c6279415080550806097c05a8431060a222c47b8ce4816b001c92f821280ab1bac5d989d7175101165ab8b8300e6015405a80c91f3a01cc02a80b5008a032621985b1096902d605a8585170a02d4022c583008a2d8a05ac07300aa100c05a86d511162cc205ac00705822c5a02acb8300e606dc10880550b62361c410884f1e062e1202ac211036e015459c830d13d5015610881b7016a01cc003841f0b622e145b1840900aa032490c421180e606dc10882250dd61d6c5b64225836e0844003858310c2037c00780730b62361c41487dd08e22d1a108c00716c6109c064866724121bac16d8b3312fa134a0dbc007001a2c5a039c00700e608440db925f044a09ec0eb85b103c2001c9f089e505c6497c6de857f04a203941408d152aae2134924889b1d790a0663a8c6d0e221934aab884d10aa1ff427f8c6a84f7084400381b724be08945e1425199362e9c6528ca3193e1bac64e864d0b620784255889b100a1fec42785011c4908960db800724be0844039822504f6001c9f089e505c6497c12882251b7a15fc1098bfd060a3b5a12fcbd7173e279c182891a84a308945d48bb117661bac4bd8baa845f1024a0841b7836e2d5a116c089021d06de0db82118422001c1508b568423001c1508b83000e0b0415081030b7e1d0c2a28211018e2de2108c00705420b042698921166101ce00391c116ae001c8e081b70966001c8e08072840b0f041a2414d9e4a05320eec413064d070621982c48377105c2d341a1a7e625520c0c40311f5054611386808297087442240f7886603da074c0c101d104862e983da81c307a473e40db83ce211a05ac32501c1000e192800281670484191401b83d2006a058c6291dfd01ce00382c1040a03240398719056206942df8741020602d45a9822f16962ca43cf867b0eda3edc0598001016102d65c180730e3216fc3a080070582040c598892116d901ce039822b1a0208ac0228d2880e72d8c5c28045ac82001a006c2c10421001e00380db00e6011400686c102a2052c05a81a1145e28242d881811442480473088568343036c0a581c11449052e27381dd0b6201cc0dd80db008a1b040e0822d000e052c128825f082a29ec0d08c1284bf2c644ae8b2284a3052c0ee85b100e602240dd804502a2036c36081c1045a001c5928c151b0e20843c4963f024a380c0e983c302ca1e4c610414b83ba16c403981bb02a2036c02286c1038208b40038c3918161f7c42b8809029507760dd815101b60704006800717122e6420784e703b902d605a8a0882a3036c51881510376011420e80db000e022460b804501b601cc36081c1045a2c9c6208c3b16ca20843c4963f26d604946118f1f03a508b62c385831639070606d84db1461054606d81508377036c0068181043e2e6a0c0c0db008a01cc09ac6c1164d044e2858a6681b701cc0c0813501b6044c10f85870b62011436085c310421e2401796148303136409a8a7d0226036c0398135043e001c0c08a4a834349043ef413580e6001c26d84e701b6044c10f85b1026a11a46a5818184a22a4209ac4691961044e0228073026a139c02280730d82281c0c087190b7e1cec03980450d82001c12884db0cde044c59b8b5f156a3c72089c64f022643ea0c0c073008a1b045c28073008a04d4022841d09b6011403980db000e1b0459d8b8316c62db455d865116624ee4128922d1bda21fa09ac6c1140d036e0c084e7001a036c50e40ed94c605da06dc0db001a2fea06dc0ed01b600346e58bfc82471cec9dc40ed80e6167c022841d01b60034003943717f648b426d8bd911ca194443f407380e6153205ac21f13ed01ce73a84e7008a001c076923f00e619cc33782d9016a152c6b48cbb1a6e04d205ac54b008a03b4003807302460682039c089083648fc0f2871328ee52bc91889ab0d3a0a7c09c80b5038201cc1e181cb08b206ec1ff82af157a078c25480770c421702039d477027248c40e089ab0112076403984a90b822394a50896c8343001c65f41239b9635b2076c12301da3e6c10f85b108d2136c69d8b63043e115a0ccc4db196106462a18d6c826b1b4c12190f681e30ecc121863321ca4e548b6407d822e068a022c07d008a30ba041c8350c021b92022c07d14be01f40cc8083000e16fc0788719026a194c0c880450ce63cfc1534191801a01f407881350112206c42a87fd109a1f1c3298083000e577c0a4932103a6027c4e794a519a22f0464e8e391a0904d603e81990106151467c804501c903c603e808301e204d40228d14826b03c40cc829f010503c6273807d026a066404180070b7e50ac12f407d850201f41168225032203c40d08433044a3afa078c07d032203c2140c07d0322066451241a196ca289a078c007144101f6116819101060a0403e80f1008a38d432e40f1800e068411285b101e2131a03ec007034210cc1128c150a961dac60691cd2376059403e8545181d0a060418191033250ac14f84c681e302240a48e0303a60e64078422d832205420eecb99171a2e5c1758a7a8323) (ReplayFast.packedGroup 6 0x40403b413b8d5a0cca078c387084a11540fd8ec31e1d01de9a4807681c301cc271807301c2166c0068a770b7251c2070c00d14ee01cc01484250b360e1c8e081ff0f1e16e426586590e26004c0068a7703ca12c40998493010202c425485610479035600195a4801b0034a3e80e0801b003452540918b76231a006c00d0d82024403980f1276a04941ac80d50322103c369854319d22fac189839f0f7e38e2078c6c108d61cdc6d0850927ca51d48a940d58d8211aca339195078619cc0c886d30a8635ac0788c4a801b00342718072801b01cc06a87190e7a2654006813b02921bbc5de8cf30866150c3648ce924be308a006c13b001a0526039852302761be406a87190e7a166c36991b50ce6052492f948b29e617242b68519098a128cb0e95072a1904ee048807301a211049e6859b285605240ff948b0e7a0f942e4856d0a324bcc30386e524425422096c0031af9048e0018bf6822b000c62b409180e651f40488a4a81c336e407040e58006331a048c54301ca01cc048812d0292321a072c54301ca048c04880d500e64f34096812502920fcc08a412d8b3616ec4258caf08a9048e92f80d0822b103c369822319d103fe0018cee81cb0244039835914bd024607280d124be1124afe809101aa03944f180d124be03fc48d858f09ba299a07fc449147a36b453e864f146102460018a19000603540728ea101c207842078711147621f436983af14d6039c92f948b1456027c14e82fd0dfa246c6d687d30faa155c32591cd0f6a1f343d587c101220cec9728317062a0af40b8867d0489038600180e081cb035452f86c100e6039420d873923ae148c37c83250e3219cc3ce8a7502021b647bc8fd881d3000ca8940e5947e039436080d081cb03542078a5b0a86295c92f948b147a288c04f829d25ce1c72070c54314e1035e0018c8e81ab29fca1580d18a8629d2064d1932c5502ce0018d58815f090c518408d8006348a039c00314f101960018d06800f1c4c07080648007000c7b483cf000d019620f83c1033e081418c936528463baa030c2a31361003e1cd800e807b00f45bc40458ac615b4025866b0a3100ce032819a801f100ca7c400d8dde3372001c4db00061c3a000c50d2c1a00040464003800e000c2df800f0832139c09180070006003ca28808909ce136cb278045001a02cc3a985b1043e161c2a58ce91a76361c3c9882102ca1e2447981d2801f001c030841f001e00cc022800d043e000c2c38d2901923432030c00f09ce00cc00685b1008a087c2a28ca71a5205ec6938d1d081a29ec6eb8d00801f003c0968033801a00cc022400f801e001c022800d0b7e1784653803388660ee406b400f808a00340b9812d008a001c001800d02e60a8c21385bf0b3e139c3a192470e5a191c3658031001e10342d8821f0b0e170c41087890f8207d404f82c9048250e466e400f8112003a006c0070006003427382c108324ee42df873b0166223a006c00700060b045e6800d000e000c160888e801b00340018033008a08ac00382c1176a0184039887b177901ce03987d480c303a406183c1157a196c1a34033801a001c00182c10b7e139c3a1881917690036006800700060b045e6400f85461104007899b01de03cc0688374801b00cc022800700060b042738bfb09b608ac2c38263015e170c698800d17ad00ce003800305460354022822b064a0b04019806117b202be1318d8710521f7446f4061800e000c1608bfa8067001c00182a301aa011411582c103da2ab404f80fe801b103441087551051000e0228587001a1bac019821f0a8a000c0308cb6801b003427385450066011410f80072c9e02242c38103015e01846aa84391e8649dc3f640af843e161c6408c67237e10dc7a1882101be1e24057810e8067003422485450066001cb2784e7020603945fd8bf105862ef493b86c681cb040c6ca88f91aea22343638cec806707f45d2400d89ce011400680330dd615140018ca70b62087c2c384071116332a019c00d01ee011410f858700661f4463b403381ca0112006c4e7000e04540068545006504560a98545022a04ec022822b2426139c0f68193192104ee09d8153885a15140a98bcd293634720a9c42d13c6526c4c4413b89ce16fc3a180070eee04ec2a28115008a1034044858703da590c3ea87db0f1220240f9812502c6054c366818303a5058e6408b6518f504ee2a28045045604565e68d1d018e04b2072c3af01ad00360068bb48193486c305407397fa3bd45da404589ce011202ac3c1068d011600385bf008a01540648b8300aa011400385bf00e6032639d80b5a49e0fb41694073800e0114b278b470192160c05a8313073e01cc08a86d328d64fa44268853024a1f1c3d280e4822b01545c2407380e62cc2072c435060618cc12d829706da01e4a0340c989b62d8a05ac055008a16fc39d8465078a2cea039c5bf000e011420c812300ab001c9f08b83016a015400393e1019216c45988b6d01ce01ca064c00709b64f845b140b5808a001c9f08f9b01670a8c21e93e528a2593c2cf81150c8e1c94018899b0cfe02cc07780f301a2146a02ac00727c22e0c003804500aa136c9f08b63162e001c02293e10daa2cc45b6807301be4774116817f02f20172039c67b0f2e217a02ad3e12c9e38a458b4045800e01cc02282a11b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c10483ca847706941828315015a084a0c5c68d1d06062c11380ad042219341828438831710247418213044a088c18284310c9a0eb4a0740ad8b26102439088590fba0d9a001c003022a110c346844501ea10840f385db05820e74151921f24420ca405686271e46062c8f4819b04760a52191c3ab055508ee2c9868d01ca092c418418b8336164c07f832313d2027c1a382271c35000e1ac808d0842193c20982b101ea0c2c21a819b08561c8442c87dd0316527c11d83230006113a0c5c3590842062c1bd442b8b1e10aa21ac4350841110e1ac808c887320c41564421803e04b21acc01f025a0d640cd8421086b02cc211842b89b6075a211c59301520f9a1dfc0f5077e381a210c68d022a007c45544118a062bb2206c309135d048620481208817040c3a090ae87ab0f5469344059e8a06c48104403a11a071c7a243f98dea459a1f9c5270a5241220a6cf25029a06f40d58f3287cf193477b892687b7162c4a541219d0a280a074c01f0e8a048437c8351020603a48d943d58d1231da152c3f90cc902de15280b7013a12bc334415f89de13dc0af43d38b72260a116c30d061208b21e7ce0701ea10fc00f83bf8e761c044e88462876b19340eb437b852a0454046837b01fd0e8e8ad8205840a04521d0c08d062b0c1410982270629081617f830b04090e7634b85631b790dee3278413085e0c2c1bd439b8c9a0dee1d1940e86df1a548ad427b8a623aac2be426384a6007c131423f864e42a20bec5950b9104f60be813d28d1003e0b38221001e2a143e9855d2ba908e68479539211106fe94e823f04d503f6140827b1b960aaa079c1ff1b96088a067c24301c9023e8e88aec80db1734a75406380c6071c0df8f2880c73cd40de8fdc80bf133c02f86510471017e5598d4a807f28b46d08072804f009c018864700be0fe40f483e7087a00fc76093f10596033c2f1808f06de01b41c3824d1b0a0dea01fc1eb03ce03f402f80310c8e0f9c0f2806d00c658a401f839b1b4203cc01886470af615ac51684cd09421ac21cdc1e503ce195c71f82791c750e1e23e83870012023a079c7392771017e1f3843d08ba017c013c0f30212009a02fc3c503d207ac252805f002e01b41c3c47d1b6a0dee358882686af0fdc23d835686eb1b44129435986b201ccabf8359003e390a1b2c2950776023215ac01f0e89030620f83ff1376119c0608364843307d415a821d05cd0846108864d04310db69fb8f63217a09e47a943699f0e09e4890436587c64cda1b0c5b704150d761b0923705b50d6e294909a8007000c79e43518006532a0c6c0030319092e001824a8693000ca71401f8006007a1a3c00313e50d160018cc2867f000c6b2433d800656b219dc0032b350cd60019584864f000c6a143238006551a18bc00315550c560018ab685fb000c64642f78006272a175c0031a890b9e0018b7c85c3000c69642db8006154a16bc00316850b4e0018d66859f000c6b742c5800635c2161c00317a90afe0018bae857b000c5e342b980062fca15bc00315ad0ad60018d20855f000c60842ad800632aa155c00315890a9e0018cb8853f000c65042978006331214ac00315f90a060018af884f7000c57d4263800628aa12fc0031839094e0018c5484a3000c5ca4245800630fa11ec003186d08b60018c288457000c629422580062d72111c0031669087e0018d568433000c63c421380062cb2108c003191508160018c7083ff000c5bd41fd80062f7a0fdc003196507d60018bf483c3000c6bd41d78006351a0e0c1c1050e0a346cf41c19b5e0a1475841b7800627cc52f82211439041e39e93b50e75024e04981072a9d01862cd91df00c1067e38a87170039064e2048301076e07020c8c3030602296a0c0c5ff0c6d05c61f0937482c70ad415b82b91f41038e071820a809b000c272801f02c61cfc0b880e5009a174c07486f9060e457a026c00302e2007c0c0804d060e03520c0c00301d21be410c915e809b000c1d7801f056201346be8c8f0b42351a0b8c003003e03945bf80032b5a35f40b88bf682f70c2c20285910152194425584bb10021f743d9825282c7000c0b1817b09ca35f20bdc003032205ec27281930336480442c87dd0302315c1608c8e8327000c1d781930337000c5bf41918322000c6b884e91ae906460c8816309ce35fa0c8c00302f6058c0c884e71af5064e90088590fba052c5fb4191832248042a188590fba21340ef871103264f349d784e9136e1f1c1d78403190e33a4b1e92a70dde0b5a0c9c3af0322480442c87dd029613a45fd419180062dfc2748b8282f7000c2728cc682e70ee43ea814a82e3087490941638006139400f4149800605220a9c003198e35f49e78d668293304462a93cf188904ce74c8e1e81c303845d686d1176503863698eac80c30184039800d14ee16e42cd891680ef01dc6d4916d0e0e467a03bc6cb0e0636a4385916e80c301cca15800d14ee16e4014923128ee027c092873309ae297c5188a6714fa292c6028a748087000c3398042805303844e6800d14ee365421281e500520a8c21e91ff27ca1e0405d8e9b00c201dc34186a3242e3c8c16580f1067e0ffa03bc43d0af2488403b9217123d01de0f28c010e760ffc72f9476805303844e6800d14ee36540398029001a29dc0c38015002604cc24980811d26) (ReplayFast.packedGroup 6 0xd5a150c0e12c490a7e503821d14bd0a460ee873e850314a4293903c847f136c26b8072847740dc29591428473411c2959190834f069c53e422b9b1a15f2112c4a909ae1dca069c5b901a5088e6c889fa834f29bc33d8a3e80c7069c0d980628237046c08f813d83a604f210fc1c3035e3cda109c6db09e10386070859900e505c60b88a0284234b8499e82ee841f1e7453b4209841202440394137826e0c8c15b4209a75e07fe00184e703c1026604c8e7e83ef557cab641a989de4ce20b8c43303521f4c3ea91cd01c716dc21980e31c3d05360a691a10e0a46d20a6c7090e06468a09ec14d068d04de1db83b1053d04ae5008003107d041620c953d258a17e4095405d80e6007c721805c816b084417e405d80ba02d4039405d80e610649dc80d70832475c07f841908c611941e283992772552c8eb83ed07d6007c0cd812301ca0d24059812d082a164c18986d30f8a039ca0082d3058a04f493b8fc307da041402e93ed02e1017604f805d026e049491a81f683fb164c1f3406580ca07f4170821f043a0482060c5dd018107c60ee812c83c7026c1ff41dd803e01ca0d5c16701fd066674c81f0825f0c9c1a0409d8552529c04e82ef243e4884320412b8ec2218a07ac51503c503ce2e89688814f1d3497e405f89ca017a041c19f1325017e8e380e501e613840eb84212b02108402f808310ae1d74053964f068e048c1a5819a814f029c08a405f81e6017c21e80f5025e04aa053c0830842214c3e1840f0da6066c1098243014d04ae70392670651029e1ee81dc8107108402f91c7087a48fc20d91ff21f222a4ac683470706045407281d70106206c36988530f8606ac05340f3803e10f46e780f303fe1082079c421238e03cc1e78421238e007c39d95a90332078409580e481e703cc593413f87660ef4155410f91d2230c13c88d280bf139400f805f025903862cc801e80bf017c08780e109ce04fa07ac0f523ba08241bf83e50bce1aac9dc413f8e3211041df91c707861c6439d81ff027e0d1a021c043287e09bc246413f827e1c64841820f20c20d140958309055d083e3dc958f047d04fe0f6821b027e04ac15c41ff8e3255620ccc2ab0502372c18b412b83da548c6e5847681c3043c0f6871900be0f0c8e3815d0ce606640ff80e1067e04ac10782a68257471c38c833f0ce607b41e1815d02564052104c44101ea47741bf832881c307fc0cc91c70e32017c339810f03da0f0c0ae93af01c20824107c1292029082638c8673202a04ac5d6821b216503860cc81ff021e13a438c93af238e038410d93e509be19bc36988ed215107fe02f83c3068d066627287191c85058e10d9522821f139408787e50335043e38c945b00be1c641cc91c709ce07fc66588a9247e0b64369840f068a08ac193866f1a964a7c87b858f10aa19cc18e87af2cc60f74a2240838e32039408a81d70da6090c329902d010640aa02fd1c7088243e423292b92422107402f8b27021e066c39c8b831b962cea087c2e716721ce40b18b8080bf4ae420e84650332017c09687391afd017e0cc810f00be4ae41f293b701be11041f1839102ca0e5420084652422082409186d32402213442991cd0f86083c1eb8212841f3a6410742139d9e0452104c7391ab6316c5fd8243076616dc3699201109a214c8e687c32852083a0ccd1c724224ae420e810f02c606646e58c408333471c02f92112572100420e844107c60e441f28395276e043c0b280df02c6066433b85b704121a3490086330da60ecc4268239239a086c1078ab107ae0aec16f8337128908263278817109a21548e687af041e0f6420641999b962e6a0b1cc5d04860c24198410fa57210748e38ccd238e484460b91c708ca043c39c8ccb196e108c0cc410fa38e039202fc05f08c903f60b18fa480bf110487c91c725720f8c20e8419071e0e44176846d00be02e426f810f069a1aac10483cf01f908261048213052e0abc665864f0612089482989050c35084e1d890551fc2090c0948b2684130aac18b8a91050103f623b80fd027e090c1d896651fda0c2409481fe827f0afc10d8222821f0fd415d8337021d017e8e3844125720f8c1c782ed083211b420e813f04121ce402f93150425017e95c841d0832082439c805e8427084c11d90d1052243b211dc28b0506451a112d05b20f60a0c8454209a38e110495c83e3071e0bb420c841d0d560c9c09f8209264a03b2104c46d064e3d5410980890411084e8999169050e4382104c3bd068d062e22093f4827f1a8c337411d804203a642d80492cad034e9a585c8818f276c08e93e2815b1c44096404390d24432012c50706b9000e1ac8003004a007c021404d803e2192021c68d0e820d4408183a2804b000c210835909b6009402180ad011a01340c58346815b010c26d8421004a0d643468003015a0d1c0c5808c815b007c3a080c706a2040c19f86732361010e02180ad090e0d1a056c359011a009426d80030842034c10982270159034e210800309b60094069840900863a0c21880e9044e528c112839b05ad03a621884db084225440eb40ad8d1a084c10880ac81a71a3418282110475010e0128359003e1a343a0800306a2040c205915b01d20e82012c2a1158236f4062856300861844069938f027e20b4012896480871a341ac82a12b6a0d1c00f874106ca)) (q (ReplayFast.packedGroup 6 0x69c34c41118da201cc0f681310a8629dc2dc88c514a2044c3768110822710ec1e181890576081c0ec803b250900ce53f80730b72044c50e81e72936060c45e949d07e210b451f957129ca00cc15c8a74822711240398061140e29fc10e831514a205cc518830f02250c5610e8433081201ccb39895f0faa21e453a4173889201cc0308a07043a164c4678a4b083e0f0418c8a3702e50c3e039859714620c3c26e8a7c861f11240398061140e29fc346827f0e7a31fc50e40e7949e039c51940538d5e014a054c25101520b0a180c81b03ad0af619a833d057900a6a3e8028850300fc33781768457078c115419580e64e4c04f93b502aa299c53a8a6f0b12065439c873714fa29fc15b864d0da21c6a0cac073276a055453a859b2766065211dc281047509966c491fb04c90bb62cd83f107d20df422a42e7838a070c7b742df812e0782067c0cf022907fe0ff8072845b08b40f042d98da6098a16bc2ff01ad0b161a8915a857f16dc4ce429d8e0a45a214cd17321ea0a247c542438b724a0c32289b483a33b8c0e841e383c615f2119c3cb07521a14201420583c20c9c337820522a9052e751814a835719bc193915482eb04ac8414003800606ac091410f821e2274448412f854611048f48e2a821b10f41518419259e542401395a324120b2419c93ea82170a7417f882481330c24121801e812f138c042c4e700e501fe933831080af015c38387031f95015e7ec870b1f99014602887071c3900360068a7680a7552420c83ed066500ae04b802a8067165427793e3013215f2015c4bf0961007e00f8f4d00a600cc867802b09364332015c01f00563d32019c01f0c621c3438290c921ae015c00f8f4d219a00ae0158346803f129c8678299007a007c272834700663fac0ba8232806700f41a381b920a5007e01e849d00e601fc00f84db09ce042c086834703c2414c00181af0372409c7f58117006649840428383263623240974233a04e06bc829407b8a920d1a02bd24327ed014e0e19052805708cc01585230a52409c93390b704fa4d14864402b8466015c0d282bf24ce42dc13e86192192123c02987f71fd61d9c015807a857f01e40ec81d300a708cc02990cb261212849aa90ce85331c34864423380a6432c86b87050942433a029c48b034a014c272823321ae149c98787f30e0e204c8648a7705b614ec28381cb1fd508ce02984e3034a122c03c84790952187498f863721aa141497f87e7102608ca029c48b00f211e425481a505321f843f392a310264c3c86b861d00a618dc94090d50a0a08ce16d870b0a4614a486486fb0706409a029c48b00f211e425492a3261e435c30e80570d521abc86990d10c2a17cc31c848f0a4614a48139267216e08cc13e805321921adc93f4299891601e423c84a925fe43540d282990bf618dc98f85d921ae149c98787f310260b6c27e81dd0dc50a6635990d884af007c3a290d8846f086c3c642238bca14a41fc42159e8206c480d41f38b3600349d98a7683d3193c08a41cf8256424a0e6c49d0a7500f60a4808909c600f453e40af82fa128c2b691ec807b00f40578633011207340f480af039a0524170845b08b207cc1e283d30ce60f0c04083110112021c0e7849d094e14ec4da89a309ee15e412b84a5254202547d392b1057d00f60a480af0c6607cc10a8081078a073c9da81cd078600f41e984a3062219cc5b986d7094e3df42839186807b073c9da81cd078625a401e84a3093a129c11c900d2312141c5b74215829202bc27183c5199618cc0578149078a138c66580af02921a34253821512d2127426b83c3039a23d406180810112021c1e281cf276a16e41e982e1136a0c3c22c845b09ee15e43ba84a50d8a025411188ed1f65085605783c5039a127411c853b198107ce04480af029207340e782d903d325a424e8a77094e08e2057c215015d02f678793b28123022404382d7029207340e781a5017a16e4170873d015e024406e81e903220f5483e41e994fa0c3416f40af815e022450e40bd81120b5c0e68a77017a12743a440bd817a1be2061c1eb03d2129205ec3c1269a021c0798257094e0b5c95040af8292138c03c82c505ae021c044808103e629dc5038a5f14fa16d4203843307320c3422687d3239a387c06f8dfd1bfe1f5c3ac87d90f4e1f543c48633053208dc05783c114a102be1e48a4b0a8629d4057832f018602f418d8a6685c316e42e4849d1e2507ce0a484e30112297c0448149039e0b6453a82d70866022453e830d07320b84203844d0fae1d643ea87890fa647340e680812a6616340f98a4b14de0f042db831114a2082c253863306e20dac83342e181120b14503422f8b1e08ba16cc595094652a216bc089042a287414f82c5829201840e7810d109508560e68149058a16ec10a844505ae0b641808a3e85b30b5c0e68149039e0b140d285bb042a10b416f82d9122605f216fc5bb042a111439980dd034e128c24e84a71ff640ec89d9141229214a401242d994fe0f6c53a42d7839a05241628a5e8323064451a42c582164372160c35b203d0afe743832a85730c041ed4149811201ca09ac71900ba0abc9008135029108e61f98238842349c410842a587f60a9201fc647007d087e10f8404818f16e406342b78b1e1482109c59f042506063108180855714c471142a787d2) (ReplayFast.packedGroup 6 0x2140f0807303ba013402183270cde0ad48aa91a70d264662021c04d0086013c03989e52b6a007c04281e100e6077415a833f0ce603548d0869323610136021801f010a01cc0ee804d05c6109406295b50d0e24c41498625095101360ee80850cde0c9c0278073009a0214116804f80860d1c04281dd009e051c0838e48809f0774042804300e648fc1a3805d0cde0c9c3608673067e5162021c295010a07740219651033607fc19d804300e601740ee804f00be10f4032825304a249bc12f82af0e22105409a86d3086e0c4c1cf884d28061f348e681250536497406f8165290a53a2032c06503ba0a5c0cd808503c207ec211823f05590196032808501320782032c04300e6013c02f819b00ba007c04281e12c664dbc7fc851e809f066c021804f03ba035c02e801f010a0784181806504be0abc12d863305b2440c8a5874d04cd01960ee80d700ba02140f08303003e18cc83c808f1ff20a5a027c0430786038a021c19b010a07840ff81f1011a048c17b80b3043a05c201bc08500e6077426d8112805b02140ee8291019d007e04281dd0e76010c31080852526060400f8f47010a010c310929303ba00b48aa823f064d00b60218621005a007c042818125024a4c01b81e10606013c0dd841727724eaa027c073079a017c06b4037810a118422f813f047e0c5a00fc02d008618840428073003e00dc09b804f0c6e0ad489c80650c0a08b2032c085039e0782027c02d006e04dc00f808500e6063415a9138806f007c01680430c42021403983650c6e0ad489c84f30459007e0278065064a0214021949105220774016812d0c42060431b92930bfa007c6fb822c803f02140f0807303ba05d48ae801f22aa44f4124864d0c9e0dd401b404f80861884943808529220a440ee812d03c209a446a818d2692013c8a2915d207e457c0c086372526185c35c852d003e17ac8aa848f046219243fa406587a200b60218621010a07840ff807303ba01b40c0802d00be18dc94980bf05c63844b2e819b013e075c03281fd03e102fe0428073056a0774116915509b60c9a016c06d005a010c0a491ad017e0f0c039805d010a077426d83270cde0764899826d0e0e05da05fc0d700e6017404281e103fe042417f8251026a213492484db047a3d44122402d810a01cc15a80430302052403681a50c4223547658637031a40fc2fe82571eee451489e8289005a44e41c0915e80db03c4039806d00ba010c4708621275654d413587e5017d010e253804282db10ec8e4936a82a74a5c059413381ae02140f0830306924432047c08503c2193c0474109810a07840ee826305fe0bf2067c0cf040903c604281dd0e75038e04281dd28b902d605a801f02663dea05ac8e7051e127a021c0e300e603c402184db010a078418181dd02a602d439d8f8e816b054c04281e103fe07740398327016a22c408481d70c9a0862084c2a3010a106408288630596093495440b5810a077405a404381e2021407181e100e60774147828504f2033c0a9816d0d220c9c0b7804321820b3415a92a90212269496b416f810a07742ff92a90e7644b20b6c153010a01cc8939115217e0ad47e88ff3036a0d1c02e83c5272903c603984db010a01cc0788043056a007c0998f7b08b6038c0f081ff03ba054c0b68f73064e2a4c062805d03360d1c10d81f50c9a0b0a0b6c08503ba09cc0e19105068e01741934153810a077409cc775252504ce13882891eb903c60ee80850bfe18dc03984db0eea038c099834701e24e540558327014a45541e282b482670b9c0e18fd103723cb2078c0850bfe18dc30f861d03ba01cc26d877501c6078402e82b503ae09dc1798fd101e219348aa40f180ba07fc0ee821901e20b3a071c08503ba1cec3a740df929201ca067c4db00e5033614a80b30272035c0ff812304420bdc0f88409062a01b403983b708a21f4c3ea91cd0266037c06682b1126e066c07182de819b0c5414a81ff024608840f88409076e11443ea884f03ba04541808307019a05b4067830f02a503360ff8123052a08840f880b305ee033416f416d862a01cc71383db05a504e60ff8123044207c494b91cd0fa6064a066c171033502b60ff812280db025c000c08d03ba07843a0817303ba1d040f8808d03320af40ff80ff0496048c0398ec505aa07840ee800103360b8c08a864f22aa19bc03680cd0f063a9493583e107ca04e455e82f480033a640f0840903ba02b40ff8593043a09fc0e895ed02de05b43e987d5239a08d43c480e3000204ca125c24b011905ce0b9830501ad06ae0ee8741035506660f881ff011a048c07f819905290c5e0ee866f064e45e2180c30102290af60ff82bc833310240cc431583fe0cf2187d58f003d0c2679981b30429067e6c981c51b4502c60e49518812b19cc94681e51cd619bc04a85790afa0fdc23d80b10a6a126c24884970c1a067a058c9a30162067c37b86c304550b162a48a768577071c72242b9838601e40e3821485274cac1668603269d081e27b89b4817b02f40f6873d031207640e692c1262d07b61e1873c817b02f427295a9035706340b9c103058902f60398189017a126c4da8565276502f6039818905c202f40ec8381052504c6518830914f9044e3a0822d0355044653e8a67124e215441e88530eb2193453a81111496514451f83030c66))) (q (q (ReplayFast.packedGroup 6 0x15c42b485c909ca025c0168043094e126c02681d900ba062453b8881009d01762b88577263214d453b804f8c1e013c144827d11ae0e2c474404f9d9a149c76c404d800215c42bb849b09ae23c42538713012e1cf427281ed078a013498c80d90a6a22bc53b84c10c1e13b414288cc8087000404b84e5008601e4027863314f9013e0e088d08087000402184d7009e017425180631da21c542b883f10e260fdc2bb870b0e0e3c24786882f00bd018e1f8871307ee5a7cb43890900bf017c1c6818903920a9c053405f8e2653844d194bf029e4b7202ec7f12d3e36ba027c03d0d41010e00085710ad2172404b849d0086076424a96870dfe3b42021c71303da4a0c0874039aa4e269a016c097005a00042b885692d161722016c0010ae215dc2b485c90086128c01684d7068e139404b847b0e260fdca90804f06be52fc30980391f1a28b2027c34f0a2e1ea2021c001005a15dc2b885690b92135c1a384e5012e11ec1fd8713009e010c02e805f033e06bc1a78d8f1b761c246d784a111e24c543b4873d0a2e51bc0ad8d9f059222b202fc347038601766c9890d057606c470c828d04e639343b48e3c809f06e40de8d92809b000426b83fb11e20cca01cce4f0372382a016c0010ae20ff42bb85690b92139404b84d708f60fec389873d00721274251802d009a07dc0ae952f2672145c08b820705a2029c53b803f0bd9013638988ef297e4ac47094039868e15a42bb803911de010c28d80ea808737e40e18d8a80730d1c23d83fb07fa15c42b487130aee07dc0ae933905a228b46d981c31c9d00b609294bf01d5007e1078280802b1394000401189364c6a001c0010b36109422a8001003e010c21282a30006110436e8928800700049f9802900060f441cb801500864b64008826b0752000431593f3005200b41a3401f80024fcc014800307a20e5c00a804325b210949c4801103ca0fdc38983f1267600e41c880bb019609ac03583470e96007a01bc247006d010e00093f30052000c008826107520f1c03a8015072e017200ac001084a166c22a800100224fcc0148015001201d4038815f136900560008015125100e615183ff08f637ca00ac0010022000c9f98029002a548427b8119022e010c13584412cde0e0401c4043800216e4315862d0a7d00e600093f30052010c1a3402d809a29da008c00127e600a41a3800127e600a40088003079600e41cb802d0d6a013c930819d28823962016c00127e600a40088003079600e421282a3005a04ec7b8402d800600b439e404f9dce071c0d98f388077406c29490868073000421280390022000c9f98029072e0f1c9c480690752017201cc001002200e49f980290b72013c01d815f2a31013e000842527f900e600093f3005210941cb859b1bbe4d72016c011005a00041cb804f000200e49f980290f0a022c03486351369013e00093f30052000c1e583a9068e0e5c53b819d0df20132016c001005a4fcc014801100060f2c1d4846f072e013c02eca77033a1be4111404f80024f549f980290b36013c74493191bc6276c6e6404f800216e438993f30052166c0f284a91356276cb30827b002649b2016c49700024fcc014801100060f2c1a38397005a173430f8491033a018c4d690de809b1e740b49042805b00049f980290022000c1e583a908de0d1c38983970b3600b42dc8493009a196400d957c809b00042dc87130b36079426a84ef042652a42be801d095e01aa016c00127e600a40ce802c80230004212859b00221152021c2b9005a071418440378f1e0002008c0010022032c3c7401180024fcc014800307a20042016c21505725642008c001084a166c10080bb03ca0a8c22089b927e600a417882ef00220e4c1c683f7063e04bc2b9806f018e188a001c001084a0a8c9da843d08d648448e09655000600b4ab2921f269e14f4165402d800211ac212843d2caa4704151800319924e4c06580bb24224fcc0148347276a0e5c0f2806704c20dcc6e0806b003f4ac40d68e568007000421e965527e629fc00093f3149600049f991c114ce163c9da812524220e642358a7d2726027caab88550ffa0adca0e8a4e8003010c000802d010a0774aac400181ae07740968003015a0004072804300e648fc0cd801f04360d2c3c391cd02a5000e021802d003e0214039800303360684ada803701fe2584169403780020392001c00101ca02b400f821b010a078409483b50b51000604280010356471c0008003288602140ee873b0265000e04281dd00061cec7544003800202140818351003e02140f081dd00e61cec001904e800300b420f808500e6077400080b901de02da000c04d006e00b403982a3010a0004220818b2466030201bc02d00e6007c0d2808503c2013409582fb000100b60168073006e017c02e819b003e02b410d808503c20174039801f0006066c02781dd1d320cd41058795109e2bb4096405d83ba02140218de10059013e0ee812d010a07a40f0404d887a077404287a28087010c046402d81ae01cc26d808503c20454016819b003e07fc0ee804d03ea08dc175404d810a07740f081150cde00b40cd801f03fe37740858241013e02a410d8df4805b0454016808505ae0782016c1dd010a00b4039923f0cde0c9c042810306a24542021c449003e0694066401f852a01cc26d804f003e) (ReplayFast.packedGroup 6 0x5453e804d078a01dc02583c3019e18cc04584ef01fe0db2045c673256243c48a582851f0d01de045804d019e12a41e183c50182025c03b408b809a0f0c1e280cf012e072c08780778ce60054254928314fa4ac431983692295013611f8077011600bc0ed80e309524cacb10804d08c101de04581d90a6614bc0c481db00de01dc1aa810c8117022c0ec81db022e005400c80cf00de19cc04d80790052051494681f9055601da04dc673022e058402481070951022e11f808a809b076c0ec81871e96105c0c48019013608fc026409b83d601bc254852f0a66018c03b834303c5022e03a81d9030e39740c4804d095214cc03b801900de01b40f5852f0116005404b8115023215f455f809b1b2a53a4073408b809a12a4afd8f70809b07640c481db0ee6012403b808b029e0132045c04913461222008d4ff002a025c0d3801501161bb4008408b812e0f1400a94c50202119403391c7020600bc04594e11ef23f243858fd28117483c1f583c508ca019c04b8103082e00bc8bd870d0e16466c8d796032b9a18da008c08b238e083c1e2846500c601bc0528417241e0facb0183f1298a04040338aa5005e00442be84f50dc6015a052c705012e040c1e2870722d5022e04b81a6805f053c09b802f078a20ac05284a301e2043c057964f011502be1e28417122a022ea628d9a805f005408880eb025202bc37c823f0116025c09d80d9026200bc7d6413b829e04dc08880eb015e1be495f808b012e0424046873d2a0a1b8470a851d090a125c25082090206510c3174137827a00f40ea411180da025c065805b0e7903ae4b180af829e025c3bf83c10e7a02bc4154069802a0ae4034849d01d60b12034d5910429007e0338069003d015e7bc805680a7083c029401987d2006207ec117008e005a078c06d02860b72072d53925020f1407e40d381a6152405483472a720f1441540d38a8615241a38a73022227fa029c1a7256246ba022d3e50832118c1f68137066623ac2fc843b08ca0f349d5801500a64c6494984a1093617643ba80d3018e02b42b686e901ca01140e581a7041e29dc87e80f104de456209bc41908c610ec23293e5002a0f141a38097262a4c64253849b01a606740d3821e804f04dc09d8419002a10f401382a32a1204fc962953c827f0a8c21e94ff258a284209dc419026e005415195a305922a346da4137802a040209ac40711b904ce277961a803b0c8400e412d826604b48d3869322a904ce8cc812d825a1a3c1b7412da33a1a448a7412b87de483c1c34129801a083c091c073021104769fb87e31ec63d6207ec82b2b9903c68198529223902f6253806f0112025c06380bd1b2a00f4073ca7d0202040c0d3863322d63f3c1d380e7141d01fe25180b1012e129c03780c7047e00f40408089242219bc53e803f01e2471c319807f22d21c1c140407f80fe268c35f815681e319cc958893c810f01bc0c180dc806b0ac433780d901f9009604384a3007a148c0d2849d094e03c40e48025023a460c84d90090a0e00d416d8811248a1dec23f85f7025217cc8749387231a0c9416383791f6104760d28523007a128c0e4870d004b45848b18025200103c6253849d007a0754078938b024604748b141298252460c2fa918e825317c42f7918482471c3409640f1894e127401e90a30946048c000849d007a04ac0944001893a000425280e90aee03c429d803d03aa025c11f84a7018602c424192c105524c2c097860d0e5219bc8ca873c825f0d4c9af4129893a00f42539163050644fa091c49d0002129407484f50aee14ec25184a7018602c401e81230252458c138911b09064b041c482a9232e04b6385918e825304a424e803d02571c3413a91108253127400084a501d213d42bb853b0946030c058803d09064b041c482a9232e1c3408e4123893a129c01e90a2816301bc27780b101c904763849164823352dc12c404f809e07ac90341158e4a19bc760810b80de042a089c4072bd9043e27780e4809b13bc037804d021b191486f410b80da06a2084c29f1439041e29980768183030446d80b88003081c00040298052000207fc243000103c61708000815f02bc00040ef83e60002075d661000103a64da800081cb47b400040e3844a0002030c0610001037e764800081a7034c00040d7823a000206ac0e90001033e1e98000819b05f400040cba7660002063c9830001031645380008183260400040bf90a2000205dc995000102e642d8000816f595c00040b3ace20002056c509000102a6b2d8000814f5954000408f9b620002046d4f30001022ea3e8000810b36840004079a726000203ad441000101ce9e6800080df16e4000406d8b2a0002035c5bb000101a639c800080cf1cdc00040658b920002031c5c70001017e2e2800080bb166c000404f8b2e0002026c0010b2a3b92021c999000100b652182a0803300042b484d7012e139401680191cd2010c08187130cde013a021c3f1012e1c5c1fd871505de0bd490f892c803300040268569005a1154100804109ca025c26b871301760bb400c80431e4635e40864019800215a42b885c9012e1c4c39e80010ad215c41fe857709ca00b422a809709ae11ec1fd871305964ce40008029020606540d38a590031013e0d38a2d1e2901361f8802d21f2010e00087130ae215a448b402d8002)) (q (ReplayFast.packedGroup 6 0x54012807314a100b600a809714fa237c3ec883d0c660ee411f8055005a0b349958daa80ab005404b8a7d0c8e1a7a029c015057e29b2028c347002a281c1598a50809f153c1a3404d87be281a025c1830001012600a8a7e803f1ffc00f4047834a08ca022c21d0269010e10e814a807f0874089403d80da52ea012c015008a009a00bc0b70172121424b86e7002d004624b8016801b00540378a77001a1524008400d802a003401f401f83be1644255801f0a4a1f3a006c015004a03dc037803d001a025c03585ab02123de41068799239a1edc3e98042804b005404b802514f901162198a5e804b005452f8015047e299c012804500d601bc01e800d021229dc2d585710ada3bb452880551496150c7a783af14ea1f543eb81350f121d6418d81250c663bf406f4025802a0114035806f007a00340848a31049e0092022c01500de00f40068a06800300040ec4043802a01ac7bc8a5f14fa069c1728a3e807f01ac50e403d802a0d1c03782c48077111403581e705f217a41f283fb045500e600a8a06805300545054027802a2872012c23f14cd007e25584d0802f04cc074401180120d1a000c23f002e129c01e81d5103a1dcc01e81d5103a4e2c02886bd0186020400887a1258218ac13583850712007c058812f0002020a00fc03d03aa20749c5808914ee127401d82c10516405a00bc009002e022400cc0610012042200bc08900d615d4039803d093a00642918016803301ac04b80dd00e615d400484a7007a29dc0e686ed0032007c1868190803f025c0d386550e1a452200cc09714f9004600c801100d615d2008c08901de0024008849d021229dc84f85292049006604480190012025c048801f094e3a2a00fc00901de042200cc0730012025c048801114ee127400bc6f90012025c3a482230476112c0c84011804a032c2458d1280130044044809714fa00249b591c70832005c518400980120044044820f0df2006404b81a70206007c0808f791fa9007e008803d00121be4044820f012e00640d3810322b2258c53e800d00d602cc21f8e4b039211747da9013083207bc51882ff13f100660088089007a484451894ff012e022453e8017a6de02645254011805200640048017003e004402580150df2083c08e4019802e002437c8011004e031c00f8029003200e40f380b3011e10fc0bf817911f239bc793820905d21d3402483ff03b6116c0a64039807200461e280108073002401492e1002a29dc00b823f0df2007c025803900c600fc021823b04720a1c77d404380e201f201fc027018e005c00f800903b6074c0b58071250e068c2e6874d023e262a01cc029004e031c06686730299009e00b802900121be401383c5007e017c01c81d3029a010c94394430e9a10f40534043805200fc02f8027078a25d201fc497003d009e02f8464802f0f0c232805f003e0f0c0ed91ff238e01240ec811702c2143c0368185002e4dac20c8d9907d22a9400a893500e610ec04b804f0a264ce406c9273013a040c01f8026803f00a4254800925c2007c1e19317092a05b200fc0290952002402180150df2011421e8211054608fc00f404580121be401484a925c2005404b8103041e01140d38f9304f244aa022c6f9020600540d391588087002401480150952025c23283c3047e25a4021843d0206069c10791b28087002404b80a708c60f9420c80f50cde040c0968a7c807300a4071814c806b177c2e74029801200d400a85650ada01940638a77012e00a41e283c312d2039424d823f0942046c01c84fb0a3a072c7e8823b1df6007c107826f050a04149d58f6a80731744a804029847e0764004803503b6144400a8029083248449b5845d0df210fc07d805680530764004803503b6144400a856d018e025c337803f005203b201ac009012e00a401c83c3126a0054006936b02da10640c0823f14620a043838034807308fc014804300c600a40218097008a18dc2eb8047241e17643b0806700be025c00a8019007204ac2be84b1001636d403f404780120fbc1f88459087e076c0ec81170346018c02f823f2cfd011604b80290086019c07285cd0bfa17fc00a80630a2e011422c96210099011628b8009001a483c02381bf014209acad981368087025c2328015078a128402285fb01520134231804307ca09549d5404d815a025c98a8009087a014a022c097047e12840048015001a18dc3b08043087e01146d3808501a629da021c465012e4c542508009002a0f14053846301ca0f9405482f100a500a630e8009012e03cc31b4027834e0a62004c04d019e0024036802f09de126c250803900861af405c4009802a01dc0268097094e002401383c3078a08fc067806f00ba01e420d80ef0052116404a4077809a025c2538027078a0f0c03b80091b6a033c03f40778c421da413595b303a5002604b804d004e0f141e184a7019e002403b939500fe1da4188407f9216011a03bc097009a009c1e2890b094e033c0828ad1262a4ac40d3912922ae09e47c84047a5620cb2013c04d012e129c11f80cf03b61284072813900fe18743108027008e01dc0764027809a01fc31084a7004e02ac05a4027809a01fc30e8097019e129c0728d952422009c02b407f809a025c31b85ff094e07640c481bf016901de53e8a670c9a1fbc6b6404d809a01fc05e404d812e) (q (ReplayFast.packedGroup 6 0x27ca138a6e800f025c00a80010006019c53f800514961b4c11f8a670b1e29f4326872310a61f0c004834702c6225450e8a5129460b12002c015012e08fc5338a7d0002000c0338a7f0c9a06548e38a07124e215441e863300621a7c1148411040628fc33a843d24220a8c73b87751421000e00a800314ea0004004804e800700340664001802a297c00a8023002a00041a382c5001a005400184ef000a124429a86f314a1001603a809708921cf40068097000e1c4c277806d0002112403a800f001615f40f58011261a0012008c0b701aa02e40c78010800b025c00a823f14ce29f400286511d8228c2005c097001a005403684490002003c11f8075000e1c4c2778347077629f4533857b0016541400b87270042190c08c8013032e063c4b3804101fa0b440268a3080270034421837700d1003e00a800d089201d4003871309de01b411f81e5085215f400580c500420464a5792c71cd600dc0c78e668017025c277863d007a4c3400e4007802a2944001c015047e00041a38a67085e007c53b80070032003c00181410036002c70a9505007219e4525400b801a00541b1801f14ee0064003823f000213bc00d802701c2000c0a0871303ce15f42eb84b10016004c08780b90dc21b9a009c097001a00541b18449003e29dc0038019000608fc000834709de038438981e70afa175c55f801b092214d490b882f0076069c30e84a3008e004c3708024804f00342778843299214da00dc097001a005400f8a77000e00640078003047e00041a384ef084e079c07082a50bbe176406b86db016e0504389801b02b2398c22281a72442084c25084a30026009638490ab03863e42009d0a103863e12001c0150892007c53b80070032003c1b18001004e27bc001844703ca109c277871301c208fc01285df0db6084c27c800d0afa0a94258822b0902004c9314027802a00041a383bb143a059c5038a6f0b6e0112012c4ef13de003400181e5084e1c4c070823f054a0324a3b400f801a005404b8a3114fa08fc533830b085e00041a383bb11261f6441e83df0892007c53b801909de001c38980e1001e0d8c01c81e513de15f41e5869f0c62009431e803d0cd90096214829d018a05dc99485d7005648c200cc0150045001e04b8015047e00041a38a7d14ce00640038f0310b21f744c88221143a025c00a844914fa08fc00083470032299c0038f0310b21f740a88991044200941b1802700a1009600a89ff004e2faa003c015000e29ca00cc097002a10bc53e802514620c2c00c8048804b025c0068015047e112400f8a770052079c08584ef00da10bc000834714fa299c01380251e06006442c83050fba3c8c0a8857d13f20a8c222821701f22afc769803501a9009600a801f14ee003c217823f00020d1c5338a050b223bc40a88a490faa00943fd810f08f250245364029812e0054224801f14ee003c11f8001068e0eec53e8a67005a28c40148f65036e494c3ea87890ff6213c7818a1b140a059c02285910636156c09284b708f2043a016c097002a10bc0008347077629f4185889300321f4c0168a1a8053005404b823f085e00041a38a7d14ce00bc781801910b20c143ee8991044200a46dc8002805f005400083471436088403191b90fa600b68e68052804f025c39e80ba8047001c53a400f812e005411f8a6714fa19445188007003e29dc2178001068e008c0138a4b14ea19e45038003028228fc50e8305001d009e04b8015047e299c53e864d14fd009600a800714e608fc000834714ce04940aa8a05044e39ec0a84023812e005411f8a6714fa1934003864714fe0054a828a74803f000403d4019802a025c11f8001068e0eec53e822f14cd001e0278001802a00040398a51012e00540008449000e1c6439e8033011a0192003c097002a00040398a7d000e29dc45e8087034e28fc18292771dbd001e04b801500020174203807314fa08fc53385230f3a1be40038a3f18661f6c5378103034e16cc790801e800f005453f8001000e292c017806a800f025c0068015000208fc53782090aea01745338a7d064a150c0bd8a751462121406d82130045000604b8015003211240308a7d047e299c50e8109140e093c518802700020e941d78a51000e292a000c097002a11240308109140e08fc5338a7d143a018c01f87d50f120c6c000824f1462009c00c80251496001c52888b314ee016c0168a74804b025c00a844900c20424503823f14ce29f450e8063007e1f543c4831b024a1f5c3ac87d9107a1f4c8e6802504ba028c443953314ea29bc2db83610086059402c81270096172c53b404b801a18240874027812e005411f8a6714fa048453f4019812e005453e8019060a28fa00cc015003201742038449004a114c74b87d280330054224801880030054224806100aa0a7c00a8055089201840848449004e01cc02b83c9012e00540398061047e00040258071041e1be405f8103034e45ea013c02f004e017c025806e80e3175404981da80df0054032405f801a025c00a8027047e1124030802f00be018c739806b04ca294451f8103034e3b7a035c015117a01960688a7680c7025c00a830d14f9017e00a8055089201840914055812e005411f809f14fa299c02a805d061a097202ec015089201845034057802a0e941d78a0d00e6290202ac449085e) (ReplayFast.packedGroup 1 0x25c00a823f14ce0004001806714fe163c53e864d000a292c369872310aa1ff40038a0700f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32353 : (runProg 6 (evenMask 217) (s32353,get4 s32353 0) p32353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32353 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,Z7239,(R u1 Z4 1)⟩,⟨(R Z721 u80 80),(R Z4763 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,(R Z5423 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2553 113),Z6194,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4032 u8 8),(R (R Z7432 u80 80) u88 88),(R u100 Z176 100)⟩,⟨(R u20 Z999 20),Z4904,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1737,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1737,Z1737⟩,⟨Z2820,Z6396,Z2820,Z2820⟩⟩,⟨⟨(R Z350 u103 103),Z4206,(R Z7567 u88 88),(R Z350 u103 103)⟩,⟨(R u20 Z1206 20),(R (R Z5056 u63 63) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2144,(R (R Z5724 u63 63) u127 127),Z2144,Z2144⟩,⟨(R u60 Z3054 60),Z6654,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z544,Z4534,(R Z7732 u64 64),Z544⟩,⟨Z1395,Z5188,Z1395,Z1395⟩,⟨(R u45 Z2330 45),Z5875,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3420,Z6836,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7303 u80 80),(R u65 Z31 65)⟩,⟨Z783,(R Z4800 u8 8),Z783,Z783⟩,⟨(R u93 Z1532 93),Z5452,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2605 113),(R Z6246 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z4070,(R Z7475 u80 80),Z255⟩,⟨(R u29 Z1057 29),(R (R Z4936 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5603,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2867,(R Z6446 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z452 65),Z4316,Z7620,(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),Z5097,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),Z5745,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3182 u64 64),Z6695,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z563,(R Z4625 u103 103),(R Z7841 u64 64),Z563⟩,⟨(R u20 Z1418 20),Z5228,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2362 109),Z5986,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3472,Z6948,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,Z7344,(R u65 Z66 65)⟩,⟨Z883,(R Z4826 u8 8),Z883,Z883⟩,⟨(R u93 Z1590 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2719 113),(R (R Z6303 u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4114,Z7497,Z285⟩,⟨Z1119,Z4980,Z1119,Z1119⟩,⟨Z1957,(R (R Z5642 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u113 Z2928 113),(R Z6486 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,Z4362,(R Z7656 u88 88),Z492⟩,⟨Z1342,Z5132,Z1342,Z1342⟩,⟨(R u44 Z2243 44),(R (R Z5806 u63 63) u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3314 u127 127),(R Z6782 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z582,(R (R Z4690 u63 63) u127 127),Z582,Z582⟩,⟨Z1442,(R Z5260 u103 103),Z1442,Z1442⟩,⟨(R u44 Z2442 44),(R Z6026 u64 64),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3564,(R (R Z7081 u64 64) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u8 8),(R (R Z7410 u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z979,(R Z4869 u8 8),Z979,Z979⟩,⟨(R Z1655 u80 80),Z5523,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2776,Z6352,Z2776,Z2776⟩⟩,⟨⟨Z314,(R Z4160 u103 103),Z7517,Z314⟩,⟨Z1167,(R (R Z5028 u63 63) u127 127),Z1167,Z1167⟩,⟨(R u104 Z2072 104),Z5675,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2991,Z6548,Z2991,Z2991⟩⟩,⟨⟨Z510,Z4422,Z7688,Z510⟩,⟨Z1359,Z5163,Z1359,Z1359⟩,⟨(R u45 Z2312 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z6808,Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4736 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5290 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),Z6106,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R Z7191 u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7259,(R u65 Z19 65)⟩,⟨Z745,(R Z4769 u8 8),Z745,Z745⟩,⟨(R u29 Z1504 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),Z6214,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7438 u80 80),(R u100 Z185 100)⟩,⟨(R u20 Z1003 20),(R Z4913 u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1763,(R (R Z5576 u63 63) u127 127),Z1763,Z1763⟩,⟨(R (R Z2837 u103 103) u127 127),Z6406,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4224 u103 103),(R Z7575 u88 88),(R u104 Z383 104)⟩,⟨(R u20 Z1214 20),Z5064,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u44 Z2152 44),(R Z5728 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6664,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z548,(R (R Z4551 u63 63) u127 127),Z7757,Z548⟩,⟨Z1404,Z5209,Z1404,Z1404⟩,⟨(R u45 Z2334 45),Z5962,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z6873 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,Z7311,(R u1 Z36 1)⟩,⟨Z790,(R Z4806 u8 8),Z790,Z790⟩,⟨(R u93 Z1536 93),Z5459,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2615 113),Z6270,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z4080,(R (R Z7482 u64 64) u80 80),Z267⟩,⟨(R u93 Z1082 93),Z4960,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5618,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u104 Z2872 104),(R Z6456 u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z471,Z4333,Z7627,Z471⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨(R u44 Z2198 44),(R (R Z5752 u63 63) u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3199,Z6748,Z3199,Z3199⟩⟩,⟨⟨Z567,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7846,Z567⟩,⟨(R u60 Z1423 60),Z5238,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2381,Z5994,Z2381,Z2381⟩,⟨Z3527,(R Z6977 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7386,(R u65 Z70 65)⟩,⟨Z908,(R Z4836 u8 8),Z908,Z908⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2736,(R Z6312 u80 80),Z2736,Z2736⟩⟩,⟨⟨Z289,(R (R Z4120 u63 63) u127 127),(R Z7501 u88 88),Z289⟩,⟨(R Z1142 u88 88),(R (R Z4990 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,Z5648,Z1968,Z1968⟩,⟨Z2942,(R (R Z6492 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z498,(R (R Z4368 u63 63) u127 127),(R Z7674 u88 88),Z498⟩,⟨Z1346,Z5139,Z1346,Z1346⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5812,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3318,(R (R Z6792 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z593,Z4696,Z593,Z593⟩,⟨(R (R Z1461 u84 84) u124 124),Z5264,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6048,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3574,Z7124,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3990 u8 8),(R Z7418 u80 80),(R u65 Z118 65)⟩,⟨(R Z985 u84 84),(R (R Z4876 u8 8) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2781,Z6362,Z2781,Z2781⟩⟩,⟨⟨(R Z321 u8 8),Z4170,Z7533,(R Z321 u8 8)⟩,⟨Z1186,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1186,Z1186⟩,⟨(R u104 Z2076 104),(R (R Z5692 u63 63) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2996 u124 124),Z6560,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z519,Z4462,Z7718,Z519⟩,⟨Z1370,(R Z5168 u103 103),Z1370,Z1370⟩,⟨(R u109 Z2316 109),Z5848,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3363,Z6815,Z3363,Z3363⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4740 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5296,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2521 113),Z6126,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,Z7202,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,Z7285,(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R Z4773 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),Z5438,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2578 49),Z6222,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z218,Z4052,(R Z7442 u80 80),Z218⟩,⟨(R u20 Z1007 20),Z4922,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z1799 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2844,Z6416,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z408 1),Z4236,Z7579,(R u1 Z408 1)⟩,⟨Z1254,Z5068,Z1254,Z1254⟩,⟨Z2172,Z5733,Z2172,Z2172⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6672 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z555,Z4596,Z7785,Z555⟩,⟨Z1409,Z5215,Z1409,Z1409⟩,⟨(R u45 Z2338 45),(R Z5970 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3458,Z6878,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R Z7320 u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5473 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2628,Z6282,Z2628,Z2628⟩⟩,⟨⟨(R Z271 u8 8),Z4094,(R Z7486 u80 80),(R Z271 u8 8)⟩,⟨Z1095,(R (R Z4965 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R (R Z5624 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u104 Z2880 104),(R Z6472 u88 88),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z478,(R Z4340 u103 103),(R Z7637 u88 88),Z478⟩,⟨Z1328,(R (R Z5114 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2231,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2231,Z2231⟩,⟨Z3209,(R Z6763 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u44 Z574 44),Z4660,(R Z7850 u64 64),(R u44 Z574 44)⟩,⟨(R u20 Z1427 20),Z5243,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2386 45),Z6010,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3533,Z7003,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R Z7398 u80 80),(R u1 Z89 1)⟩,⟨(R Z930 u84 84),(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1629 u64 64),(R (R Z5498 u63 63) u127 127),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2750,(R Z6334 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z293,Z4132,(R Z7507 u88 88),Z293⟩,⟨Z1146,(R Z5004 u103 103),Z1146,Z1146⟩,⟨(R Z1998 u40 40),(R Z5655 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z2958 60),Z6512,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z502,Z4396,(R Z7678 u88 88),Z502⟩,⟨Z1350,Z5143,Z1350,Z1350⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3323,Z6796,Z3323,Z3323⟩⟩,⟨⟨(R Z612 u80 80),Z4716,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5278,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2508 113),Z6058,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7165,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3998 u8 8),(R (R Z7422 u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z991 20),(R Z4884 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2785,Z6380,Z2785,Z2785⟩⟩,⟨⟨Z331,(R (R Z4186 u63 63) u127 127),Z7554,Z331⟩,⟨(R Z1196 u88 88),(R (R Z5041 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z5703,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3041,Z6578,Z3041,Z3041⟩⟩,⟨⟨Z530,(R (R Z4468 u63 63) u127 127),(R Z7722 u64 64),Z530⟩,⟨Z1383,Z5173,Z1383,Z1383⟩,⟨(R u109 Z2320 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3376,(R Z6823 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z692,(R Z4749 u8 8),Z692,Z692⟩,⟨(R u93 Z1492 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),Z6155,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,Z7210,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7295 u80 80) u88 88),(R u65 Z27 65)⟩,⟨Z776,(R Z4779 u8 8),Z776,Z776⟩,⟨(R u93 Z1528 93),Z5443,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),(R Z6236 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4062,(R (R Z7452 u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u20 Z1015 20),Z4931,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u100 Z1848 100),Z5596,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2862 u64 64),Z6434,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4250 u63 63) u127 127),(R Z7587 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5089,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),Z5739,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3158,Z6680,Z3158,Z3158⟩⟩,⟨⟨Z559,Z4608,(R Z7836 u64 64),Z559⟩,⟨Z1413,Z5220,Z1413,Z1413⟩,⟨(R u109 Z2358 109),Z5978,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3464,(R (R Z6934 u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R Z7337 u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4819 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5479,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),(R Z6296 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z4100,Z7490,Z277⟩,⟨Z1111,Z4975,Z1111,Z1111⟩,⟨(R Z1946 u40 40),Z5633,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2895 49),(R Z6479 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4353,(R (R Z7642 u64 64) u88 88),Z486⟩,⟨Z1335,Z5125,Z1335,Z1335⟩,⟨(R Z2238 u108 108),Z5800,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3310,(R Z6778 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4671 u63 63) u127 127),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5249,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2409 109),Z6018,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3542,(R Z7069 u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R Z7405 u80 80),(R u1 Z99 1)⟩,⟨Z934,(R Z4854 u8 8),Z934,Z934⟩,⟨Z1639,Z5504,Z1639,Z1639⟩,⟨Z2769,(R Z6342 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z297,Z4145,(R (R Z7511 u64 64) u88 88),Z297⟩,⟨Z1154,Z5008,Z1154,Z1154⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5659,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2965,Z6528,Z2965,Z2965⟩⟩,⟨⟨Z506,Z4406,(R Z7683 u88 88),Z506⟩,⟨Z1355,(R Z5157 u103 103),Z1355,Z1355⟩,⟨(R u45 Z2300 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3333,Z6804,Z3333,Z3333⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4731 u63 63) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),Z6082,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,Z7170,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,(R Z4022 u8 8),(R (R Z7428 u80 80) u88 88),Z141⟩,⟨(R u20 Z995 20),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨Z2793,Z6388,Z2793,Z2793⟩⟩,⟨⟨Z343,Z4195,Z7559,Z343⟩,⟨Z1200,Z5047,Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z5719,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6588,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z539,(R (R Z4512 u63 63) u127 127),(R Z7726 u64 64),Z539⟩,⟨Z1391,(R (R Z5182 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u109 Z2324 109),Z5864,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3412,Z6829,Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z4754 u8 8),Z715,Z715⟩,⟨(R u93 Z1496 93),Z5308,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2549 113),(R Z6176 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,(R Z7232 u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7243,(R u1 Z5 1)⟩,⟨Z722,(R Z4764 u8 8),Z722,Z722⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2554 113),Z6200,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,(R Z4036 u8 8),(R (R (R Z7433 u64 64) u80 80) u88 88),Z178⟩,⟨(R u20 Z1000 20),Z4906,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u100 Z1749 100),Z5566,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6398 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4210,(R Z7572 u88 88),(R Z351 u103 103)⟩,⟨(R u20 Z1208 20),Z5058,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2145,(R Z5725 u103 103),Z2145,Z2145⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6656,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z545,Z4538,Z7735,Z545⟩,⟨Z1396,(R (R Z5189 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z5954,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,(R Z6838 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7305 u80 80),(R u65 Z32 65)⟩,⟨Z784,(R Z4802 u8 8),Z784,Z784⟩,⟨(R u93 Z1533 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2612 113),Z6250,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z4071,(R Z7476 u80 80),Z256⟩,⟨(R u93 Z1070 93),Z4955,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5604,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2868,(R Z6450 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z455,Z4318,(R Z7622 u64 64),Z455⟩,⟨Z1304,Z5098,Z1304,Z1304⟩,⟨Z2189,(R (R Z5746 u63 63) u127 127),Z2189,Z2189⟩,⟨Z3183,Z6696,Z3183,Z3183⟩⟩,⟨⟨Z564,(R Z4628 u103 103),(R Z7842 u64 64),Z564⟩,⟨Z1419,Z5230,Z1419,Z1419⟩,⟨(R u109 Z2363 109),Z5988,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,Z6956,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7351,(R u65 Z67 65)⟩,⟨(R u20 Z894 20),(R Z4827 u8 8),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),Z5488,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2726 113),(R Z6306 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z4116,Z7498,Z286⟩,⟨Z1120,Z4984,Z1120,Z1120⟩,⟨Z1960,Z5643,Z1960,Z1960⟩,⟨(R u113 Z2933 113),(R Z6488 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4364,(R Z7658 u88 88),Z495⟩,⟨Z1343,Z5133,Z1343,Z1343⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5807,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6787 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4691 u63 63) u127 127),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1445,Z5261,Z1445,Z1445⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6028 u64 64),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3566,(R Z7106 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u8 8),(R (R Z7411 u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z980,(R Z4872 u8 8),Z980,Z980⟩,⟨(R (R Z1656 u80 80) u88 88),Z5526,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2777,(R Z6354 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z315,Z4162,Z7518,Z315⟩,⟨Z1171,(R Z5029 u103 103),Z1171,Z1171⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5679 u63 63) u127 127),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2993 u124 124),Z6550,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z511,Z4426,Z7699,Z511⟩,⟨Z1360,(R (R Z5164 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z5843,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,Z6812,Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4737 u8 8),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),Z6114,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,(R Z7197 u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,Z7280,(R u65 Z20 65)⟩,⟨Z747,(R Z4770 u8 8),Z747,Z747⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z6216,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z7439 u80 80),(R Z188 u84 84)⟩,⟨(R u20 Z1004 20),Z4915,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1765,Z5577,Z1765,Z1765⟩,⟨(R (R Z2838 u103 103) u127 127),Z6410,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4226,(R Z7576 u88 88),(R u104 Z386 104)⟩,⟨Z1216,(R Z5065 u103 103),Z1216,Z1216⟩,⟨Z2156,(R Z5730 u103 103),Z2156,Z2156⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6666,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z550,(R (R Z4552 u63 63) u127 127),(R Z7762 u64 64),Z550⟩,⟨Z1406,Z5211,Z1406,Z1406⟩,⟨(R u45 Z2335 45),Z5964,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3454,Z6874,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,Z7315,(R u1 Z37 1)⟩,⟨Z793,(R Z4808 u8 8),Z793,Z793⟩,⟨Z1552,Z5460,Z1552,Z1552⟩,⟨(R u113 Z2616 113),Z6272,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4087,(R Z7483 u80 80),(R Z268 u8 8)⟩,⟨(R u93 Z1083 93),Z4961,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),Z5620,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u104 Z2874 104),(R Z6458 u88 88),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z472,Z4334,Z7628,Z472⟩,⟨Z1322,Z5106,Z1322,Z1322⟩,⟨(R u44 Z2199 44),(R Z5790 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3206,(R Z6749 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7847 u64 64),(R u44 Z569 44)⟩,⟨(R u20 Z1424 20),(R Z5239 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2382,Z5996,Z2382,Z2382⟩,⟨Z3528,(R Z6979 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7390,(R u65 Z71 65)⟩,⟨Z926,(R (R (R Z4837 u8 8) u63 63) u127 127),Z926,Z926⟩,⟨Z1623,(R (R Z5493 u63 63) u127 127),Z1623,Z1623⟩,⟨Z2743,(R Z6326 u80 80),Z2743,Z2743⟩⟩,⟨⟨Z290,Z4122,(R Z7502 u88 88),Z290⟩,⟨(R Z1143 u88 88),Z4991,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,(R (R Z5649 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2946,Z6494,Z2946,Z2946⟩⟩,⟨⟨Z499,Z4370,(R Z7675 u88 88),Z499⟩,⟨Z1347,(R Z5140 u103 103),Z1347,Z1347⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z5813 u63 63) u127 127),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3319,Z6793,Z3319,Z3319⟩⟩,⟨⟨Z594,(R (R Z4705 u63 63) u127 127),Z594,Z594⟩,⟨(R Z1462 u124 124),Z5266,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2505 49),Z6050,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7125,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3991 u8 8),(R Z7419 u80 80),(R u65 Z125 65)⟩,⟨(R Z986 u84 84),(R (R Z4878 u8 8) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2782,Z6366,Z2782,Z2782⟩⟩,⟨⟨(R Z323 u8 8),Z4172,Z7537,(R Z323 u8 8)⟩,⟨Z1192,Z5036,Z1192,Z1192⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5693,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R Z2998 u124 124),Z6564,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z522,Z4464,Z7719,Z522⟩,⟨Z1380,(R Z5170 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2317 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,Z6816,Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4742 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,Z6130,Z2522,Z2522⟩,⟨Z3641,(R Z7203 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,Z7288,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R Z4775 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),Z5439,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2579 49),Z6224,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4054,(R (R Z7443 u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1008 20),Z4926,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1800 100),Z5587,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2847,Z6426,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z415 1),Z4238,Z7582,(R u1 Z415 1)⟩,⟨(R u29 Z1255 29),Z5069,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,Z5734,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6674,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z556,Z4600,Z7789,Z556⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R u45 Z2339 45),(R Z5972 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3460,Z6879,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,Z7330,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4814 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5474,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6284,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z273 u8 8),Z4095,(R (R Z7487 u64 64) u80 80),(R Z273 u8 8)⟩,⟨Z1101,Z4966,Z1101,Z1101⟩,⟨Z1924,(R Z5627 u103 103),Z1924,Z1924⟩,⟨(R u104 Z2883 104),(R Z6474 u88 88),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z482,Z4342,(R Z7638 u88 88),Z482⟩,⟨Z1329,(R Z5119 u103 103),Z1329,Z1329⟩,⟨Z2235,Z5796,Z2235,Z2235⟩,⟨Z3304,(R Z6764 u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u44 Z575 44),Z4666,(R Z7851 u64 64),(R u44 Z575 44)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5245,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2393 45),Z6012,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3534,Z7022,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R (R Z7399 u80 80) u88 88),(R u1 Z90 1)⟩,⟨(R Z931 u84 84),(R Z4850 u8 8),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1630 u64 64),Z5499,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2754,(R Z6336 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z294,Z4134,(R Z7508 u88 88),Z294⟩,⟨(R Z1147 u88 88),Z5005,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1999 u40 40),Z5656,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z2959 60),Z6514,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z503,Z4398,(R Z7680 u88 88),Z503⟩,⟨Z1352,Z5144,Z1352,Z1352⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5826 u103 103),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4718 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5279,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),Z6062,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,Z7167,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u8 8),(R (R Z7423 u80 80) u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z992 20),(R Z4887 u8 8),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5538,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2786,Z6382,Z2786,Z2786⟩⟩,⟨⟨Z332,(R (R Z4187 u63 63) u127 127),(R Z7556 u64 64),Z332⟩,⟨(R Z1197 u88 88),Z5043,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3045,Z6580,Z3045,Z3045⟩⟩,⟨⟨Z531,Z4469,Z7723,Z531⟩,⟨Z1388,(R (R Z5177 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u109 Z2321 109),Z5858,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,(R Z6824 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z694,(R (R (R Z4750 u8 8) u63 63) u127 127),Z694,Z694⟩,⟨(R u93 Z1493 93),Z5303,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),Z6156,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3647,Z7222,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7296 u80 80),(R u65 Z28 65)⟩,⟨Z778,(R Z4782 u8 8),Z778,Z778⟩,⟨(R u93 Z1529 93),Z5448,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2602 113),Z6238,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4063,(R Z7455 u80 80),(R u65 Z239 65)⟩,⟨Z1042,Z4932,Z1042,Z1042⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5599,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6438,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4251 u63 63) u127 127),Z7599,(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5091,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),Z5741,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3179 u64 64),Z6682,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z560,Z4614,Z7838,Z560⟩,⟨Z1414,(R (R Z5221 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z5980,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3465,(R Z6941 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7339 u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4821 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2708 113),(R Z6298 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z4102,Z7491,Z281⟩,⟨Z1114,Z4977,Z1114,Z1114⟩,⟨(R Z1948 u40 40),Z5634,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2901 49),(R Z6480 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z488,Z4354,(R Z7648 u88 88),Z488⟩,⟨Z1336,(R (R Z5126 u63 63) u127 127),Z1336,Z1336⟩,⟨(R Z2239 u108 108),(R (R Z5801 u63 63) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6779 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z579,(R (R Z4672 u63 63) u127 127),Z579,Z579⟩,⟨(R u60 Z1432 60),Z5256,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2412 109),Z6020,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3543,(R (R Z7070 u80 80) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R Z7406 u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z941 20),(R Z4855 u8 8),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1645,(R (R Z5505 u63 63) u127 127),Z1645,Z1645⟩,⟨Z2773,(R (R Z6346 u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z298,Z4146,Z7512,Z298⟩,⟨Z1155,(R (R Z5011 u63 63) u127 127),Z1155,Z1155⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5661,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2978,Z6534,Z2978,Z2978⟩⟩,⟨⟨Z507,Z4414,(R (R Z7684 u64 64) u88 88),Z507⟩,⟨Z1356,Z5159,Z1356,Z1356⟩,⟨(R u45 Z2303 45),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R Z6805 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4732 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1476 29),(R Z5285 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2513 113),Z6084,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R Z7173 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4024 u8 8),(R (R Z7429 u80 80) u88 88),(R (R Z163 u8 8) u36 36)⟩,⟨(R u20 Z996 20),(R Z4899 u8 8),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1734 u36 36),(R (R Z5558 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2797,Z6390,Z2797,Z2797⟩⟩,⟨⟨Z347,Z4196,(R Z7560 u64 64),Z347⟩,⟨(R u20 Z1202 20),Z5049,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2133,Z5720,Z2133,Z2133⟩,⟨(R Z3049 u124 124),Z6592,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z541,Z4518,Z7728,Z541⟩,⟨Z1392,Z5183,Z1392,Z1392⟩,⟨(R u109 Z2326 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,Z6833,Z3413,Z3413⟩⟩,⟨⟨(R Z718 u80 80),(R Z4755 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2550 113),Z6178,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,(R Z7234 u88 88),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7245,(R u1 Z8 1)⟩,⟨Z724,(R Z4766 u8 8),Z724,Z724⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),Z6210,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4042 u8 8),(R Z7434 u80 80),(R u100 Z180 100)⟩,⟨(R u20 Z1001 20),Z4907,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1753 100),Z5567,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2835 u127 127),(R Z6402 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4218,(R Z7573 u88 88),(R Z352 u103 103)⟩,⟨Z1210,Z5059,Z1210,Z1210⟩,⟨(R u44 Z2150 44),(R Z5726 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6658,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z546,Z4546,Z7738,Z546⟩,⟨Z1401,(R (R Z5192 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u45 Z2332 45),Z5956,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,Z6870,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7306 u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z787,(R Z4804 u8 8),Z787,Z787⟩,⟨(R u93 Z1534 93),Z5455,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2613 113),Z6254,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z264,Z4074,(R Z7477 u80 80),Z264⟩,⟨(R u93 Z1076 93),Z4957,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1860 100),Z5606,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u104 Z2869 104),(R Z6452 u88 88),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z459,Z4322,Z7625,Z459⟩,⟨Z1307,Z5100,Z1307,Z1307⟩,⟨(R u44 Z2191 44),Z5748,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3195,(R Z6708 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z565,(R Z4632 u103 103),Z7844,Z565⟩,⟨(R u60 Z1420 60),(R (R Z5234 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2364 109),Z5990,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3510,(R Z6971 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7352 u64 64),(R u65 Z68 65)⟩,⟨Z900,(R Z4829 u8 8),Z900,Z900⟩,⟨(R u93 Z1593 93),Z5489,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2731,(R Z6308 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z287,(R (R Z4118 u63 63) u127 127),Z7499,Z287⟩,⟨Z1131,Z4986,Z1131,Z1131⟩,⟨(R u104 Z1963 104),Z5645,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2934 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z496,(R (R Z4366 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),Z496⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5809,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R Z3316 u124 124),(R Z6789 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4692 u63 63) u127 127),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1451,Z5262,Z1451,Z1451⟩,⟨(R u104 Z2469 104),Z6030,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3569,(R Z7114 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3982 u8 8),(R Z7412 u80 80),(R u65 Z116 65)⟩,⟨(R Z983 u84 84),(R Z4874 u8 8),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5527,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2778,(R Z6356 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z317,Z4164,Z7519,Z317⟩,⟨Z1172,(R Z5030 u103 103),Z1172,Z1172⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2994 u124 124),Z6554,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4442,Z7702,Z512⟩,⟨Z1368,(R Z5165 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z5845,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,Z6813,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4738 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5292,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2518 113),Z6118,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,(R Z7200 u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7281,(R u65 Z21 65)⟩,⟨Z748,(R Z4771 u8 8),Z748,Z748⟩,⟨(R u29 Z1506 29),Z5436,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2574,Z6218,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7440 u80 80),(R u1 Z195 1)⟩,⟨(R u20 Z1005 20),Z4916,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1788 u36 36),Z5579,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2840,Z6412,Z2840,Z2840⟩⟩,⟨⟨(R u104 Z392 104),Z4228,(R (R Z7577 u64 64) u88 88),(R u104 Z392 104)⟩,⟨(R u20 Z1219 20),Z5066,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2161,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2161,Z2161⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6668,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z551,(R Z4589 u103 103),Z7782,Z551⟩,⟨Z1407,Z5213,Z1407,Z1407⟩,⟨(R u45 Z2336 45),Z5966,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,Z6876,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7317,(R u1 Z39 1)⟩,⟨Z796,(R Z4809 u8 8),Z796,Z796⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨(R u113 Z2617 113),Z6274,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4088,(R Z7484 u80 80),(R Z269 u8 8)⟩,⟨(R u93 Z1088 93),Z4962,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5621,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2877,(R Z6460 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z475,Z4336,(R Z7629 u64 64),Z475⟩,⟨Z1323,Z5110,Z1323,Z1323⟩,⟨Z2209,(R Z5791 u103 103),Z2209,Z2209⟩,⟨Z3207,(R Z6752 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z570,Z4652,(R Z7848 u64 64),Z570⟩,⟨Z1425,Z5240,Z1425,Z1425⟩,⟨(R u45 Z2383 45),Z6006,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3530,(R Z6980 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z87,Z3873,Z7393,Z87⟩,⟨Z927,(R Z4838 u8 8),Z927,Z927⟩,⟨Z1627,Z5495,Z1627,Z1627⟩,⟨Z2748,(R Z6328 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z291,Z4124,(R Z7503 u88 88),Z291⟩,⟨(R Z1144 u88 88),Z4997,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R (R Z5652 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u60 Z2947 60),Z6500,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z500,Z4378,(R Z7676 u88 88),Z500⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨(R u44 Z2255 44),(R (R Z5816 u63 63) u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3320,(R Z6794 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z599,(R (R Z4707 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5267 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2506 113),(R Z6054 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,Z7126,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3992 u8 8),(R Z7420 u80 80),(R u65 Z126 65)⟩,⟨Z988,(R (R Z4881 u8 8) u103 103),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2783,Z6368,Z2783,Z2783⟩⟩,⟨⟨Z328,Z4176,Z7552,Z328⟩,⟨Z1193,Z5037,Z1193,Z1193⟩,⟨Z2107,(R (R Z5697 u63 63) u127 127),Z2107,Z2107⟩,⟨Z2999,(R Z6566 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z524,(R (R Z4466 u63 63) u127 127),Z7720,Z524⟩,⟨Z1381,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1381,Z1381⟩,⟨(R u109 Z2318 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R Z6817 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z671,(R Z4744 u8 8),Z671,Z671⟩,⟨(R u93 Z1490 93),Z5299,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z6146,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,Z7204,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7291 u64 64),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z4777 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),Z5441,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2587 49),(R Z6231 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4055,(R Z7448 u80 80),(R u65 Z226 65)⟩,⟨(R u20 Z1009 20),(R Z4929 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1817 u103 103),Z5592,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2853,Z6428,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z421 1),Z4240,Z7583,(R u1 Z421 1)⟩,⟨(R u29 Z1260 29),Z5071,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2182,Z5736,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6676,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,Z4602,Z7834,Z557⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨(R u109 Z2356 109),Z5974,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,(R Z6932 u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R Z7332 u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4815 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u100 Z2660 100),(R Z6292 u64 64),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z275,Z4096,(R (R Z7488 u64 64) u80 80),Z275⟩,⟨Z1107,Z4972,Z1107,Z1107⟩,⟨Z1943,(R Z5628 u103 103),Z1943,Z1943⟩,⟨(R Z2888 u88 88),(R Z6476 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z483,Z4344,(R Z7639 u88 88),Z483⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨(R Z2236 u108 108),Z5797,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3305,Z6768,Z3305,Z3305⟩⟩,⟨⟨Z576,Z4668,(R Z7852 u64 64),Z576⟩,⟨(R u60 Z1429 60),(R (R Z5246 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2395 45),Z6014,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3536,Z7032,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R Z7400 u80 80),(R u1 Z91 1)⟩,⟨(R Z932 u84 84),(R (R Z4851 u8 8) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1631 u64 64),Z5501,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2757,(R Z6338 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z295,Z4136,(R Z7509 u88 88),Z295⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨(R Z2001 u40 40),Z5657,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z2961 60),Z6518,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z504,Z4402,(R (R Z7681 u64 64) u88 88),Z504⟩,⟨Z1353,Z5146,Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,Z6801,Z3327,Z3327⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4720 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5280,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),Z6078,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,Z7168,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u8 8),(R (R Z7424 u80 80) u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z993 20),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5540,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2787,Z6384,Z2787,Z2787⟩⟩,⟨⟨Z334,(R (R Z4188 u63 63) u127 127),Z7557,Z334⟩,⟨(R Z1198 u88 88),Z5045,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5717 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6582,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z534,Z4470,Z7724,Z534⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨(R u109 Z2322 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z6826 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z695,(R Z4751 u8 8),Z695,Z695⟩,⟨(R u93 Z1494 93),Z5305,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),Z6158,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,Z7223,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7298 u80 80),(R u65 Z29 65)⟩,⟨Z780,(R (R (R Z4783 u8 8) u63 63) u127 127),Z780,Z780⟩,⟨(R u93 Z1530 93),Z5449,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2603 113),Z6240,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z4064,(R Z7459 u80 80),Z244⟩,⟨(R u29 Z1044 29),Z4933,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5600 u103 103),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6440,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4252 u63 63) u127 127),Z7603,(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z5093,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),(R (R Z5742 u63 63) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3180 u64 64),Z6684,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z561,(R (R Z4618 u63 63) u127 127),(R Z7839 u64 64),Z561⟩,⟨Z1416,Z5224,Z1416,Z1416⟩,⟨(R u109 Z2360 109),(R Z5982 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3467,(R Z6944 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R Z7341 u88 88),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4822 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5482 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2713 113),(R Z6300 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z4104,Z7495,Z283⟩,⟨Z1116,(R (R Z4978 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1949,Z5636,Z1949,Z1949⟩,⟨(R u113 Z2921 113),(R Z6482 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4356,(R (R Z7651 u64 64) u88 88),Z489⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨(R Z2240 u108 108),Z5803,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6780 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4685,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5257 u63 63) u127 127),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2421 109),Z6022,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3551,(R Z7078 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3974 u8 8),(R Z7408 u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z942 20),(R Z4857 u8 8),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5508 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2774,(R (R Z6348 u64 64) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z299,Z4148,Z7513,Z299⟩,⟨Z1158,Z5023,Z1158,Z1158⟩,⟨(R u104 Z2070 104),(R (R Z5662 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2982,Z6536,Z2982,Z2982⟩⟩,⟨⟨Z508,(R (R Z4418 u63 63) u127 127),(R (R Z7686 u64 64) u88 88),Z508⟩,⟨Z1357,Z5160,Z1357,Z1357⟩,⟨(R u45 Z2304 45),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3337,(R Z6806 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z618,(R Z4733 u8 8),Z618,Z618⟩,⟨(R u29 Z1477 29),(R Z5286 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),Z6086,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,Z7177,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z172,(R Z4029 u8 8),(R (R Z7430 u80 80) u88 88),Z172⟩,⟨(R u20 Z997 20),(R (R (R Z4900 u8 8) u63 63) u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1735 u36 36),(R Z5559 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2806,Z6392,Z2806,Z2806⟩⟩,⟨⟨(R Z348 u103 103),Z4198,Z7562,(R Z348 u103 103)⟩,⟨Z1203,(R (R Z5050 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2136,Z5721,Z2136,Z2136⟩,⟨(R (R Z3050 u124 124) u127 127),Z6596,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z542,Z4526,Z7730,Z542⟩,⟨Z1393,Z5185,Z1393,Z1393⟩,⟨(R u109 Z2328 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3415,Z6834,Z3415,Z3415⟩⟩,⟨⟨(R Z719 u80 80),(R Z4757 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2551 113),Z6182,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3675,(R Z7235 u88 88),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7247 u64 64),(R u1 Z18 1)⟩,⟨Z729,(R (R (R Z4767 u8 8) u63 63) u127 127),Z729,Z729⟩,⟨(R u29 Z1503 29),Z5427,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2556 113),Z6212,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z4045 u8 8) u63 63) u127 127),(R Z7435 u80 80),(R u100 Z182 100)⟩,⟨(R u20 Z1002 20),Z4910,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1756,(R (R Z5571 u63 63) u127 127),Z1756,Z1756⟩,⟨(R Z2836 u103 103),(R Z6404 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z380,Z4220,(R Z7574 u88 88),Z380⟩,⟨(R u20 Z1212 20),Z5062,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u44 Z2151 44),(R Z5727 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6662,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z547,(R (R Z4550 u63 63) u127 127),Z7756,Z547⟩,⟨Z1402,Z5208,Z1402,Z1402⟩,⟨(R u45 Z2333 45),Z5958,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,Z6871,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7308 u88 88),Z35⟩,⟨Z789,(R (R Z4805 u8 8) u103 103),Z789,Z789⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2614 113),Z6258,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z265,Z4078,(R (R Z7478 u64 64) u80 80),Z265⟩,⟨(R u93 Z1077 93),Z4959,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5607 u63 63) u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2871,(R Z6454 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z465,Z4326,(R Z7626 u64 64),Z465⟩,⟨Z1316,(R (R Z5101 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u44 Z2197 44),(R (R Z5749 u63 63) u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3197,(R Z6712 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z566,(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z7845 u64 64),Z566⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5236,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2365 109),Z5992,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3512,(R Z6976 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7364,(R u65 Z69 65)⟩,⟨Z901,(R Z4831 u8 8),Z901,Z901⟩,⟨(R Z1604 u127 127),Z5490,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2734,(R Z6310 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z288,(R (R Z4119 u63 63) u127 127),(R Z7500 u64 64),Z288⟩,⟨Z1140,Z4989,Z1140,Z1140⟩,⟨(R u104 Z1966 104),(R (R Z5646 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2939 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z497,(R (R Z4367 u63 63) u127 127),(R Z7673 u88 88),Z497⟩,⟨Z1345,(R (R Z5137 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u44 Z2249 44),(R (R Z5810 u63 63) u127 127),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3317,(R Z6791 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z585 44),Z4694,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1460 u84 84),Z5263,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u104 Z2475 104),Z6046,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3572,(R (R Z7117 u64 64) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3984 u8 8),(R Z7417 u80 80),(R u65 Z117 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5531 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2780,Z6358,Z2780,Z2780⟩⟩,⟨⟨Z320,Z4168,(R Z7521 u64 64),Z320⟩,⟨Z1173,(R Z5032 u103 103),Z1173,Z1173⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5688,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2995 u124 124),Z6556,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z518,Z4444,Z7703,Z518⟩,⟨Z1369,(R Z5166 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z6814,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4739 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5294,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),(R Z6122 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,(R (R Z7201 u64 64) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7284,(R u65 Z22 65)⟩,⟨Z750,(R Z4772 u8 8),Z750,Z750⟩,⟨(R u29 Z1507 29),Z5437,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,Z6220,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z201 1),Z4050,(R Z7441 u80 80),(R u1 Z201 1)⟩,⟨(R u20 Z1006 20),(R (R Z4920 u63 63) u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1789 u36 36),(R (R Z5580 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2841,Z6414,Z2841,Z2841⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4234,Z7578,(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1225 u8 8),Z5067,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6670 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z554,Z4594,Z7784,Z554⟩,⟨Z1408,(R Z5214 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z5968,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3456,(R Z6877 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7318,(R u1 Z40 1)⟩,⟨(R Z798 u8 8),(R Z4811 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1554 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2626,Z6278,Z2626,Z2626⟩⟩,⟨⟨(R Z270 u8 8),(R Z4092 u103 103),(R (R Z7485 u64 64) u80 80),(R Z270 u8 8)⟩,⟨Z1091,Z4964,Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5623,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u104 Z2878 104),(R Z6470 u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z476,(R Z4338 u103 103),(R Z7631 u64 64),Z476⟩,⟨Z1327,Z5111,Z1327,Z1327⟩,⟨Z2230,(R Z5794 u103 103),Z2230,Z2230⟩,⟨Z3208,Z6753,Z3208,Z3208⟩⟩,⟨⟨(R u44 Z572 44),Z4656,Z7849,(R u44 Z572 44)⟩,⟨(R u60 Z1426 60),Z5242,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2384 45),Z6008,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,Z6987,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7394 u64 64),Z88⟩,⟨Z928,(R (R Z4841 u8 8) u103 103),Z928,Z928⟩,⟨(R Z1628 u64 64),Z5497,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2749,(R Z6332 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z292,Z4130,(R Z7506 u88 88),Z292⟩,⟨(R Z1145 u88 88),(R (R Z5001 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z5654,Z1996,Z1996⟩,⟨(R u60 Z2950 60),Z6510,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z501,Z4385,(R (R Z7677 u64 64) u88 88),Z501⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z5817 u103 103),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3321,Z6795,Z3321,Z3321⟩⟩,⟨⟨Z605,(R (R Z4708 u63 63) u127 127),Z605,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5277 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2507 113),(R Z6056 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,Z7159,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3994 u8 8),(R Z7421 u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z990 20),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2784,Z6378,Z2784,Z2784⟩⟩,⟨⟨Z329,Z4184,Z7553,Z329⟩,⟨(R Z1195 u88 88),Z5040,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),(R Z6567 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z529,(R (R Z4467 u63 63) u127 127),Z7721,Z529⟩,⟨Z1382,Z5172,Z1382,Z1382⟩,⟨(R u109 Z2319 109),Z5855,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z6818 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z682,(R Z4746 u8 8),Z682,Z682⟩,⟨(R u93 Z1491 93),Z5301,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),Z6154,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,Z7209,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7293 u80 80),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R Z4778 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2589 49),(R Z6234 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4056,(R Z7451 u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z1014 20),Z4930,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5593,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6430,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,Z7585,(R u65 Z434 65)⟩,⟨(R u29 Z1261 29),(R (R Z5072 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2183 u108 108),(R (R Z5737 u63 63) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6678,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z558,Z4604,Z7835,Z558⟩,⟨Z1412,Z5218,Z1412,Z1412⟩,⟨(R u109 Z2357 109),Z5976,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,(R Z6933 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z7334 u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4818 u8 8) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6294 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z276,Z4099,(R Z7489 u88 88),Z276⟩,⟨Z1108,Z4974,Z1108,Z1108⟩,⟨(R Z1945 u40 40),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2893,(R Z6478 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z485,Z4352,(R Z7641 u88 88),Z485⟩,⟨Z1333,Z5123,Z1333,Z1333⟩,⟨(R Z2237 u108 108),Z5798,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3306,Z6775,Z3306,Z3306⟩⟩,⟨⟨Z577,(R (R Z4670 u63 63) u127 127),Z577,Z577⟩,⟨(R u20 Z1430 20),Z5247,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2397 45),Z6016,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,(R Z7033 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R Z7402 u80 80),(R u1 Z92 1)⟩,⟨(R Z933 u84 84),(R Z4852 u8 8),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1632 u64 64),(R (R Z5502 u63 63) u127 127),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2764,(R Z6340 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z296,Z4138,(R Z7510 u88 88),Z296⟩,⟨Z1149,Z5007,Z1149,Z1149⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5658,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u60 Z2962 60),Z6524,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z505,Z4405,(R Z7682 u88 88),Z505⟩,⟨Z1354,(R (R Z5147 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R Z5830 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z6803,Z3328,Z3328⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4730 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1473 29),Z5283,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),Z6080,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R Z7169 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,(R Z4008 u8 8),(R (R Z7425 u80 80) u88 88),Z139⟩,⟨(R u20 Z994 20),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5541 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,Z6386,Z2790,Z2790⟩⟩,⟨⟨Z340,Z4194,Z7558,Z340⟩,⟨(R Z1199 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6584,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z536,(R (R Z4510 u63 63) u127 127),Z7725,Z536⟩,⟨Z1390,Z5181,Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R (R Z6828 u64 64) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z4753 u8 8),Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2532 49),Z6170,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,Z7224,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7301 u80 80),(R u65 Z30 65)⟩,⟨Z781,(R Z4799 u8 8),Z781,Z781⟩,⟨(R u93 Z1531 93),Z5450,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2604 113),Z6242,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z4066,(R (R Z7460 u64 64) u80 80),Z247⟩,⟨(R u29 Z1056 29),Z4935,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1854 100),Z5601,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6444,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,Z7618,(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),Z5096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z5743,Z2187,Z2187⟩,⟨(R Z3181 u64 64),Z6692,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z562,(R (R Z4619 u63 63) u127 127),Z7840,Z562⟩,⟨(R u60 Z1417 60),Z5226,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2361 109),(R Z5984 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3470,(R (R Z6945 u64 64) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R (R Z7342 u64 64) u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5483 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2714 113),(R (R Z6302 u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z284,Z4108,Z7496,Z284⟩,⟨Z1117,Z4979,Z1117,Z1117⟩,⟨(R u104 Z1954 104),(R (R Z5637 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2927 113),(R Z6484 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4361,(R Z7654 u88 88),Z491⟩,⟨Z1341,Z5129,Z1341,Z1341⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6781 u80 80) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4688,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1440,Z5259,Z1440,Z1440⟩,⟨Z2435,Z6024,Z2435,Z2435⟩,⟨Z3563,(R Z7080 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3976 u8 8),(R Z7409 u80 80),(R u1 Z103 1)⟩,⟨(R u20 Z943 20),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1654 u88 88),(R (R Z5520 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2775,Z6350,Z2775,Z2775⟩⟩,⟨⟨Z300,Z4156,Z7516,Z300⟩,⟨Z1160,Z5027,Z1160,Z1160⟩,⟨(R u104 Z2071 104),Z5674,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2989,Z6546,Z2989,Z2989⟩⟩,⟨⟨Z509,(R (R Z4420 u63 63) u127 127),(R (R Z7687 u64 64) u88 88),Z509⟩,⟨Z1358,Z5161,Z1358,Z1358⟩,⟨(R u45 Z2310 45),Z5841,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z6807,Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4734 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5287 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2515 113),(R Z6098 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R (R Z7190 u80 80) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4030 u8 8),(R (R Z7431 u80 80) u88 88),(R u100 Z174 100)⟩,⟨(R u20 Z998 20),(R (R (R Z4903 u8 8) u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1736 u36 36),(R Z5560 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2817,Z6394,Z2817,Z2817⟩⟩,⟨⟨(R Z349 u103 103),Z4202,(R Z7565 u64 64),(R Z349 u103 103)⟩,⟨Z1205,(R (R Z5053 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u44 Z2138 44),Z5723,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3051 u127 127),(R Z6600 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z543,Z4529,(R Z7731 u64 64),Z543⟩,⟨Z1394,(R (R Z5186 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2329,(R (R Z5871 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3417,Z6835,Z3417,Z3417⟩⟩,⟨⟨(R Z720 u80 80),(R Z4761 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),Z5420,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2552 113),(R Z6186 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3677,(R (R Z7237 u64 64) u88 88),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32353 ok32353)
